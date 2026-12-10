"""Regression coverage for missing imports and bounded ENV_FAULT retries."""

import json
import time
from contextlib import closing
from dataclasses import asdict
from types import SimpleNamespace

import pytest

from proofmesh import verifier
from proofmesh.db import ProofMeshDB, env_fault_attempt_limit, finish_verification_failure
from proofmesh.service import ProofMeshService
from proofmesh.verifier import Verifier, VerifyResult
from proofmesh.verifier_pool import RemoteVerifier, _inventory_has_root_package, _worker_declares_module
from proofmesh.worker import VerifierWorker


SOURCE = "theorem proofMeshCheck : True := by trivial\n"
SIGNATURE = "theorem proofMeshCheck : True"
MODULE = "Mathlib.NumberTheory.PrimeNumberTheorem"
PREFIX = "verifier dependency missing: "


@pytest.fixture(autouse=True)
def default_env_fault_limit(monkeypatch):
    monkeypatch.delenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", raising=False)


@pytest.fixture
def db(tmp_path):
    with closing(ProofMeshDB(tmp_path / "board.db")) as board:
        yield board


def missing_import_result(module=MODULE, *, suffix=".olean", backend="lean", legacy=True, path_prefix="/project"):
    package = module.partition(".")[0].lower()
    diagnostic = (
        "Proof.lean:1:0: error: object file "
        f"'{path_prefix}/.lake/packages/{package}/.lake/build/lib/lean/{module.replace('.', '/')}{suffix}' "
        f"of module {module} does not exist\n"
    )
    result = VerifyResult.failure(backend, (PREFIX if legacy else "") + diagnostic)
    result.execution_class = "ENV_FAULT"
    result.retryable = True
    result.counts_toward_job_outcome = False
    return result


def enqueue_lean(db, job_id="missing-import", *, max_attempts=1, kind="L1", module=MODULE):
    source = f"import {module}\n" + SOURCE
    mathlib = module == "Mathlib" or module.startswith("Mathlib.")
    required = [] if mathlib else [module]
    with db.transaction() as conn:
        conn.execute("""INSERT INTO verification_jobs(job_id,kind,backend,source,expected_signature,
            allowed_imports,required_imports,requires_mathlib,created_at,max_attempts)
            VALUES(?,?,'lean',?,?,?,?,?,?,?)""",
                     (job_id, kind, source, SIGNATURE, json.dumps([module]), json.dumps(required),
                      int(mathlib), time.time(), max_attempts))
    return source


def heartbeat(pool, worker_id, *, mathlib=False):
    pool.record_heartbeat(
        worker_id, trusted=True, backend="lean", worker_version="2.12.0",
        capabilities={"modules": ["Lib.Fixture"], "toolchain": "leanprover/lean4:v4.36.0",
                      "mathlib_available": mathlib},
    )


def complete(pool, worker_id, job, result, *, member_id=None):
    return pool.complete_job(job["job_id"], worker_id, job["lease_epoch"], asdict(result),
                             trusted=True, member_id=member_id)


@pytest.mark.parametrize("built", [False, True], ids=["root-missing", "root-built"])
def test_local_missing_direct_import_checks_root_package(tmp_path, monkeypatch, built):
    library = tmp_path / ".lake/packages/mathlib/.lake/build/lib/lean"
    missing = library / MODULE.replace(".", "/")
    missing = missing.with_suffix(".olean")
    if built:
        root = library / "Mathlib.olean"
        root.parent.mkdir(parents=True)
        root.write_bytes(b"fixture")

    def execute(cmd, *, output, **kwargs):
        output.write(
            f"{cmd[-1]}:1:0: error: object file '{missing}' of module {MODULE} does not exist\n".encode()
        )
        return 1, None

    monkeypatch.setattr(verifier, "run_compiler", execute)
    compiler = verifier.Verifier("lean", project_dir=tmp_path, l1_sandbox="none", unsafe_host_l1=True)
    result = compiler.verify(f"import {MODULE}\n" + SOURCE, SIGNATURE, allowed_imports={MODULE})

    if built:
        assert result.execution_class == "LEAN_DIAG"
        assert result.compiler_checked and result.counts_toward_job_outcome
        assert not result.retryable and not result.diagnostic.startswith(PREFIX)
    else:
        assert result.execution_class == "ENV_FAULT"
        assert not result.compiler_checked and not result.counts_toward_job_outcome
        assert result.retryable and result.diagnostic.startswith(PREFIX)


@pytest.mark.parametrize("suffix", [".olean.private", ".olean.server"])
def test_local_missing_companion_object_stays_env_fault(tmp_path, monkeypatch, suffix):
    library = tmp_path / ".lake/packages/mathlib/.lake/build/lib/lean"
    root = library / "Mathlib.olean"
    root.parent.mkdir(parents=True)
    root.write_bytes(b"fixture")
    missing = library / MODULE.replace(".", "/")
    missing = missing.parent / (missing.name + suffix)

    def execute(cmd, *, output, **kwargs):
        output.write(
            f"{cmd[-1]}:1:0: error: object file '{missing}' of module {MODULE} does not exist\n".encode()
        )
        return 1, None

    monkeypatch.setattr(verifier, "run_compiler", execute)
    compiler = verifier.Verifier("lean", project_dir=tmp_path, l1_sandbox="none", unsafe_host_l1=True)
    result = compiler.verify(f"import {MODULE}\n" + SOURCE, SIGNATURE, allowed_imports={MODULE})

    assert result.execution_class == "ENV_FAULT"
    assert not result.compiler_checked and not result.counts_toward_job_outcome
    assert result.retryable and result.diagnostic.startswith(PREFIX)


@pytest.mark.parametrize(("returncode", "expected"), [(0, True), (1, False)])
def test_docker_root_probe_uses_compile_image(monkeypatch, returncode, expected):
    commands = []

    def run(command, **kwargs):
        commands.append(command)
        return SimpleNamespace(returncode=returncode)

    monkeypatch.setattr(verifier.subprocess, "run", run)
    path = f"/project/.lake/packages/mathlib/.lake/build/lib/lean/{MODULE.replace('.', '/')}.olean"
    assert verifier.root_package_built(path, MODULE, docker=True, image="compile-image") is expected
    assert "compile-image" in commands[0]
    assert "/project/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" in commands[0]


def test_worker_advertises_root_package_check(monkeypatch):
    payloads = []
    monkeypatch.setattr(VerifierWorker, "_post", lambda self, path, payload, **kwargs: payloads.append(payload) or {})
    monkeypatch.setattr("proofmesh.worker.project_inventory", lambda *args, **kwargs: {})
    worker = VerifierWorker("http://127.0.0.1:1", backend="lean", l1_sandbox="none",
                            unsafe_host_l1=True, selfcheck_interval=0)

    worker._send_heartbeat()

    assert payloads[0]["capabilities"]["root_package_check"] is True


def test_host_reclassifies_legacy_missing_import_from_worker_inventory(db):
    pool = RemoteVerifier(db, "lean")
    heartbeat(pool, "legacy", mathlib=True)
    enqueue_lean(db)
    job = pool.claim_job("legacy", backend="lean", trusted=True)["job"]

    complete(pool, "legacy", job, missing_import_result())

    with db.transaction(write=False) as conn:
        stored = conn.execute("SELECT status,execution_class,result_json FROM verification_jobs").fetchone()
        attempt = conn.execute("SELECT execution_class,counts_toward_job_outcome,env_result_json FROM verification_attempts").fetchone()
        worker = conn.execute("SELECT env_streak,jobs_failed_env FROM verifier_workers WHERE worker_id='legacy'").fetchone()
    result = json.loads(stored["result_json"])
    assert stored["status"] == "DONE" and stored["execution_class"] == "LEAN_DIAG"
    assert result["compiler_checked"] and result["counts_toward_job_outcome"]
    assert not result["retryable"] and not result["diagnostic"].startswith(PREFIX)
    assert tuple(attempt) == ("LEAN_DIAG", 1, None)
    assert tuple(worker) == (0, 0)
    assert pool.pool_status()["jobs"]["DONE"] == 1
    assert pool.pool_status()["jobs"]["QUEUED"] == 0


def test_current_worker_root_check_keeps_verified_env_fault(db):
    pool = RemoteVerifier(db, "lean")
    pool.record_heartbeat("current", trusted=True, backend="lean", worker_version="2.14.0", capabilities={
        "modules": ["Lib.Fixture"], "toolchain": "leanprover/lean4:v4.36.0",
        "mathlib_available": True, "root_package_check": True,
    })
    enqueue_lean(db)
    job = pool.claim_job("current", backend="lean", trusted=True)["job"]

    complete(pool, "current", job, missing_import_result())

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("QUEUED", "ENV_FAULT")
        assert tuple(conn.execute("SELECT execution_class,counts_toward_job_outcome FROM verification_attempts").fetchone()) == (
            "ENV_FAULT", 0)
        assert tuple(conn.execute("SELECT env_streak,jobs_failed_env FROM verifier_workers WHERE worker_id='current'").fetchone()) == (
            1, 1)
        assert json.loads(conn.execute("SELECT capabilities FROM verifier_workers WHERE worker_id='current'").fetchone()[0])[
            "root_package_check"] is True


@pytest.mark.parametrize("suffix", [".olean.private", ".olean.server"])
def test_host_keeps_missing_companion_object_as_env_fault(db, suffix):
    pool = RemoteVerifier(db, "lean")
    heartbeat(pool, "legacy", mathlib=True)
    enqueue_lean(db)
    job = pool.claim_job("legacy", backend="lean", trusted=True)["job"]

    complete(pool, "legacy", job, missing_import_result(suffix=suffix))

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("QUEUED", "ENV_FAULT")
        assert tuple(conn.execute("SELECT execution_class,counts_toward_job_outcome FROM verification_attempts").fetchone()) == (
            "ENV_FAULT", 0)
        assert conn.execute("SELECT env_streak FROM verifier_workers WHERE worker_id='legacy'").fetchone()[0] == 1


def test_host_does_not_use_mathlib_revision_as_build_evidence(db):
    pool = RemoteVerifier(db, "lean")
    pool.record_heartbeat("legacy", trusted=True, backend="lean", worker_version="2.12.0", capabilities={
        "modules": ["Lib.Fixture"], "toolchain": "leanprover/lean4:v4.36.0", "mathlib_rev": "unbuilt-revision",
    })
    enqueue_lean(db)
    job = pool.claim_job("legacy", backend="lean", trusted=True)["job"]

    complete(pool, "legacy", job, missing_import_result())

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("QUEUED", "ENV_FAULT")


@pytest.mark.parametrize("l2_built", [False, True])
def test_host_uses_l2_mathlib_evidence_for_l2_jobs(db, l2_built):
    pool = RemoteVerifier(db, "lean")
    pool.record_heartbeat("worker", trusted=True, backend="lean", worker_version="2.12.0", capabilities={
        "kinds": ["L1", "L2"], "modules": ["Lib.Fixture"], "l2_modules": ["Lib.Fixture"],
        "toolchain": "leanprover/lean4:v4.36.0", "mathlib_available": True,
        "selfcheck_l2_mathlib_available": l2_built,
    })
    enqueue_lean(db, kind="L2")
    job = pool.claim_job("worker", backend="lean", trusted=True, kinds=["L2"])["job"]

    complete(pool, "worker", job, missing_import_result(backend="docker"))

    with db.transaction(write=False) as conn:
        status, execution_class = conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()
    assert (status, execution_class) == (("DONE", "LEAN_DIAG") if l2_built else ("QUEUED", "ENV_FAULT"))


@pytest.mark.parametrize(("kind", "field", "build_field"), [
    ("L1", "modules", "module_builds"),
    ("L2", "l2_modules", "l2_module_builds"),
    ("CERTIFICATE", "certificate_modules", "certificate_module_builds"),
])
def test_worker_declares_module_from_inventory_or_build(kind, field, build_field):
    module = "Lib.Missing.Sub"
    assert _worker_declares_module({field: [module]}, kind, module)
    assert _worker_declares_module({build_field: [module + "@" + "a" * 64]}, kind, module)
    assert not _worker_declares_module({field: [], build_field: []}, kind, module)


def test_certificate_inventory_does_not_borrow_l1_mathlib_evidence():
    capabilities = {"modules": ["Mathlib"], "mathlib_available": True, "certificate_modules": []}
    assert not _inventory_has_root_package(capabilities, "CERTIFICATE", MODULE)
    capabilities["certificate_modules"] = ["Mathlib"]
    assert _inventory_has_root_package(capabilities, "CERTIFICATE", MODULE)


def test_host_reclassifies_same_missing_import_reported_by_two_workers(db):
    pool = RemoteVerifier(db, "lean")
    heartbeat(pool, "first")
    heartbeat(pool, "second")
    enqueue_lean(db)
    first = pool.claim_job("first", backend="lean", trusted=True)["job"]
    complete(pool, "first", first, missing_import_result())
    with db.transaction(write=False) as conn:
        assert conn.execute("SELECT status FROM verification_jobs").fetchone()[0] == "QUEUED"

    second = pool.claim_job("second", backend="lean", trusted=True)["job"]
    complete(pool, "second", second, missing_import_result())

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("DONE", "LEAN_DIAG")
        assert [tuple(row) for row in conn.execute(
            "SELECT worker_id,execution_class FROM verification_attempts ORDER BY epoch"
        )] == [("first", "ENV_FAULT"), ("second", "LEAN_DIAG")]
        assert conn.execute("SELECT env_streak FROM verifier_workers WHERE worker_id='second'").fetchone()[0] == 0


def test_two_workers_declaring_extension_module_stay_env_fault_to_cap(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    module = "Lib.Missing.Sub"
    pool = RemoteVerifier(db, "lean")
    for worker_id in ("first", "second"):
        pool.record_heartbeat(worker_id, trusted=True, backend="lean", worker_version="2.12.0", capabilities={
            "modules": [module], "toolchain": "leanprover/lean4:v4.36.0",
        })
    enqueue_lean(db, module=module)

    first = pool.claim_job("first", backend="lean", trusted=True)["job"]
    complete(pool, "first", first, missing_import_result(module))
    with db.transaction(write=False) as conn:
        assert conn.execute("SELECT status FROM verification_jobs").fetchone()[0] == "QUEUED"
    second = pool.claim_job("second", backend="lean", trusted=True)["job"]
    complete(pool, "second", second, missing_import_result(module))

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("FAILED", "ENV_FAULT")
        assert [row[0] for row in conn.execute("SELECT execution_class FROM verification_attempts ORDER BY epoch")] == [
            "ENV_FAULT", "ENV_FAULT"]
        assert [row[0] for row in conn.execute("SELECT jobs_failed_env FROM verifier_workers ORDER BY worker_id")] == [1, 1]


def test_two_workers_with_module_listed_in_db_stay_env_fault_to_cap(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    pool = RemoteVerifier(db, "lean")
    for worker_id in ("first", "second"):
        heartbeat(pool, worker_id)
        with db.transaction() as conn:
            capabilities = json.loads(conn.execute(
                "SELECT capabilities FROM verifier_workers WHERE worker_id=?", (worker_id,)).fetchone()[0])
            capabilities["modules"].append(MODULE)
            conn.execute("UPDATE verifier_workers SET capabilities=? WHERE worker_id=?",
                         (json.dumps(capabilities), worker_id))
    enqueue_lean(db)

    first = pool.claim_job("first", backend="lean", trusted=True)["job"]
    complete(pool, "first", first, missing_import_result())
    second = pool.claim_job("second", backend="lean", trusted=True)["job"]
    complete(pool, "second", second, missing_import_result())

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("FAILED", "ENV_FAULT")
        assert [row[0] for row in conn.execute("SELECT execution_class FROM verification_attempts ORDER BY epoch")] == [
            "ENV_FAULT", "ENV_FAULT"]


def test_cross_worker_repeat_skips_root_checked_worker(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    pool = RemoteVerifier(db, "lean")
    pool.record_heartbeat("current", trusted=True, backend="lean", worker_version="2.14.0", capabilities={
        "modules": ["Lib.Fixture"], "toolchain": "leanprover/lean4:v4.36.0", "root_package_check": True,
    })
    heartbeat(pool, "legacy")
    enqueue_lean(db)

    first = pool.claim_job("current", backend="lean", trusted=True)["job"]
    complete(pool, "current", first, missing_import_result())
    second = pool.claim_job("legacy", backend="lean", trusted=True)["job"]
    complete(pool, "legacy", second, missing_import_result())

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("FAILED", "ENV_FAULT")
        assert [row[0] for row in conn.execute("SELECT execution_class FROM verification_attempts ORDER BY epoch")] == [
            "ENV_FAULT", "ENV_FAULT"]


def test_cross_worker_repeat_skips_worker_that_declared_module(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    module = "Lib.Missing.Sub"
    pool = RemoteVerifier(db, "lean")
    pool.record_heartbeat("declared", trusted=True, backend="lean", worker_version="2.12.0", capabilities={
        "modules": [module], "toolchain": "leanprover/lean4:v4.36.0",
    })
    heartbeat(pool, "legacy")
    enqueue_lean(db, module=module)
    with db.transaction() as conn:
        conn.execute("UPDATE verification_jobs SET required_imports='[]' WHERE job_id='missing-import'")

    first = pool.claim_job("declared", backend="lean", trusted=True)["job"]
    complete(pool, "declared", first, missing_import_result(module))
    second = pool.claim_job("legacy", backend="lean", trusted=True)["job"]
    complete(pool, "legacy", second, missing_import_result(module))

    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status,execution_class FROM verification_jobs").fetchone()) == ("FAILED", "ENV_FAULT")
        assert [row[0] for row in conn.execute("SELECT execution_class FROM verification_attempts ORDER BY epoch")] == [
            "ENV_FAULT", "ENV_FAULT"]


def test_mixed_legacy_and_new_replicas_share_cleaned_long_digest(db):
    pool = RemoteVerifier(db, "mock")
    for worker_id, member_id, version in (("legacy", "alice", "2.12.0"), ("current", "bob", "2.14.0")):
        pool.record_heartbeat(worker_id, member_id=member_id, trusted=True, backend="mock",
                              worker_version=version, capabilities={"modules": ["Lib.Fixture"], "mathlib_available": True})
    source = f"import {MODULE}\n" + SOURCE
    with db.transaction() as conn:
        conn.execute("""INSERT INTO verification_jobs(job_id,kind,backend,source,expected_signature,
            allowed_imports,required_imports,requires_mathlib,created_at,required_replicas)
            VALUES('long-replicas','L1','mock',?,?,?,?,1,?,2)""",
                     (source, SIGNATURE, json.dumps([MODULE]), "[]", time.time()))
    path_prefix = "/project/" + "long-build-prefix/" * 20
    legacy = missing_import_result(backend="mock", path_prefix=path_prefix)
    assert len(legacy.lean_error_digest) == 300
    first = pool.claim_job("legacy", member_id="alice", trusted=True, backend="mock")["job"]
    complete(pool, "legacy", first, legacy, member_id="alice")

    current = missing_import_result(backend="mock", legacy=False, path_prefix=path_prefix)
    current.compiler_checked = True
    current.execution_class = "LEAN_DIAG"
    current.retryable = False
    current.counts_toward_job_outcome = True
    second = pool.claim_job("current", member_id="bob", trusted=True, backend="mock")["job"]
    complete(pool, "current", second, current, member_id="bob")

    with db.transaction(write=False) as conn:
        job = conn.execute("SELECT status,quorum_conflict,replicas FROM verification_jobs").fetchone()
    replicas = json.loads(job["replicas"])
    assert job["status"] == "DONE" and job["quorum_conflict"] == 0
    assert len(replicas) == 2
    assert replicas[0]["lean_error_digest"] == replicas[1]["lean_error_digest"]
    assert len(replicas[0]["lean_error_digest"]) == 300
    assert not replicas[0]["lean_error_digest"].startswith(PREFIX)


@pytest.mark.parametrize("explicit", [True, False], ids=["submission-id", "legacy-request"])
def test_env_fault_retries_defer_then_fail_with_async_submission(db, monkeypatch, explicit):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    assert env_fault_attempt_limit(3) == 3
    pool = RemoteVerifier(db, "mock")
    service = ProofMeshService(db, Verifier("mock"))
    service.create_task("Conjectures.Demo.EnvFaultCap", "True", task_id="envcap", root_node_id="root")
    lease = service.claim_node("root", "alice", model_id="gpt-5.4")
    service.verifier = pool
    request = dict(node_id="root", agent_id="alice", proof_body="by trivial")
    if explicit:
        request.update(lease_epoch=lease["lease_epoch"], submission_id="first")
    accepted = service.submit_proof(**request, wait_seconds=0)
    assert accepted["pending"]
    fault = VerifyResult.failure("mock", "docker: Cannot connect to the Docker daemon")

    pool.record_heartbeat("first", trusted=True, backend="mock")
    first = pool.claim_job("first", trusted=True, backend="mock", wait_seconds=5)["job"]
    assert first is not None
    with db.transaction() as conn:
        conn.execute("UPDATE verification_jobs SET max_attempts=1 WHERE job_id=?", (first["job_id"],))

    complete(pool, "first", first, fault)
    deadline = time.monotonic() + 5
    while (parked := service.get_verification_job(accepted["job_id"]))["pending"]:
        assert time.monotonic() < deadline
        time.sleep(0.02)
    assert parked["result"]["verification_pending"] and parked["result"]["retryable"]
    with db.transaction(write=False) as conn:
        assert tuple(conn.execute("SELECT status FROM verification_jobs").fetchone()) == ("QUEUED",)
        assert tuple(conn.execute("SELECT state FROM submission_attempts").fetchone()) == ("QUEUED",)

    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    assert second["job_id"] == first["job_id"]
    complete(pool, "second", second, fault)

    final = service.submit_proof(**request, wait_seconds=5)
    assert final["execution_class"] == "ENV_FAULT" and final["retryable"] is False
    assert final["suggested_action"] == ENV_FAULT_CAP_ACTION
    assert final["diagnostic"] == fault.diagnostic and final["errors"] == fault.errors
    assert not final.get("verification_pending")
    assert service.submit_proof(**request, wait_seconds=5) == final
    polled = service.get_verification_job(accepted["job_id"])
    assert polled["status"] == "FAILED" and polled["result"]["retryable"] is False
    assert polled["result"]["suggested_action"] == final["suggested_action"]
    assert service.submit_proof(**request, wait_seconds=0) == polled
    with db.transaction(write=False) as conn:
        jobs = conn.execute("SELECT job_id,status,source,completed_at,execution_class,result_json FROM verification_jobs").fetchall()
        submission = conn.execute("SELECT state,error FROM submission_attempts").fetchone()
        attempts = conn.execute("SELECT execution_class FROM verification_attempts ORDER BY epoch").fetchall()
        assert conn.execute("SELECT count(*) FROM public_verification_jobs").fetchone()[0] == 1
    job, = jobs
    assert job["job_id"] == first["job_id"]
    assert job["status"] == "FAILED" and job["source"] == "" and job["completed_at"] is not None
    assert job["execution_class"] == "ENV_FAULT"
    assert json.loads(job["result_json"])["retryable"] is False
    assert tuple(submission) == ("FAILED", final["suggested_action"])
    assert [row[0] for row in attempts] == ["ENV_FAULT", "ENV_FAULT"]
    assert pool.pool_status()["jobs"]["QUEUED"] == 0


@pytest.mark.parametrize("value", ["not-a-number", "0", "-2"])
def test_invalid_env_fault_limit_uses_safe_default(monkeypatch, value):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", value)
    assert env_fault_attempt_limit(3) == 6


@pytest.mark.parametrize("status", ["QUEUED", "CLAIMED"])
def test_reclaim_terminates_deferred_jobs_at_env_fault_cap(db, monkeypatch, status):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    now = time.time()
    service = ProofMeshService(db, Verifier("mock"))
    service.create_task("Conjectures.Demo.EnvFaultReclaim", "True", task_id="reclaim", root_node_id="root")
    lease = service.claim_node("root", "alice", model_id="gpt-5.4")
    fault = VerifyResult.failure("mock", "docker: Cannot connect to the Docker daemon")
    fault.execution_class = "ENV_FAULT"
    fault.retryable = True
    fault.counts_toward_job_outcome = False
    env_result = json.dumps(fault.receipt(provenance=True))
    with db.transaction() as conn:
        conn.execute("""INSERT INTO submission_attempts(operation,member_id,agent_id,node_id,lease_epoch,
            submission_id,request_digest,state,created_at,updated_at)
            VALUES('submit_proof','alice','alice','root',?,'first','digest','QUEUED',?,?)""",
                     (lease["lease_epoch"], now, now))
        attempts = 3 if status == "CLAIMED" else 2
        conn.execute("""INSERT INTO verification_jobs(job_id,kind,backend,source,expected_signature,created_at,
            max_attempts,status,attempts,lease_epoch,lease_expires_at,started_at,expires_at,result_json,execution_class,
            submission_operation,submission_member_id,submission_agent_id,node_id,submission_lease_epoch,
            submission_id,submission_request_digest)
            VALUES('reclaim-cap','L1','mock',?,?,?,1,?,?,?,?,?,NULL,?,'ENV_FAULT',
                'submit_proof','alice','alice','root',?,'first','digest')""",
                     (SOURCE, SIGNATURE, now, status, attempts, attempts,
                      now - 1 if status == "CLAIMED" else None, now - 10,
                      json.dumps(fault.receipt()), lease["lease_epoch"]))
        for epoch in (1, 2):
            conn.execute("""INSERT INTO verification_attempts(job_id,epoch,worker_id,wait_seconds,retry,
                finished_at,execution_class,retryable,counts_toward_job_outcome,env_result_json)
                VALUES('reclaim-cap',?,?,0,1,?,'ENV_FAULT',1,0,?)""",
                         (epoch, f"worker-{epoch}", now - 1, env_result))
        if status == "CLAIMED":
            conn.execute("""INSERT INTO verification_attempts(job_id,epoch,worker_id,wait_seconds,retry)
                VALUES('reclaim-cap',3,'worker-3',0,1)""")

    assert db.reclaim_expired_verification_jobs(now + 1) == (2 if status == "CLAIMED" else 1)

    with db.transaction(write=False) as conn:
        job = conn.execute("SELECT status,source,completed_at,execution_class,result_json FROM verification_jobs").fetchone()
        submission = conn.execute("SELECT state FROM submission_attempts").fetchone()
    assert job["status"] == "FAILED" and job["source"] == "" and job["completed_at"] is not None
    assert job["execution_class"] == "ENV_FAULT"
    assert json.loads(job["result_json"])["execution_class"] == "ENV_FAULT"
    assert json.loads(job["result_json"])["retryable"] is False
    assert submission[0] == "FAILED"


THREAD_FAULT = ("compiler process exited with code 134: libc++abi: terminating due to uncaught "
                "exception of type lean::exception: failed to create thread: Resource temporarily unavailable")
ENV_FAULT_CAP_ACTION = ("ENV_FAULT retry limit reached (2 attempts); "
                        "resubmit with a new submission_id or claim the node again")


def park_on_worker_fault(service, pool, accepted):
    """Complete one worker attempt with a retryable environment fault."""
    pool.record_heartbeat("first", trusted=True, backend="mock")
    first = pool.claim_job("first", trusted=True, backend="mock", wait_seconds=5)["job"]
    with service.db.transaction() as conn:
        conn.execute("UPDATE verification_jobs SET max_attempts=1 WHERE job_id=?", (first["job_id"],))
    complete(pool, "first", first, VerifyResult.failure("mock", THREAD_FAULT))
    deadline = time.monotonic() + 5
    while (parked := service.get_verification_job(accepted["job_id"]))["pending"]:
        assert time.monotonic() < deadline
        time.sleep(0.02)
    assert parked["result"]["verification_pending"] and parked["result"]["retryable"]
    return parked, first


def new_env_fault_pool(db, *, task_id="envsync", operation="submit_proof"):
    pool = RemoteVerifier(db, "mock")
    service = ProofMeshService(db, Verifier("mock"))
    service.create_task(f"Conjectures.Demo.{task_id.title()}", "True", task_id=task_id, root_node_id="root")
    lease = service.claim_node("root", "alice", model_id="gpt-5.4")
    service.verifier = pool
    request = dict(node_id="root", agent_id="alice", proof_body="by trivial",
                   lease_epoch=lease["lease_epoch"], submission_id="sub")
    assert operation in ("submit_proof", "verify_draft")
    submit = service.verify_draft if operation == "verify_draft" else service.submit_proof
    return service, pool, request, submit(**request, wait_seconds=0)


def test_get_verification_job_reports_terminal_env_fault_without_resubmit(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db)
    park_on_worker_fault(service, pool, accepted)

    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", THREAD_FAULT))

    # Polling alone must surface the worker verdict: no resubmission involved.
    polled = service.get_verification_job(accepted["job_id"])
    assert polled["status"] == "FAILED" and polled["pending"] is False
    assert polled["result"]["execution_class"] == "ENV_FAULT"
    assert polled["result"]["retryable"] is False
    assert not polled["result"].get("verification_pending")
    assert not polled["result"].get("environment_unavailable")
    assert polled["result"]["suggested_action"] == ENV_FAULT_CAP_ACTION
    with db.transaction(write=False) as conn:
        submission = conn.execute("SELECT state,error FROM submission_attempts").fetchone()
    assert tuple(submission) == ("FAILED", ENV_FAULT_CAP_ACTION)


def test_polling_a_worker_completion_asks_for_resubmission(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, request, accepted = new_env_fault_pool(db, task_id="envdone")
    park_on_worker_fault(service, pool, accepted)

    # The verifier comes back and finishes the input after the Host stopped waiting.
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult(ok=True, guard_ok=True, errors=[], lean_error_digest="",
                                                  verifiable_fact="", duration_ms=1, peak_rss_mb=None,
                                                  backend="mock", compiler_checked=False))
    with db.transaction(write=False) as conn:
        assert conn.execute("SELECT status FROM verification_jobs").fetchone()[0] == "DONE"

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["pending"] is False
    assert not polled["result"].get("verification_pending")
    assert polled["result"]["retryable"] is True
    assert "resubmit" in polled["result"]["suggested_action"]

    # Resubmitting replays the stored verdict instead of dispatching a new attempt.
    resumed = service.submit_proof(**request, wait_seconds=5)
    assert resumed["ok"] is True
    assert service.get_verification_job(accepted["job_id"])["status"] == "DONE"


def test_polling_a_settled_job_is_safe_on_read_only_connections(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envreadonly")
    park_on_worker_fault(service, pool, accepted)
    # Settle the worker job so a writable connection would synchronize the receipt.
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", THREAD_FAULT))

    with closing(ProofMeshDB(db.dsn, read_only=True, must_exist=True, schema=db.schema)) as readonly:
        # Reporting commands reuse the service layer over a read-only connection; the
        # parked receipt comes back untouched because a read-only connection must not
        # attempt the synchronization at all (doing so raises on write).
        read_only_job = ProofMeshService(readonly, Verifier("mock")).get_verification_job(accepted["job_id"])
        assert read_only_job["status"] == "FAILED" and read_only_job["result"]["verification_pending"]
        synced = service.get_verification_job(accepted["job_id"])
        assert not synced["result"].get("verification_pending")


def test_retryable_terminal_result_keeps_the_submission_resumable(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "6")
    service, pool, request, accepted = new_env_fault_pool(db, task_id="envresume")
    _, first = park_on_worker_fault(service, pool, accepted)

    # The worker job then dies on memory: no larger tier is covered, so it ends
    # FAILED + RESOURCE_LIMIT with retryable=true.
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", "killed by cgroup: out of memory"))

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["pending"] is False
    assert polled["result"]["execution_class"] == "RESOURCE_LIMIT"
    assert polled["result"]["retryable"] is True
    assert not polled["result"].get("verification_pending")
    # The parked receipt cannot keep the previous attempt's execution evidence.
    assert polled["result"]["errors"][0] == "RESOURCE_LIMIT: OOM escalation unavailable (retry budget exhausted)"
    assert polled["result"]["suggested_action"] == "Provision a larger trusted verifier or increase the retry budget."
    # The parked attempt's failure attribution must not survive the synchronization.
    assert not polled["result"].get("failure_stage")

    # A receipt that advertises retryable must leave the original submission resumable.
    service.submit_proof(**request, wait_seconds=0.3)
    resumed = pool.claim_job("third", trusted=True, backend="mock", wait_seconds=5)["job"]
    assert resumed is not None and resumed["job_id"] != first["job_id"]
    complete(pool, "third", resumed, VerifyResult.failure("mock", THREAD_FAULT))


def test_async_resubmission_requeues_a_retryable_terminal(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "6")
    service, pool, request, accepted = new_env_fault_pool(db, task_id="envasync")
    _, first = park_on_worker_fault(service, pool, accepted)
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", "killed by cgroup: out of memory"))
    assert service.get_verification_job(accepted["job_id"])["result"]["retryable"] is True

    # Asynchronous callers (HTTP POST carries no wait_seconds) must requeue as well.
    resubmitted = service.submit_proof(**request, wait_seconds=0)
    assert resubmitted["pending"] is True
    claimed = pool.claim_job("third", trusted=True, backend="mock", wait_seconds=5)
    assert claimed["job"] is not None and claimed["job"]["job_id"] != first["job_id"]


def test_expired_worker_job_syncs_transport_terminal(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envexpire")
    park_on_worker_fault(service, pool, accepted)
    expired = VerifyResult.failure("mock", "retry from a current lease with a new submission id")
    expired.execution_class = "TRANSPORT"
    expired.retryable = True
    expired.counts_toward_job_outcome = False
    with db.transaction() as conn:
        conn.execute("""UPDATE verification_jobs SET status='EXPIRED',execution_class='TRANSPORT',
            result_json=? WHERE status='QUEUED'""", (json.dumps(expired.receipt()),))

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["pending"] is False
    assert polled["result"]["execution_class"] == "TRANSPORT"
    assert polled["result"]["retryable"] is True
    assert polled["result"]["error_code"] == "TRANSPORT_TIMEOUT"
    assert not polled["result"].get("verification_pending")


def test_polling_a_worker_diagnostic_keeps_the_verdict_evidence(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envlean")
    park_on_worker_fault(service, pool, accepted)
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult(ok=False, guard_ok=True, errors=["error: boom"],
                                                  lean_error_digest="boom", verifiable_fact="P 0",
                                                  duration_ms=1, peak_rss_mb=64, backend="mock",
                                                  compiler_checked=True, diagnostic="boom"))

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["pending"] is False
    assert polled["result"]["ok"] is False
    assert "finished" in polled["result"]["suggested_action"]
    # Evidence comes from the attempt that produced the verdict, not the parked one.
    assert polled["result"]["errors"] == ["error: boom"]
    assert polled["result"]["compiler_checked"] is True
    assert polled["result"]["peak_rss_mb"] == 64
    assert not polled["result"].get("failure_stage")


def test_sync_does_not_overwrite_a_concurrent_requeue(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envrace")
    park_on_worker_fault(service, pool, accepted)
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", THREAD_FAULT))

    with db.transaction() as conn:
        stale = conn.execute("SELECT * FROM public_verification_jobs WHERE job_id=?",
                             (accepted["job_id"],)).fetchone()
        assert json.loads(stale["result_json"])["verification_pending"] is True
        # A resubmission requeues the receipt between the read and the write.
        conn.execute("""UPDATE public_verification_jobs SET status='QUEUED',request_json='{}',
            result_json=NULL WHERE job_id=?""", (accepted["job_id"],))
        synced = service._sync_terminal_verification_job(conn, stale)
    # The status predicate must leave the newer row alone and report it back.
    assert synced["status"] == "QUEUED" and synced["result_json"] is None


def test_sync_does_not_overwrite_a_newer_verdict(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envrace2")
    park_on_worker_fault(service, pool, accepted)
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", THREAD_FAULT))

    with db.transaction() as conn:
        stale = conn.execute("SELECT * FROM public_verification_jobs WHERE job_id=?",
                             (accepted["job_id"],)).fetchone()
        # Another Host already wrote a different receipt for the same failed row.
        newer = dict(json.loads(stale["result_json"]), marker="other-host")
        conn.execute("UPDATE public_verification_jobs SET result_json=? WHERE job_id=?",
                     (json.dumps(newer), accepted["job_id"]))
        before = conn.execute("SELECT state FROM submission_attempts").fetchone()[0]
        synced = service._sync_terminal_verification_job(conn, stale)
        after = conn.execute("SELECT state FROM submission_attempts").fetchone()[0]
    # The receipt predicate must protect the other Host's write, and the submission
    # must not be marked FAILED on a write that never happened.
    assert json.loads(synced["result_json"])["marker"] == "other-host"
    assert json.loads(synced["result_json"])["verification_pending"] is True
    assert after == before


def test_draft_receipt_recomputes_the_budget_from_the_lease(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envdraft", operation="verify_draft")
    parked = park_on_worker_fault(service, pool, accepted)[0]
    assert isinstance(parked["result"]["budget"], dict)
    pool.record_heartbeat("second", trusted=True, backend="mock")
    second = pool.claim_job("second", trusted=True, backend="mock")["job"]
    complete(pool, "second", second, VerifyResult.failure("mock", THREAD_FAULT))
    # A later lease must be visible in the synchronized draft receipt.
    with db.transaction() as conn:
        conn.execute("UPDATE nodes SET session_deadline_at=NULL,lease_expires_at=? WHERE node_id='root'",
                     (time.time() + 100000,))

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["status"] == "FAILED" and polled["pending"] is False
    assert not polled["result"].get("verification_pending")
    assert polled["result"]["execution_class"] == "ENV_FAULT"
    assert polled["result"]["suggested_action"] == ENV_FAULT_CAP_ACTION
    assert polled["result"]["budget"]["remaining_seconds"] >= 99000


def test_sync_keeps_fallbacks_when_the_worker_verdict_omits_fields(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "2")
    service, pool, _, accepted = new_env_fault_pool(db, task_id="envfallback")
    park_on_worker_fault(service, pool, accepted)
    # Older partial verdicts carry neither an execution class nor an action string.
    with db.transaction() as conn:
        conn.execute("""UPDATE verification_jobs SET status='FAILED',execution_class='RESOURCE_LIMIT',
            result_json=? WHERE status='QUEUED'""",
            (json.dumps({"ok": False, "execution_class": None, "suggested_action": ""}),))

    polled = service.get_verification_job(accepted["job_id"])
    assert polled["result"]["execution_class"] == "RESOURCE_LIMIT"
    assert polled["result"]["suggested_action"] == "Verification failed after exhausting retries."
    assert polled["result"]["retryable"] is False


def test_latest_worker_job_prefers_the_newest_attempt(db):
    service = ProofMeshService(db, Verifier("mock"))
    public = dict(operation="submit_proof", member_id="alice", agent_id="alice", node_id="root",
                  lease_epoch=1, submission_id="sub", request_digest="digest")
    with db.transaction() as conn:
        # The distractor is inserted last (largest seq) so a matching bug picks it up.
        for job_id, status, digest in (("older", "DONE", "digest"),
                                       ("newer", "FAILED", "digest"),
                                       ("other", "EXPIRED", "other")):
            conn.execute("""INSERT INTO verification_jobs(job_id,kind,backend,source,expected_signature,
                created_at,status,result_json,execution_class,submission_operation,submission_member_id,
                submission_agent_id,node_id,submission_lease_epoch,submission_id,submission_request_digest)
                VALUES(?,'L1','mock',?,?,?,?,?,'ENV_FAULT','submit_proof','alice','alice','root',1,'sub',?)""",
                (job_id, SOURCE, SIGNATURE, time.time(), status, json.dumps({"status": status}), digest))
        newest = service._latest_worker_job(conn, public)
    assert newest["status"] == "FAILED"


def test_env_fault_cap_clears_worker_supplied_pending_flags(db, monkeypatch):
    monkeypatch.setenv("PROOFMESH_MAX_ENV_FAULT_ATTEMPTS", "1")
    now = time.time()
    fault = VerifyResult.failure("mock", "docker: Cannot connect to the Docker daemon")
    fault.execution_class = "ENV_FAULT"
    fault.retryable = True
    fault.counts_toward_job_outcome = False
    # A worker may still report these Host-only fields; the cap must not forward them.
    fault.verification_pending = True
    fault.environment_unavailable = True
    with db.transaction() as conn:
        conn.execute("""INSERT INTO verification_jobs(job_id,kind,backend,source,expected_signature,
            created_at,max_attempts,status,attempts,lease_epoch)
            VALUES('cap-flags','L1','mock',?,?,?,1,'CLAIMED',1,1)""", (SOURCE, SIGNATURE, now))
        conn.execute("""INSERT INTO verification_attempts(job_id,epoch,worker_id,wait_seconds,retry,finished_at,
            execution_class,retryable,counts_toward_job_outcome,env_result_json)
            VALUES('cap-flags',1,'worker',0,1,?,'ENV_FAULT',1,0,?)""",
            (now, json.dumps(fault.receipt(provenance=True))))
        result = finish_verification_failure(conn, "cap-flags", now, "mock", "attempts exhausted")
    assert result.execution_class == "ENV_FAULT" and result.retryable is False
    assert result.verification_pending is False and result.environment_unavailable is False
    assert result.suggested_action == ("ENV_FAULT retry limit reached (1 attempts); "
                                       "resubmit with a new submission_id or claim the node again")
