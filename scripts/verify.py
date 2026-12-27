"""Bounded one-pass verification. A subprocess is submitted just once per node."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory, mkdtemp
import difflib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
CFG = json.loads(Path("comparator.json").read_text())
META = json.loads(Path("formalization.yaml").read_text())
NAMES = CFG["theorem_names"]
AX = ["propext", "Classical.choice", "Quot.sound"]
BASE = Path("checks")
JOBS = int(os.environ["JOBS"])
AUDIT = ROOT / ".lake/audit"
CHECKER = Path("/opt/palomar/bin/con-ron")
CHECKSUM = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def contract():
    require(CFG == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=META["alignment"]["targets"], permitted_axioms=AX),
            "submitted configuration differs from the contract")
    require(len(NAMES) == len(set(NAMES)) > 0, "duplicate or empty target list")
    st = META["status"]
    require(st["sorry_count"] == st["sorry_in_definitions"] == 0 and st["axioms"] == AX, "status")
    require([r["declaration"] for r in st["main_results"]] == NAMES, "result order")
    require(all(r["file"] == "Solution.lean" and r["sorry_count"] == 0 and
                r["comparator_config"] == "comparator.json" and set(r["axioms"]) <= set(AX)
                for r in st["main_results"]), "result metadata")
    require(sha(CHECKER) == CHECKSUM, "wrong con-ron release")
    require(not os.environ.get("LEAN_PATH"), "unexpected LEAN_PATH")
    require(all(os.environ[v] == "1" for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
            "MKL_NUM_THREADS", "LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS", "NUMEXPR_NUM_THREADS")),
            "unexpected thread settings")
    require(os.environ["PYTHONHASHSEED"] == "0", "Python hash seed")


def run(name, *command):
    log = OUT / (name + ".raw")
    with log.open("wb") as stream:
        p = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    require(p.returncode == 0, f"{name} exit {p.returncode}, see {log}")
    return log.read_text()


def sources():
    lean = sorted(Path("Perm").glob("*.lean")) + [Path("Solution.lean"), Path("Axioms.lean")]
    registry = {str(p.with_suffix("")).replace("/", "."): p for p in lean}
    reachable = set()
    pending = ["Axioms"]
    while pending:
        name = pending.pop()
        if name in reachable or name == "Mathlib":
            continue
        require(name in registry, f"unexpected dependency {name}")
        reachable.add(name)
        src = registry[name].read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|extern|implemented_by)\b",
                              src), name)
        pending.extend(re.findall(r"^(?:public )?import (\S+)", src, re.M))
    require(reachable == registry.keys(), sorted(registry.keys() - reachable))
    problem = Path("Challenge.lean").read_text()
    require(problem.count("sorry") == problem.count(":= by sorry") == len(NAMES)
            and "native_decide" not in problem, "statement holes")
    queries = re.findall(r"^#print axioms (\S+)$", Path("Axioms.lean").read_text(), re.M)
    require(queries == NAMES, "axiom queries")
    tracked = lean + list(map(Path, ["Challenge.lean", "lean-toolchain", "lake-manifest.json",
                                     "lakefile.toml", "comparator.json", "LICENSE"]))
    return [f"{len(reachable)} non-problem Lean modules, no proof holes or new axioms",
            f"{len(NAMES)} independent problem slots"] + [f"{sha(p)}  {p}" for p in sorted(tracked)]


def build():
    version = run("toolchain", "lean", "--version").strip()
    require("version 4.36.0," in version, version)
    output = run("build", "lake", "build", "Challenge", "Solution")
    expected = []
    for i, line in enumerate(Path("Challenge.lean").read_text().splitlines(), 1):
        if line.startswith("theorem "):
            start = i
        if line.endswith(":= by sorry"):
            expected.append(start)
    found = [int(i) for i in re.findall(r"^warning: Challenge.lean:(\d+):\d+: declaration uses .sorry.",
                                       output, re.M)]
    require(sorted(found) == expected, "unexpected Challenge warnings")
    require(not any("warning:" in row and "Challenge.lean:" not in row for row in output.splitlines()),
            "unexpected build warnings")
    require("Build completed successfully" in output, "build footer")
    return [version, "PASS lake build Challenge Solution",
            f"{len(found)} expected statement-slot diagnostics, zero solution warnings"]


def axioms():
    text = run("axioms", "lake", "env", "lean", "-j1", "Axioms.lean")
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([n for n, _ in rows] == NAMES, "unexpected #print axioms output")
    result = []
    for name, vals in rows:
        seen = {a.strip() for a in vals.split(",") if a.strip()}
        require(seen <= set(AX), (name, seen))
        result.append(name + " PASS standard axiom subset")
    require("warning:" not in text and "error:" not in text, "axiom diagnostics")
    return result


def comparator():
    with TemporaryDirectory(dir=OUT, prefix="config-") as td:
        temp = Path(td) / "two-kernels.json"
        command = [str(CHECKER), "--jobs=2", "--verified"]
        enriched = dict(CFG, external_kernels={"con-ron": command})
        temp.write_text(json.dumps(enriched, ensure_ascii=False, indent=2) + "\n")
        text = run("comparator", "lake", "comparator", "--config", str(temp))
    kernels = ["con-ron", "Lean default"]
    require(re.findall(r"^Running (.+) kernel on solution$", text, re.M) == kernels, "kernel set")
    accepts = re.findall(r"^(.+) kernel accepts the solution$", text, re.M)
    require(accepts == kernels and "kernel rejected" not in text, "kernel verdict")
    return [f"comparator.json SHA-256 {sha(Path('comparator.json'))}",
            f"{len(NAMES)} named statements and dependency axioms checked",
            " ".join(command), "con-ron SHA-256 " + CHECKSUM] + [
            k + " kernel accepts the solution" for k in accepts] + ["lake comparator exit 0"]


def external(name):
    return run(name, sys.executable, "-B", "scripts/" + name + ".py").splitlines()


def task(name, work):
    rows = work()
    require(rows, name + " gave empty results")
    (OUT / (name + ".txt")).write_text("\n".join(rows) + "\n")
    return name


def compare(names):
    for name in sorted(names):
        file = name + ".txt"
        fresh = OUT / file
        ref = BASE / file
        if fresh.read_bytes() != ref.read_bytes():
            delta = difflib.unified_diff(ref.read_text().splitlines(), fresh.read_text().splitlines(),
                                        fromfile=str(ref), tofile=str(fresh), lineterm="")
            raise ValueError("\n".join(delta))
        print("MATCH", file, flush=True)


def execute():
    contract()
    jobs = {
        "build": (build, set()),
        "sources": (sources, set()),
        "finite": (lambda: external("finite"), set()),
        "palomar": (lambda: external("palomar"), set()),
        "comparator": (comparator, {"build", "sources", "palomar"}),
        "axioms": (axioms, {"build"}),
    }
    require(len(sys.argv) == 1, "usage: verify.sh")
    require(all((BASE / (name + ".txt")).is_file() for name in jobs), "missing baseline")
    print("One pass,", JOBS, "workers,", OUT, flush=True)
    done, waiting, live = set(), dict(jobs), {}
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        while waiting or live:
            for name, (fn, deps) in list(waiting.items()):
                if deps <= done:
                    del waiting[name]
                    live[pool.submit(task, name, fn)] = name
            require(live, "dependency cycle")
            for f in wait(live, return_when=FIRST_COMPLETED).done:
                name = live.pop(f)
                done.add(f.result())
                print("PASS", name, flush=True)
    compare(done)
    print("PASS", len(NAMES), "theorems. Both kernels accepted.", flush=True)


if __name__ == "__main__":
    AUDIT.mkdir(parents=True, exist_ok=True)
    OUT = Path(mkdtemp(dir=AUDIT, prefix="verify-"))
    execute()
