"""Read-only checks with the local Palomar registry tools. No hosted submission."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import yaml

PAL = Path(os.environ.get("PALOMAR_SUBMISSION", "/opt/palomar/PalomarSubmission")).resolve()
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PAL))
from scripts import source_requirements as sr, submission_contract as sc, verify_submission as vs


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def check():
    os.chdir(ROOT)
    require(vs.ROOT == PAL, "unexpected checker installation")
    meta = sc.load_formalization_metadata(ROOT / "formalization.yaml")
    prov = sc.normalized_provenance(meta)
    cfg = vs.load_comparator_config(ROOT / "comparator.json")
    require(meta["alignment"]["targets"] == cfg["theorem_names"], "target mismatch")
    require(sc.declared_orcids(meta, prov) == ["0009-0002-7439-7066"], "author identifier")
    require(set(cfg) == vs.COMPARATOR_REQUIRED_KEYS and
            set(cfg["permitted_axioms"]) == vs.STANDARD_AXIOMS, "submission config")
    print(meta["version"], prov["result_origin"], prov["repository_role"], len(cfg["theorem_names"]), "targets")
    lic = vs.repository_license_file(ROOT)
    citation = yaml.safe_load(Path("CITATION.cff").read_text())
    require(lic.name == "LICENSE" and meta["project"]["license"] == citation["license"] == "Apache-2.0"
            and digest(lic) == "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Apache text or metadata mismatch")
    print("LICENSE Apache-2.0", digest(lic))
    tool = Path("lean-toolchain").read_text().strip()
    require(tool == "leanprover/lean4:v4.36.0", "Lean version")
    ver = vs.supported_toolchain(tool)
    checked = json.loads((PAL / "checker-revisions.json").read_text())["checkers"][tool]
    con = Path("/opt/palomar/bin/con-ron")
    require(checked["binary_sha256"]["con-ron"] == digest(con), "checker revision")
    print("Lean", ver, "con-ron", checked["release_tag"], digest(con))
    deps = vs.manifest_packages(ROOT)
    math, = [p for p in deps if p["name"] == "mathlib"]
    require(vs.allowed_roots()[1][math["repository"].lower()]["include_semver_release_tags"],
            "Mathlib must be allowed")
    require(math["revision"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Mathlib pin")
    lib = ROOT / ".lake/packages/mathlib"
    def pins(root):
        return {p["name"]: (p["url"], p["rev"]) for p in
                json.loads((root / "lake-manifest.json").read_text())["packages"]}
    actual = pins(ROOT)
    del actual["mathlib"]
    require(actual == pins(lib) and (lib / "lean-toolchain").read_text().strip() == tool, "manifest closure")
    print(len(deps), "packages, mathlib v4.36.0", math["revision"])
    result, errors = sr.inspect_lean_sources(ROOT)
    require(not errors, errors)
    files = sr.lean_source_files(ROOT)
    raw = subprocess.check_output(["lean", "-j1", "--deps-json", *files])
    imports = json.loads(raw)["imports"]
    headers = {f: vs.parse_lean_header(json.dumps({"imports": [imp]}))
               for f, imp in zip(files, imports, strict=True)}
    require(all(h.is_module for h in headers.values()), "module header")
    require(all("Challenge" not in h.imports for h in headers.values()), "problem imported")
    challenge = ROOT / "Challenge.lean"
    require(headers[challenge].imports == ("Mathlib",), "challenge imports")
    lines = sr.physical_lines(challenge.read_text())
    require(lines <= vs.MAX_CHALLENGE_LINES and challenge.stat().st_size <= vs.MAX_CHALLENGE_BYTES,
            "problem size")
    print(result["files_checked"], "Lean modules. Largest", max(sr.physical_lines(p.read_text()) for p in files))
    print("Challenge Mathlib only", lines, "lines", challenge.stat().st_size, "bytes")
    total = 0
    for wd, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(set(dirs) - {".git", ".lake"})
        for name in names:
            p = Path(wd) / name
            if name != ".git":
                require(p.is_file() and not p.is_symlink(), p)
                total += p.stat().st_size
    require(total <= vs.MAX_SOURCE_BYTES, "source tree limit")
    print("PASS source tree within", vs.MAX_SOURCE_BYTES, "bytes excluding .lake and .git")


if __name__ == "__main__":
    check()
