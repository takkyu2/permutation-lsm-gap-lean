# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) · [Proofs](../Solution.lean) · [Proof roadmap](Proof.md) · [Verification log](../checks/verification.log) · [Comparator output](../checks/comparator.raw) · [Input manifest](../checks/sources.txt) · [Palomar static log](../checks/registry.log)

This document records the complete Linux `x86_64` verification executed on
2026-12-27 UTC (`08:24:17` to `08:31:39` UTC) for all 59 comparison targets in
[`comparator.json`](../comparator.json), together with the post-packaging
comment-only integrity check and `PalomarSubmission` static validation on this
standalone repository.

## Scope of verification checks

1. **Independent specification and proof isolation.**
   [`Challenge.lean`](../Challenge.lean) imports only `Mathlib` and declares
   all model definitions and the 59 target theorems (with `by sorry` only at
   those 59 slots, and zero `sorry` in definitions).
   [`Solution.lean`](../Solution.lean) and its 119 local modules under `Perm/`
   never import `Challenge.lean`; model definitions on the solution side live
   in [`Perm/Model.lean`](../Perm/Model.lean) in matching order.
2. **Exact contract and axiom audit.**
   [`comparator.json`](../comparator.json) lists exactly the four Palomar keys
   (`challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms`)
   with no `external_kernels` key, in the exact order of
   [`formalization.yaml`](../formalization.yaml) (`alignment.targets` and
   `status.main_results`). [`Axioms.lean`](../Axioms.lean) executes
   `#print axioms` on all 59 targets; all 59 depend solely on
   `[propext, Classical.choice, Quot.sound]`, and source scanning confirms zero
   `sorry`, `admit`, `axiom`, `native_decide`, `sorryAx`, `unsafe`, `extern`,
   or `implemented_by` tokens across all 121 non-problem Lean files.
3. **Dual-kernel Lake Comparator replay.**
   During Linux verification, [`scripts/verify.py`](../scripts/verify.py)
   writes a temporary configuration under `.lake/audit/` adding
   `con-ron --jobs=2 --verified` (after verifying its pinned SHA-256) and runs
   `lake comparator --config <temp>` inside Linux `bubblewrap`. Both `con-ron`
   (64,222 exported declarations including reachable Mathlib and Lean core
   dependencies) and Lean's default kernel (`leanchecker`) accept the solution.
4. **Independent exact rational cross-check.**
   [`scripts/finite.py`](../scripts/finite.py) performs deterministic Cartesian
   enumeration using exact integer and rational arithmetic (`fractions.Fraction`)
   to verify the 18-state doublet polynomial and orientation difference, the
   $S_4$ character table and regular-representation cycle-fixed dimensions
   (`1, 0, 2, 3, 0`), the five $N = 4$ ring floors (`0, 10, 6, 8, 24`), all 625
   Bose–Hubbard configurations (120 collision-free across six 20-cycles, 505
   colliding, 16 return paths per clear vertex, and the exact matrix identity
   $2 B^{\top} B = 20 (8 I - 2 K + K^2)$ on the six cyclic orders), and the
   $U = 1000$ rational
   separation bounds (`-27888/13889 < -1003/500 < -2487/1240` and
   `-5971/3100`). No Lean module reads this script.

## Observed Linux VM run

The timed single-pass verification (`./verify.sh`, `VERIFY_JOBS=4`, single
thread per worker via `weakLeanArgs = ["-j1"]`, `LEAN_NUM_THREADS=1`,
`LEAN_IMPORT_WORKERS=1`, `OMP_NUM_THREADS=1`, `PYTHONHASHSEED=0`) ran from an
empty project `.lake/build` directory (reusing only the pinned Mathlib v4.36.0
package cache) on `x86_64` Linux from `2026-12-27T08:24:17Z` to
`2026-12-27T08:31:39Z` (**442 seconds** wall time, exit code 0). All six
pipeline stages (`sources`, `finite`, `palomar`, `build`, `axioms`,
`comparator`) passed and matched their saved baselines byte-for-byte
([`checks/verification.log`](../checks/verification.log)).

| Stage | Outcome | Saved evidence |
| --- | --- | --- |
| Source closure and hygiene | 122 `module` Lean files (121 proof/axiom modules, 59 `Challenge.lean` slots), 0 holes or extra axioms | [`checks/sources.txt`](../checks/sources.txt) |
| Build (`lake build Challenge Solution`) | Exit 0; 59 expected `sorry` diagnostics at `Challenge.lean` slots, 0 warnings in `Solution`/`Perm` | [`checks/build.txt`](../checks/build.txt) · [`checks/build.raw`](../checks/build.raw) |
| Axiom check (`Axioms.lean`) | Exit 0; all 59 targets within `[propext, Classical.choice, Quot.sound]` | [`checks/axioms.txt`](../checks/axioms.txt) · [`checks/axioms.raw`](../checks/axioms.raw) |
| Dual-kernel `lake comparator` | Exit 0; `con-ron --jobs=2 --verified` accepted 64,222 declarations; Lean default kernel accepted | [`checks/comparator.txt`](../checks/comparator.txt) · [`checks/comparator.raw`](../checks/comparator.raw) |
| Palomar static checks | Pass (`v0.4`, 59 targets, Apache-2.0 hash match, 9 pinned packages, `< 500 MiB`) | [`checks/palomar.txt`](../checks/palomar.txt) · [`checks/registry.log`](../checks/registry.log) |
| Independent rational checks | Pass; exact integer/rational verification matched baseline | [`scripts/finite.py`](../scripts/finite.py) · [`checks/finite.txt`](../checks/finite.txt) |

Note on `checks/comparator.raw`: the two diagnostic lines concerning ordering
of `Nat.mul._f` and `Nat.mul` are standard output of the exporter/checker tool
and are immediately followed by acceptance lines from both `con-ron` and Lean's
default kernel.

## Non-comment Lean integrity across standalone packaging

During packaging into this standalone public-ready repository, **no non-comment
Lean code was modified** in any of the 122 `.lean` files:

1. **Comments only in two files:** In [`Challenge.lean`](../Challenge.lean)
   (958 physical lines, preserving all 59 theorem line numbers identically) and
   [`Perm/Model.lean`](../Perm/Model.lean) (592 physical lines), only docstring
   comments were translated to clean English and aligned precisely with the
   formal definitions (for instance, removing the reference to external notes
   and noting that `Nearest` imposes no positivity condition on hopping
   amplitudes). All other 120 `.lean` files (`Solution.lean`, `Axioms.lean`,
   and 118 modules under `Perm/`) remain **byte-for-byte identical** to the
   Linux VM-verified build.
2. **Comment-stripped byte identity:** Stripping all Lean block and line
   comments across all 122 `.lean` files produces the exact same SHA-256 digest
   `f607f882c28701e4f9ec92073d8fe797ebd7dad9bbe46a87777790523d9d6889` before and
   after packaging (**0 non-comment byte differences** and **0 line-number
   shifts**).
3. **Updated release metadata and English documentation:** Updated
   [`formalization.yaml`](../formalization.yaml) to standalone `v0.4`
   `original-proof` provenance with verified background literature, updated
   [`CITATION.cff`](../CITATION.cff), added
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
   and offline [`scripts/check.py`](../scripts/check.py), updated
   [`checks/sources.txt`](../checks/sources.txt) and
   [`checks/palomar.txt`](../checks/palomar.txt) for the cleaned docstrings and
   `original-proof` classification, and replaced the Japanese notes with the
   English documentation suite (`README.md`, `docs/Proof.md`,
   `docs/Verification.md`).

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host | `x86_64` Linux, Python `3.12.3`, PyYAML `6.0.1`, `bubblewrap` |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages in [`lake-manifest.json`](../lake-manifest.json)) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| [`comparator.json`](../comparator.json) SHA-256 | `a515c07e94efe155d9742aca4aa4a3ac8d24acb062cfa5951d6103895595960b` |
| [`Challenge.lean`](../Challenge.lean) (packaged) | 958 lines, 45,839 bytes (within Palomar's 1,000-line / 100 KiB limit; exceeds the 300-line / 32 KiB review guideline because all seven model families are specified self-contained in one file), SHA-256 `8b5d9663a6dfbde0ff1361ac4097bd6b94589799c6d8a9bfa3110516aeb1ff37` |
| VM-verified raw `Lean SHA256` (122 files) | `11e4a314b3c7cf0068f28bb616bde6cdf3a266f2f62ff7200421e442aef25612` |
| Packaged raw `Lean SHA256` (122 files) | `aabd2152d8d07cade07be433f23f7cb001d740958df35887ea34d153f6401d45` |
| Comment-stripped Lean code SHA-256 (unchanged) | `f607f882c28701e4f9ec92073d8fe797ebd7dad9bbe46a87777790523d9d6889` |
| Lean source inventory | 122 `module` files (13,168 total lines; max 958 lines) |

## PalomarSubmission static checks

Against [`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we validated
`formalization.yaml` (`load_formalization_metadata`, `normalized_provenance`,
`declared_orcids`), `comparator.json` (`load_comparator_config`), `LICENSE`
(`repository_license_file`), `lean-toolchain` (`supported_toolchain`),
`lake-manifest.json` (`manifest_packages`), and all 122 Lean source files
(`inspect_lean_sources`, `MAX_CHALLENGE_LINES`, `MAX_CHALLENGE_BYTES`,
`MAX_SOURCE_BYTES`). Every static check passed with zero errors, as recorded in
[`checks/registry.log`](../checks/registry.log).

## Reproducing the verification

To run the offline source, manifest, metadata, and exact rational checks on any
host without invoking Lean or creating `.lake/`:

```sh
python3 -B scripts/check.py
```

To reproduce the full clean Lean build, axiom audit, and dual-kernel
`lake comparator` verification on an `x86_64` Linux host with `elan`,
`bubblewrap`, and Palomar's `con-ron` (`/opt/palomar/bin/con-ron`) and
`PalomarSubmission` (`/opt/palomar/PalomarSubmission`) installed:

```sh
lake exe cache get
./verify.sh
```

Hosted Palomar Registry runner execution and registry acceptance decisions are
outside the scope of this local self-assessment.
