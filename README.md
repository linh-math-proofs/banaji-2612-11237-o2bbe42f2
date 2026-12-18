# A Planar Self-Affine Set with Unequal Lower and Upper Box Dimensions

[![Palomar Verified (PALOMAR-2026-12-18-000116)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000116](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033795](https://doi.org/10.5281/zenodo.25033795)  
**Source Problem:** [arXiv:2612.11237](https://arxiv.org/abs/2612.11237)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033795)

We formalize in Lean a proof that there exists a planar self-affine set F subset R^2 whose lower and upper box dimensions are unequal (so its box dimension does not exist), answering Open Question 1.4 of Amlan Banaji (arXiv:2612.11237) in the negative. The Lean-verified construction instantiates a mixed-dominance upper-triangular planar iterated function system of invertible affine contractions at parameters (alpha = 4, M = 64) with a Liouville shift parameter, whose attractor satisfies lower_dim_B(F) <= 31/24 < 4/3 <= upper_dim_B(F). In addition, the companion research note (prose-only, not formalized in Lean) presents a streamlined six-map dyadic planar instantiation with lower_dim_B(F) <= 9/8 < 8/7 <= upper_dim_B(F) and lifts those six maps into R^3 by a rapid one-dimensional Cantor contraction to obtain a strongly separated self-affine set with lower_dim_B <= 227/200 < 8/7 <= upper_dim_B, answering Banaji's Open Question 1.5 in the negative.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (3,085 lines total), including the 111-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (111 lines, SHA-256 `b574e23a1fea6abb…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Banaji2612.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Banaji2612.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Banaji2612.IsInvertibleAffineContraction` | Invertible affine contraction φ(z) = Az + τ with A in GL_2(R) and Euclidean Lipschitz constant < 1 |
| `Banaji2612.IsSelfAffineSet` | Nonempty compact attractor F subset R^2 of a finite injective IFS of invertible affine contractions |
| `Banaji2612.coveringNumber` | N_r(E), minimum number of open Euclidean balls of radius r covering E |
| `Banaji2612.lowerBoxDim` | lower_dim_B(E) = liminf_{r -> 0+} log N_r(E) / (-log r) in EReal |
| `Banaji2612.upperBoxDim` | upper_dim_B(E) = limsup_{r -> 0+} log N_r(E) / (-log r) in EReal |
| `Banaji2612.BoxDimExists` | Existence of box dimension: lower_dim_B(E) = upper_dim_B(E) |
| `Banaji2612.BanajiOpenQuestion1_3` | Banaji arXiv:2612.11237 Open Question 1.4 (label q:plane): ∀ F, IsSelfAffineSet F -> BoxDimExists F |
| `Banaji2612.attractor` | Planar self-affine attractor F^(s) of the mixed-dominance upper-triangular IFS (at (alpha, M) = (4, 64) in Lean) |
| `Banaji2612.upperBoxDim_attractor_tVal_ge` | Resonance lower bound on upper_dim_B (4/3 in Lean's (4, 64) instantiation; 8/7 in the 6-map note) |
| `Banaji2612.lowerBoxDim_attractor_tVal_le` | Off-resonance upper bound on lower_dim_B (31/24 in Lean's (4, 64) instantiation; 9/8 in the 6-map note) |
| `Banaji2612.main_target` | Negative resolution of Banaji's planar Open Question 1.4 (¬ BanajiOpenQuestion1_3) |

**Scope:** Proves ¬ BanajiOpenQuestion1_3 (with answer := false), i.e., there exists a nonempty compact planar self-affine set F subset R^2 (attractor of a finite nonempty injective family of invertible Euclidean affine contractions) whose lower and upper box dimensions differ. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The main theorem ¬ BanajiOpenQuestion1_3 (existence of a planar self-affine set without box dimension) is fully mechanized in Lean using only standard axioms via the (alpha = 4, M = 64) instantiation of the mixed-dominance upper-triangular IFS (IFS.lean, UpperDim.lean, LowerDim.lean, Solution.lean). The streamlined 6-map dyadic instantiation (Theorem 1), the 6-map strongly separated R^3 lift (Corollary 2, Open Question 1.5), and the 5-map refinement remark (Remark 7) are prose-only in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-18-000116`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `b574e23a1fea6abb…`, `Defs.lean` `aa285ba6457eea74…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2
cd banaji-2612-11237-o2bbe42f2
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Banaji2612.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`IFS.lean`](IFS.lean), [`LowerDim.lean`](LowerDim.lean), [`UpperDim.lean`](UpperDim.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_banaji_2612_11237_o2bbe42f2,
  author       = {Linh V. H. Le},
  title        = {A Planar Self-Affine Set with Unequal Lower and Upper Box Dimensions},
  year         = {2026},
  doi          = {10.5281/zenodo.25033795},
  url          = {https://doi.org/10.5281/zenodo.25033795}
}
```
