# Review guide: A Planar Self-Affine Set with Unequal Lower and Upper Box Dimensions

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000116](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033795](https://doi.org/10.5281/zenodo.25033795)
- **Source problem:** [arXiv:2612.11237](https://arxiv.org/abs/2612.11237)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 111 | `b574e23a1fea6abb5a0e2ab7a738ff9678609ab2a922e1b6e6678ba23dd44c2f` |
| [`Defs.lean`](Defs.lean) | 66 | `aa285ba6457eea74192380a49cacc7621bf4681743a5a15707b6c65eff0da5e6` |
| [`comparator.json`](comparator.json) | 15 | `32c5fb0ff808e1ed8fac36221f45be33cfd09fc2daf4af908d747541e3b48d41` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Banaji2612.main_target`
- **Exported answer/definition(s):** `Banaji2612.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Banaji2612

/-- A map `φ : ℝ² → ℝ²` (with the Euclidean metric on `EuclideanSpace ℝ (Fin 2)`) is an
*invertible affine contraction* (`arXiv:2612.11237`, Section 1.1) if `φ(x) = A(x) + b` for some
invertible `ℝ`-linear map `A ∈ GL₂(ℝ)` and translation `b ∈ ℝ²`, and `φ` is a strict contraction
with respect to Euclidean distance (`∃ c ∈ [0, 1), ∀ x y, dist (φ x) (φ y) ≤ c * dist x y`). -/
def IsInvertibleAffineContraction
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
     (b : EuclideanSpace ℝ (Fin 2)), ∀ x, φ x = A x + b) ∧
  (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y, dist (φ x) (φ y) ≤ c * dist x y)

/-- A subset `F ⊆ ℝ²` is a *self-affine set* (`arXiv:2612.11237`, Section 1.1) if `F` is a
nonempty compact attractor of a finite nonempty iterated function system of pairwise distinct
invertible affine contractions of `ℝ²`, i.e., `F = ⋃ i, φ i '' F`. -/
def IsSelfAffineSet (F : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  F.Nonempty ∧ IsCompact F ∧
  ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (φ : Fin ℓ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
    Function.Injective φ ∧
    (∀ i, IsInvertibleAffineContraction (φ i)) ∧
    F = ⋃ i : Fin ℓ, φ i '' F

/-- `coveringNumber E r` is `N_r(E)`: the smallest number of open Euclidean balls of radius `r`
in `ℝ²` needed to cover `E` (`arXiv:2612.11237`, Section 1.1). -/
noncomputable def coveringNumber (E : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : ℕ :=
  sInf { n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card ≤ n ∧ ∀ y, y ∈ E → ∃ x, x ∈ S ∧ y ∈ Metric.ball x r }

/-- The lower box dimension `\underline{dim}_B(E) = \liminf_{r \searrow 0} \frac{\log N_r(E)}{-\log r}`
(`arXiv:2612.11237`, Section 1.1), valued in `EReal`. -/
noncomputable def lowerBoxDim (E : Set (EuclideanSpace ℝ (Fin 2))) : EReal :=
  Filter.liminf
    (fun r : ℝ => ((Real.log (coveringNumber E r : ℝ) / (-Real.log r) : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- The upper box dimension `\overline{dim}_B(E) = \limsup_{r \searrow 0} \frac{\log N_r(E)}{-\log r}`
(`arXiv:2612.11237`, Section 1.1), valued in `EReal`. -/
noncomputable def upperBoxDim (E : Set (EuclideanSpace ℝ (Fin 2))) : EReal :=
  Filter.limsup
    (fun r : ℝ => ((Real.log (coveringNumber E r : ℝ) / (-Real.log r) : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- The box dimension of `E ⊆ ℝ²` exists iff its lower and upper box dimensions coincide
(`arXiv:2612.11237`, Section 1.1). -/
def BoxDimExists (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  lowerBoxDim E = upperBoxDim E

/-- **Open Question 1.3** (`\label{q:plane}`) of Amlan Banaji,
*Self-affine sets with distinct lower and upper box dimensions* (`arXiv:2612.11237`, Section 1.4):

> Does the box dimension of every self-affine set in `ℝ²` exist? -/
def BanajiOpenQuestion1_3 : Prop :=
  ∀ F : Set (EuclideanSpace ℝ (Fin 2)), IsSelfAffineSet F → BoxDimExists F

/-- Sanity anchor 1 (`arXiv:2612.11237`, Section 1.1): for every subset `E ⊆ ℝ²`,
`\underline{dim}_B(E) ≤ \overline{dim}_B(E)`. -/
theorem sanity_lower_le_upper :
    ∀ E : Set (EuclideanSpace ℝ (Fin 2)), lowerBoxDim E ≤ upperBoxDim E := by
  sorry

/-- Sanity anchor 2: the singleton `{0} ⊆ ℝ²` is a self-affine set with box dimension `0`. -/
theorem sanity_singleton_self_affine :
    IsSelfAffineSet {(0 : EuclideanSpace ℝ (Fin 2))} ∧
    lowerBoxDim {(0 : EuclideanSpace ℝ (Fin 2))} = 0 ∧
    upperBoxDim {(0 : EuclideanSpace ℝ (Fin 2))} = 0 ∧
    BoxDimExists {(0 : EuclideanSpace ℝ (Fin 2))} := by
  sorry

/-- Sanity anchor 3: the unit horizontal segment `[0, 1] × {0} ⊆ ℝ²` is a self-affine set
with box dimension `1`. -/
theorem sanity_unit_segment_self_affine :
    let I : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0}
    IsSelfAffineSet I ∧
    lowerBoxDim I = 1 ∧
    upperBoxDim I = 1 ∧
    BoxDimExists I := by
  sorry

/-- Sanity anchor 4: the unit square `[0, 1] × [0, 1] ⊆ ℝ²` is a self-affine set
with box dimension `2`. -/
theorem sanity_unit_square_self_affine :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
    IsSelfAffineSet Q ∧
    lowerBoxDim Q = 2 ∧
    upperBoxDim Q = 2 ∧
    BoxDimExists Q := by
  sorry

/-- Open truth value of Open Question 1.3 (`arXiv:2612.11237`, Section 1.4): `true` if the box
dimension of every self-affine set in `ℝ²` exists, `false` otherwise. -/
def answer : Bool := sorry

/-- Main target: settle Open Question 1.3 of Banaji (`arXiv:2612.11237`, Section 1.4)
affirmatively or negatively, according to `answer`. -/
theorem main_target :
    if answer then BanajiOpenQuestion1_3 else ¬ BanajiOpenQuestion1_3 := by
  sorry

end Banaji2612

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ BanajiOpenQuestion1_3 (with answer := false), i.e., there exists a nonempty compact planar self-affine set F subset R^2 (attractor of a finite nonempty injective family of invertible Euclidean affine contractions) whose lower and upper box dimensions differ. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The main theorem ¬ BanajiOpenQuestion1_3 (existence of a planar self-affine set without box dimension) is fully mechanized in Lean using only standard axioms via the (alpha = 4, M = 64) instantiation of the mixed-dominance upper-triangular IFS (IFS.lean, UpperDim.lean, LowerDim.lean, Solution.lean). The streamlined 6-map dyadic instantiation (Theorem 1), the 6-map strongly separated R^3 lift (Corollary 2, Open Question 1.5), and the 5-map refinement remark (Remark 7) are prose-only in the Research Note.
- **Statement divergences from source paper:** Two transparent differences between the Lean files and the Research Note: (1) Banaji2612.BanajiOpenQuestion1_3 formalizes verbatim Open Question 1.4 (Section 1.4, label q:plane) of arXiv:2612.11237; the suffix 1_3 in the Lean identifier reflects an off-by-one shift because Conjecture 1.1 shares the theorem counter. (2) Both the Lean formalization and the Research Note prove ¬ BanajiOpenQuestion1_3 via the same mixed-dominance upper-triangular planar mechanism, but with different parameter instantiations: the archived Lean proof instantiates the construction at (alpha = 4, M = 64) (64^8 + 64 maps, lowerBoxDim <= 31/24 < 4/3 <= upperBoxDim), whereas the Research Note presents the simplified 6-map dyadic instantiation (lowerBoxDim <= 9/8 < 8/7 <= upperBoxDim), the 6-map R^3 SSC lift (Corollary 2, Open Question 1.5), and the 5-map refinement remark.

## 3. Proof architecture and module map

Defs.lean defines invertible affine contractions, planar self-affine sets, open-ball covering numbers, lower and upper box dimensions, and BanajiOpenQuestion1_3. IFS.lean constructs the mixed-dominance upper-triangular planar IFS at (alpha = 4, M = 64) with Liouville parameter tVal, proves injectivity, contractivity, compactness, and containment of the unit diagonal segment in attractor tVal. UpperDim.lean proves upperBoxDim (attractor tVal) >= 4/3 via coprime residue covering and sliver packing at resonance scales, while LowerDim.lean proves lowerBoxDim (attractor tVal) <= 31/24 via peak-exponent stopping cutsets and rational-grid collapse; Solution.lean combines these bounds to derive ¬ BanajiOpenQuestion1_3.

Total Lean source: **6 modules** (**3,085 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 111 | `IsInvertibleAffineContraction` (L16), `IsSelfAffineSet` (L25), `coveringNumber` (L34), `lowerBoxDim` (L40), `upperBoxDim` (L47), `BoxDimExists` (L54), +7 more |
| [`Defs.lean`](Defs.lean) | 66 | `IsInvertibleAffineContraction` (L16), `IsSelfAffineSet` (L25), `coveringNumber` (L34), `lowerBoxDim` (L40), `upperBoxDim` (L47), `BoxDimExists` (L54), +1 more |
| [`IFS.lean`](IFS.lean) | 1023 | Alphabet and Linear/Affine Maps for `(α, M) = (4, 64)` — `R2` (L15), `mkR2` (L17), `r2_ext` (L22), `dist_sq_r2` (L28), `norm_sq_r2` (L33), `dist_mkR2_lt` (L38), +85 more |
| [`LowerDim.lean`](LowerDim.lean) | 1233 | Lemma 3: Peak-Exponent Function `f_L`, `E_peak`, Matrix Bounds, and Cutset `T_N` — `countF` (L14), `countG` (L15), `countF_nil` (L17), `countG_nil` (L18), `countF_cons_F` (L20), `countF_cons_G` (L23), +62 more |
| [`Solution.lean`](Solution.lean) | 33 | `answer` (L14), `main_target` (L16) |
| [`UpperDim.lean`](UpperDim.lean) | 619 | Helper: Finite Cover of the Invariant Box `[0, 2] × [0, 1]` — `exists_finite_cover_attractor` (L14), `pNat_mod_64` (L60), `pNat_coprime_qNat` (L82), `fWordOfNat` (L89), `applyWord_fWordOfNat` (L98), `exists_fWord_translation` (L166), +7 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-18-000116`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Banaji2612.main_target'
```
