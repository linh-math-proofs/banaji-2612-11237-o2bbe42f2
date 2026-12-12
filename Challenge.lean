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
