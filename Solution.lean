module

public import Defs
public import IFS
public import UpperDim
public import LowerDim

@[expose] public section

namespace Banaji2612

/-- Open Question 1.3 (`arXiv:2612.11237`, Section 1.4) is FALSE: there exists a planar
self-affine set whose lower and upper box dimensions differ. -/
def answer : Bool := false

theorem main_target :
    if answer then BanajiOpenQuestion1_3 else ¬ BanajiOpenQuestion1_3 := by
  simp only [answer, Bool.false_eq_true, ↓reduceIte]
  intro hQ
  have hbox : BoxDimExists (attractor tVal) := hQ (attractor tVal) attractor_isSelfAffine_tVal
  have hlo : lowerBoxDim (attractor tVal) ≤ ((31 / 24 : ℝ) : EReal) :=
    lowerBoxDim_attractor_tVal_le
  have hhi : ((4 / 3 : ℝ) : EReal) ≤ upperBoxDim (attractor tVal) :=
    upperBoxDim_attractor_tVal_ge
  rw [BoxDimExists] at hbox
  rw [hbox] at hlo
  have hle : ((4 / 3 : ℝ) : EReal) ≤ ((31 / 24 : ℝ) : EReal) := hhi.trans hlo
  have hreal : (4 / 3 : ℝ) ≤ 31 / 24 := EReal.coe_le_coe_iff.mp hle
  norm_num at hreal

end Banaji2612

end
