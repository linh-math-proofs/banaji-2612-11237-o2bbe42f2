module

public import IFS
public import UpperDim
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace Banaji2612

/-! ### Lemma 3: Peak-Exponent Function `f_L`, `E_peak`, Matrix Bounds, and Cutset `T_N` -/

def countF (σ : List SymType) : ℕ := σ.count SymType.F
def countG (σ : List SymType) : ℕ := σ.count SymType.G

lemma countF_nil : countF [] = 0 := rfl
lemma countG_nil : countG [] = 0 := rfl

lemma countF_cons_F (σ : List SymType) : countF (SymType.F :: σ) = countF σ + 1 := by
  simp [countF]

lemma countF_cons_G (σ : List SymType) : countF (SymType.G :: σ) = countF σ := by
  simp [countF]

lemma countG_cons_F (σ : List SymType) : countG (SymType.F :: σ) = countG σ := by
  simp [countG]

lemma countG_cons_G (σ : List SymType) : countG (SymType.G :: σ) = countG σ + 1 := by
  simp [countG]

lemma countF_append (σ₁ σ₂ : List SymType) : countF (σ₁ ++ σ₂) = countF σ₁ + countF σ₂ := by
  simp [countF, List.count_append]

lemma countG_append (σ₁ σ₂ : List SymType) : countG (σ₁ ++ σ₂) = countG σ₁ + countG σ₂ := by
  simp [countG, List.count_append]

lemma countF_add_countG (σ : List SymType) : countF σ + countG σ = σ.length := by
  induction σ with
  | nil => rfl
  | cons t σ ih =>
    cases t <;> simp [countF, countG] at ih ⊢ <;> omega

lemma countF_take_add_drop (σ : List SymType) (r : ℕ) :
    countF (σ.take r) + countF (σ.drop r) = countF σ := by
  rw [← countF_append, List.take_append_drop]

lemma countG_take_add_drop (σ : List SymType) (r : ℕ) :
    countG (σ.take r) + countG (σ.drop r) = countG σ := by
  rw [← countG_append, List.take_append_drop]

def fVal (σ : List SymType) (r : ℕ) : ℕ :=
  4 * r + 8 * countF (σ.drop r) + countG (σ.drop r)

def ePeak (σ : List SymType) : ℕ :=
  (Finset.range (σ.length + 1)).inf' ⟨0, by simp⟩ (fVal σ)

lemma ePeak_nil : ePeak [] = 0 := by
  simp [ePeak, fVal, countF, countG]

lemma ePeak_le_fVal {σ : List SymType} {r : ℕ} (hr : r ≤ σ.length) :
    ePeak σ ≤ fVal σ r :=
  Finset.inf'_le (fVal σ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

lemma exists_ePeak_attained (σ : List SymType) :
    ∃ r ≤ σ.length, fVal σ r = ePeak σ := by
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    Finset.exists_mem_eq_inf' (s := Finset.range (σ.length + 1)) ⟨0, by simp⟩ (fVal σ)
  exact ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem), hr_eq.symm⟩

lemma fVal_self (σ : List SymType) : fVal σ σ.length = 4 * σ.length := by
  simp [fVal, countF, countG]

lemma fVal_zero (σ : List SymType) : fVal σ 0 = 8 * countF σ + countG σ := by
  simp only [fVal, mul_zero, zero_add, List.drop_zero]

lemma fVal_append_G (σ : List SymType) {r : ℕ} (hr : r ≤ σ.length) :
    fVal (σ ++ [SymType.G]) r = fVal σ r + 1 := by
  simp only [fVal, List.drop_append_of_le_length hr, countF_append, countG_append]
  simp [countF, countG]
  omega

lemma fVal_append_F (σ : List SymType) {r : ℕ} (hr : r ≤ σ.length) :
    fVal (σ ++ [SymType.F]) r = fVal σ r + 8 := by
  simp only [fVal, List.drop_append_of_le_length hr, countF_append, countG_append]
  simp [countF, countG]
  omega

lemma ePeak_append_G (σ : List SymType) :
    ePeak (σ ++ [SymType.G]) = ePeak σ + 1 := by
  apply le_antisymm
  · obtain ⟨r, hr_le, hr_eq⟩ := exists_ePeak_attained σ
    have h1 : ePeak (σ ++ [SymType.G]) ≤ fVal (σ ++ [SymType.G]) r :=
      ePeak_le_fVal (by simp; omega)
    rw [fVal_append_G σ hr_le, hr_eq] at h1
    exact h1
  · refine Finset.le_inf' _ _ fun r hr => ?_
    have hr_le : r ≤ σ.length + 1 := by simpa using Finset.mem_range.mp hr
    by_cases hlast : r = σ.length + 1
    · subst hlast
      have hlen : (σ ++ [SymType.G]).length = σ.length + 1 := by simp
      rw [← hlen, fVal_self, hlen]
      have hself := ePeak_le_fVal (σ := σ) (r := σ.length) le_rfl
      rw [fVal_self] at hself
      omega
    · have hle : r ≤ σ.length := by omega
      rw [fVal_append_G σ hle]
      have := ePeak_le_fVal hle
      omega

lemma ePeak_append_F_bounds (σ : List SymType) :
    ePeak σ + 4 ≤ ePeak (σ ++ [SymType.F]) ∧ ePeak (σ ++ [SymType.F]) ≤ ePeak σ + 8 := by
  constructor
  · refine Finset.le_inf' _ _ fun r hr => ?_
    have hr_le : r ≤ σ.length + 1 := by simpa using Finset.mem_range.mp hr
    by_cases hlast : r = σ.length + 1
    · subst hlast
      have hlen : (σ ++ [SymType.F]).length = σ.length + 1 := by simp
      rw [← hlen, fVal_self, hlen]
      have hself := ePeak_le_fVal (σ := σ) (r := σ.length) le_rfl
      rw [fVal_self] at hself
      omega
    · have hle : r ≤ σ.length := by omega
      rw [fVal_append_F σ hle]
      have := ePeak_le_fVal hle
      omega
  · obtain ⟨r, hr_le, hr_eq⟩ := exists_ePeak_attained σ
    have h1 : ePeak (σ ++ [SymType.F]) ≤ fVal (σ ++ [SymType.F]) r :=
      ePeak_le_fVal (by simp; omega)
    rw [fVal_append_F σ hr_le, hr_eq] at h1
    exact h1

lemma ePeak_step_bounds (σ : List SymType) (t : SymType) :
    ePeak σ + 1 ≤ ePeak (σ ++ [t]) ∧ ePeak (σ ++ [t]) ≤ ePeak σ + 8 := by
  cases t
  · have ⟨h1, h2⟩ := ePeak_append_F_bounds σ; omega
  · have h := ePeak_append_G σ; omega

lemma ePeak_mono_prefix {σ₁ σ₂ : List SymType} (h : σ₁ <+: σ₂) :
    ePeak σ₁ ≤ ePeak σ₂ := by
  rcases h with ⟨τ, rfl⟩
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ t ih =>
    rw [← List.append_assoc]
    have ⟨h1, _⟩ := ePeak_step_bounds (σ₁ ++ τ) t
    omega

lemma length_le_ePeak (σ : List SymType) : σ.length ≤ ePeak σ := by
  induction σ using List.reverseRecOn with
  | nil => simp [ePeak_nil]
  | append_singleton σ t ih =>
    have ⟨h1, _⟩ := ePeak_step_bounds σ t
    simp only [List.length_append, List.length_singleton]
    omega

/-! ### Lemma 3(1): Upper-Triangular Matrix Entries and Norm Bound -/

lemma aWord_upper_triangular (σ : List SymType) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ (σ.length : ℝ) * ((64 : ℝ) ^ ePeak σ)⁻¹ ∧
      ∀ v : R2, aWord σ v =
        mkR2 (((64 : ℝ) ^ (4 * σ.length))⁻¹ * v 0 + c * v 1)
             (((64 : ℝ) ^ (8 * countF σ + countG σ))⁻¹ * v 1) := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine ⟨0, le_rfl, by simp, fun v => ?_⟩
    apply r2_ext <;> simp [aWord, countF, countG]
  | append_singleton σ t ih =>
    rcases ih with ⟨c, hc0, hc_le, hform⟩
    have ha_word : ∀ v : R2, aWord (σ ++ [t]) v = aWord σ (aTypeCLM t v) := by
      intro v
      rw [aWord_append, ContinuousLinearMap.comp_apply]
      simp [aWord]
    cases t with
    | F =>
      let c' : ℝ := c * ((64 : ℝ) ^ (8 : ℕ))⁻¹
      refine ⟨c', by positivity, ?_, ?_⟩
      · have ⟨_, hstep_hi⟩ := ePeak_append_F_bounds σ
        have hpow_le : (64 : ℝ) ^ ePeak (σ ++ [SymType.F]) ≤ (64 : ℝ) ^ (ePeak σ + 8) :=
          pow_le_pow_right₀ (by norm_num) hstep_hi
        have hinv_le : ((64 : ℝ) ^ (ePeak σ + 8))⁻¹ ≤ ((64 : ℝ) ^ ePeak (σ ++ [SymType.F]))⁻¹ :=
          inv_anti₀ (by positivity) hpow_le
        calc c' = c * ((64 : ℝ) ^ (8 : ℕ))⁻¹ := rfl
          _ ≤ ((σ.length : ℝ) * ((64 : ℝ) ^ ePeak σ)⁻¹) * ((64 : ℝ) ^ (8 : ℕ))⁻¹ := by
              gcongr
          _ = (σ.length : ℝ) * ((64 : ℝ) ^ (ePeak σ + 8))⁻¹ := by
              rw [pow_add, mul_inv]; ring
          _ ≤ (σ.length : ℝ) * ((64 : ℝ) ^ ePeak (σ ++ [SymType.F]))⁻¹ := by gcongr
          _ ≤ (((σ ++ [SymType.F]).length : ℝ)) * ((64 : ℝ) ^ ePeak (σ ++ [SymType.F]))⁻¹ := by
              have hlen : (σ.length : ℝ) ≤ ((σ ++ [SymType.F]).length : ℝ) := by simp
              gcongr
      · intro v
        rw [ha_word, hform]
        apply r2_ext
        · simp only [aTypeCLM_apply, aTypeEquiv, aF_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, mkR2_apply_zero, mkR2_apply_one, List.length_append, List.length_singleton]
          have h4 : (64 : ℝ) ^ (4 * (σ.length + 1)) = (64 : ℝ) ^ (4 * σ.length) * (64 : ℝ) ^ (4 : ℕ) := by
            rw [show 4 * (σ.length + 1) = 4 * σ.length + 4 by omega, pow_add]
          have hz4 : (64 : ℝ) ^ (-(4 : ℤ)) = ((64 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
          have hz8 : (64 : ℝ) ^ (-(8 : ℤ)) = ((64 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
          rw [h4, mul_inv, hz4, hz8]
          simp only [c']; ring
        · simp only [aTypeCLM_apply, aTypeEquiv, aF_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, mkR2_apply_one, countF_append, countG_append]
          have hcf : countF [SymType.F] = 1 := rfl
          have hcg : countG [SymType.F] = 0 := rfl
          rw [hcf, hcg]
          have h8 : (64 : ℝ) ^ (8 * (countF σ + 1) + (countG σ + 0)) =
              (64 : ℝ) ^ (8 * countF σ + countG σ) * (64 : ℝ) ^ (8 : ℕ) := by
            rw [show 8 * (countF σ + 1) + (countG σ + 0) = (8 * countF σ + countG σ) + 8 by omega, pow_add]
          have hz8 : (64 : ℝ) ^ (-(8 : ℤ)) = ((64 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
          rw [h8, mul_inv, hz8]
          ring
    | G =>
      let c' : ℝ := ((64 : ℝ) ^ (4 * σ.length))⁻¹ * ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) +
          c * (64 : ℝ)⁻¹
      have hdiff_nonneg : (0 : ℝ) ≤ (64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ)) := by norm_num
      have hdiff_le : (64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ)) ≤ (64 : ℝ)⁻¹ := by norm_num
      refine ⟨c', by positivity, ?_, ?_⟩
      · have hpeakG : ePeak (σ ++ [SymType.G]) = ePeak σ + 1 := ePeak_append_G σ
        have hpeak_le_fL : ePeak (σ ++ [SymType.G]) ≤ 4 * σ.length + 1 := by
          have h1 := ePeak_le_fVal (σ := σ ++ [SymType.G]) (r := σ.length) (by simp)
          rw [fVal_append_G σ le_rfl, fVal_self] at h1
          exact h1
        have hterm1 : ((64 : ℝ) ^ (4 * σ.length))⁻¹ * ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) ≤
            ((64 : ℝ) ^ ePeak (σ ++ [SymType.G]))⁻¹ := by
          calc ((64 : ℝ) ^ (4 * σ.length))⁻¹ * ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ)))
              ≤ ((64 : ℝ) ^ (4 * σ.length))⁻¹ * (64 : ℝ)⁻¹ := by gcongr
            _ = ((64 : ℝ) ^ (4 * σ.length + 1))⁻¹ := by rw [pow_succ, mul_inv]
            _ ≤ ((64 : ℝ) ^ ePeak (σ ++ [SymType.G]))⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hpeak_le_fL)
        have hterm2 : c * (64 : ℝ)⁻¹ ≤ (σ.length : ℝ) * ((64 : ℝ) ^ ePeak (σ ++ [SymType.G]))⁻¹ := by
          calc c * (64 : ℝ)⁻¹
              ≤ ((σ.length : ℝ) * ((64 : ℝ) ^ ePeak σ)⁻¹) * (64 : ℝ)⁻¹ := by gcongr
            _ = (σ.length : ℝ) * ((64 : ℝ) ^ (ePeak σ + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
            _ = (σ.length : ℝ) * ((64 : ℝ) ^ ePeak (σ ++ [SymType.G]))⁻¹ := by rw [hpeakG]
        have hlen : ((σ ++ [SymType.G]).length : ℝ) = (σ.length : ℝ) + 1 := by simp
        rw [hlen]
        simp only [c']
        linarith
      · intro v
        rw [ha_word, hform]
        apply r2_ext
        · simp only [aTypeCLM_apply, aTypeEquiv, aG_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, mkR2_apply_zero, mkR2_apply_one, List.length_append, List.length_singleton]
          have h4 : (64 : ℝ) ^ (4 * (σ.length + 1)) = (64 : ℝ) ^ (4 * σ.length) * (64 : ℝ) ^ (4 : ℕ) := by
            rw [show 4 * (σ.length + 1) = 4 * σ.length + 4 by omega, pow_add]
          have hz4 : (64 : ℝ) ^ (-(4 : ℤ)) = ((64 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
          rw [h4, mul_inv, hz4]
          simp only [c', hz4]
          ring
        · simp only [aTypeCLM_apply, aTypeEquiv, aG_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, mkR2_apply_one, countF_append, countG_append]
          have hcf : countF [SymType.G] = 0 := rfl
          have hcg : countG [SymType.G] = 1 := rfl
          rw [hcf, hcg]
          have h1 : (64 : ℝ) ^ (8 * (countF σ + 0) + (countG σ + 1)) =
              (64 : ℝ) ^ (8 * countF σ + countG σ) * (64 : ℝ) := by
            rw [show 8 * (countF σ + 0) + (countG σ + 1) = (8 * countF σ + countG σ) + 1 by omega, pow_succ]
          rw [h1, mul_inv]
          ring

lemma norm_aWord_le_ePeak (σ : List SymType) (v : R2) :
    ‖aWord σ v‖ ≤ ((σ.length : ℝ) + 2) * ((64 : ℝ) ^ ePeak σ)⁻¹ * ‖v‖ := by
  obtain ⟨c, hc0, hc_le, hform⟩ := aWord_upper_triangular σ
  set a : ℝ := ((64 : ℝ) ^ (4 * σ.length))⁻¹
  set b : ℝ := ((64 : ℝ) ^ (8 * countF σ + countG σ))⁻¹
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha_le : a ≤ ((64 : ℝ) ^ ePeak σ)⁻¹ := by
    have h1 := ePeak_le_fVal (σ := σ) (r := σ.length) le_rfl
    rw [fVal_self] at h1
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h1)
  have hb_le : b ≤ ((64 : ℝ) ^ ePeak σ)⁻¹ := by
    have h1 := ePeak_le_fVal (σ := σ) (r := 0) (Nat.zero_le _)
    rw [fVal_zero] at h1
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h1)
  have hv0 : |v 0| ≤ ‖v‖ := by
    have hsq : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [sq_abs, norm_sq_r2]; nlinarith [sq_nonneg (v 1)]
    nlinarith [abs_nonneg (v 0), norm_nonneg v]
  have hv1 : |v 1| ≤ ‖v‖ := by
    have hsq : |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [sq_abs, norm_sq_r2]; nlinarith [sq_nonneg (v 0)]
    nlinarith [abs_nonneg (v 1), norm_nonneg v]
  have hcoord0 : |a * v 0 + c * v 1| ≤ (a + c) * ‖v‖ := by
    calc |a * v 0 + c * v 1|
        ≤ |a * v 0| + |c * v 1| := abs_add_le _ _
      _ = a * |v 0| + c * |v 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hc0]
      _ ≤ a * ‖v‖ + c * ‖v‖ := by gcongr
      _ = (a + c) * ‖v‖ := by ring
  have hcoord1 : |b * v 1| ≤ b * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg hb0]; gcongr
  have hsq_le : ‖aWord σ v‖ ^ 2 ≤ ((a + b + c) * ‖v‖) ^ 2 := by
    rw [hform, norm_sq_r2, mkR2_apply_zero, mkR2_apply_one]
    have h0sq : (a * v 0 + c * v 1) ^ 2 ≤ ((a + c) * ‖v‖) ^ 2 := by
      rw [← sq_abs (a * v 0 + c * v 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcoord0 2
    have h1sq : (b * v 1) ^ 2 ≤ (b * ‖v‖) ^ 2 := by
      rw [← sq_abs (b * v 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcoord1 2
    have hcross : 0 ≤ 2 * (a + c) * b * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hnorm_le : ‖aWord σ v‖ ≤ (a + b + c) * ‖v‖ := by
    have hnonneg : 0 ≤ (a + b + c) * ‖v‖ := by positivity
    nlinarith [norm_nonneg (aWord σ v)]
  have hsum_le : a + b + c ≤ ((σ.length : ℝ) + 2) * ((64 : ℝ) ^ ePeak σ)⁻¹ := by linarith
  calc ‖aWord σ v‖ ≤ (a + b + c) * ‖v‖ := hnorm_le
    _ ≤ (((σ.length : ℝ) + 2) * ((64 : ℝ) ^ ePeak σ)⁻¹) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hsum_le (norm_nonneg v)

/-! ### Lemma 3(3): Cutset `T_N` and Kraft Bound `|T_N| ≤ 2^N` -/

def allTypeWords : ℕ → Finset (List SymType)
  | 0 => {[]}
  | L + 1 =>
    (allTypeWords L).image (fun σ => SymType.F :: σ) ∪
    (allTypeWords L).image (fun σ => SymType.G :: σ)

lemma mem_allTypeWords {L : ℕ} {σ : List SymType} :
    σ ∈ allTypeWords L ↔ σ.length = L := by
  induction L generalizing σ with
  | zero =>
    simp [allTypeWords]
  | succ L ih =>
    simp only [allTypeWords, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) <;> simp [ih.mp hτ]
    · intro hlen
      cases σ with
      | nil => simp at hlen
      | cons t τ =>
        have hτ : τ ∈ allTypeWords L := ih.mpr (by simpa using hlen)
        cases t
        · exact Or.inl ⟨τ, hτ, rfl⟩
        · exact Or.inr ⟨τ, hτ, rfl⟩

def wordsUpTo (N : ℕ) : Finset (List SymType) :=
  (Finset.range (N + 1)).biUnion allTypeWords

lemma mem_wordsUpTo {N : ℕ} {σ : List SymType} :
    σ ∈ wordsUpTo N ↔ σ.length ≤ N := by
  simp only [wordsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_allTypeWords]
  constructor
  · rintro ⟨L, hL, rfl⟩; omega
  · intro h; exact ⟨σ.length, by omega, rfl⟩

def cutset (N : ℕ) : Finset (List SymType) :=
  (wordsUpTo N).filter (fun σ => σ ≠ [] ∧ N ≤ ePeak σ ∧ ePeak σ.dropLast < N)

lemma mem_cutset_iff {N : ℕ} {σ : List SymType} :
    σ ∈ cutset N ↔ σ ≠ [] ∧ N ≤ ePeak σ ∧ ePeak σ.dropLast < N := by
  simp only [cutset, Finset.mem_filter, mem_wordsUpTo]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hne, hge, hlt⟩
    refine ⟨?_, hne, hge, hlt⟩
    have hdrop_len : σ.dropLast.length = σ.length - 1 := List.length_dropLast
    have h1 : σ.dropLast.length ≤ ePeak σ.dropLast := length_le_ePeak _
    have hpos : 1 ≤ σ.length := List.length_pos_iff_ne_nil.mpr hne
    omega

lemma cutset_length_le {N : ℕ} {σ : List SymType} (hσ : σ ∈ cutset N) :
    σ.length ≤ N :=
  mem_wordsUpTo.mp (Finset.mem_filter.mp hσ).1

lemma cutset_ePeak_bounds {N : ℕ} {σ : List SymType} (hσ : σ ∈ cutset N) :
    N ≤ ePeak σ ∧ ePeak σ ≤ N + 7 := by
  obtain ⟨hne, hge, hlt⟩ := mem_cutset_iff.mp hσ
  refine ⟨hge, ?_⟩
  have hlast : σ.dropLast ++ [σ.getLast hne] = σ := List.dropLast_append_getLast hne
  have ⟨_, hstep⟩ := ePeak_step_bounds σ.dropLast (σ.getLast hne)
  rw [hlast] at hstep
  omega

lemma cutset_prefix_free {N : ℕ} {σ₁ σ₂ : List SymType}
    (h₁ : σ₁ ∈ cutset N) (h₂ : σ₂ ∈ cutset N) (hpref : σ₁ <+: σ₂) :
    σ₁ = σ₂ := by
  obtain ⟨_, hge1, _⟩ := mem_cutset_iff.mp h₁
  obtain ⟨hne2, _, hlt2⟩ := mem_cutset_iff.mp h₂
  rcases hpref with ⟨τ, rfl⟩
  cases τ with
  | nil => simp
  | cons t τ' =>
    have hsub : σ₁ <+: (σ₁ ++ t :: τ').dropLast := by
      have hne_t : t :: τ' ≠ [] := List.cons_ne_nil t τ'
      rw [List.dropLast_append_of_ne_nil hne_t]
      exact List.prefix_append _ _
    have hmono := ePeak_mono_prefix hsub
    omega

def padToFin (N : ℕ) (σ : List SymType) : Fin N → SymType :=
  fun i => if h : i.val < σ.length then σ[i.val] else SymType.F

lemma card_cutset_le (N : ℕ) : (cutset N).card ≤ 2 ^ N := by
  have hinj : Set.InjOn (padToFin N) (cutset N : Set (List SymType)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    have h₁' : σ₁ ∈ cutset N := Finset.mem_coe.mp h₁
    have h₂' : σ₂ ∈ cutset N := Finset.mem_coe.mp h₂
    have hlen1 : σ₁.length ≤ N := cutset_length_le h₁'
    have hlen2 : σ₂.length ≤ N := cutset_length_le h₂'
    have hprefix_of_le : ∀ {a b : List SymType}, a.length ≤ N → b.length ≤ N →
        a.length ≤ b.length → padToFin N a = padToFin N b → a <+: b := by
      intro a b haN hbN hab hpeq
      refine List.prefix_iff_getElem?.mpr fun i hi => ?_
      have hiN : i < N := lt_of_lt_of_le hi haN
      have hib : i < b.length := lt_of_lt_of_le hi hab
      have hval := congrFun hpeq ⟨i, hiN⟩
      simp only [padToFin, hi, hib, ↓reduceDIte] at hval
      rw [List.getElem?_eq_getElem hib, hval]
    rcases le_total σ₁.length σ₂.length with hle | hle
    · exact cutset_prefix_free h₁' h₂' (hprefix_of_le hlen1 hlen2 hle heq)
    · exact (cutset_prefix_free h₂' h₁' (hprefix_of_le hlen2 hlen1 hle heq.symm)).symm
  have hcard := Finset.card_le_card_of_injOn (padToFin N)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, card_symType] using hcard

lemma exists_cutset_prefix {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Sym) :
    ∃ L : ℕ, typePrefix ω L ∈ cutset N := by
  have hex : ∃ L : ℕ, N ≤ ePeak (typePrefix ω L) := by
    refine ⟨N, ?_⟩
    calc N = (typePrefix ω N).length := (typePrefix_length ω N).symm
      _ ≤ ePeak (typePrefix ω N) := length_le_ePeak _
  classical
  let L : ℕ := Nat.find hex
  have hL_ge : N ≤ ePeak (typePrefix ω L) := Nat.find_spec hex
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0] at hL_ge
    have htp0 : typePrefix ω 0 = [] := rfl
    rw [htp0, ePeak_nil] at hL_ge
    omega
  refine ⟨L, mem_cutset_iff.mpr ⟨?_, hL_ge, ?_⟩⟩
  · intro hnil
    have hlen := typePrefix_length ω L
    rw [hnil] at hlen
    simp at hlen
    omega
  · have hdrop : (typePrefix ω L).dropLast = typePrefix ω (L - 1) := by
      refine List.ext_getElem ?_ ?_
      · simp [typePrefix_length]
      · intro i hi1 hi2
        have hiL : i < L := by
          rw [typePrefix_length] at hi2; omega
        simp only [List.getElem_dropLast, typePrefix, wordPrefix, List.getElem_map,
          List.getElem_ofFn]
    rw [hdrop]
    have hmin := Nat.find_min hex (by omega : L - 1 < L)
    omega

/-! ### Lemma 4: Distinct Affine Translations `C₁`, `C₂` and `m₁`-Cancellation -/

noncomputable def phiFNat (s : ℝ) (a b : ℕ) (p : R2) : R2 :=
  aTypeCLM SymType.F p + mkR2 (((64 : ℝ) ^ (-(4 : ℤ))) * ((a : ℝ) + s * (b : ℝ))) 0

noncomputable def phiGNat (d : ℕ) (p : R2) : R2 :=
  aTypeCLM SymType.G p + mkR2 ((64 : ℝ)⁻¹ * (d : ℝ)) ((64 : ℝ)⁻¹ * (d : ℝ))

noncomputable def stepFSet (B : ℕ) (s : ℝ) (C' : Finset R2) : Finset R2 :=
  open scoped Classical in
  (((Finset.range B) ×ˢ (Finset.range B)) ×ˢ C').image
    (fun x => phiFNat s x.1.1 x.1.2 x.2)

noncomputable def stepGSet (B : ℕ) (C' : Finset R2) : Finset R2 :=
  open scoped Classical in
  ((Finset.range B) ×ˢ C').image (fun x => phiGNat x.1 x.2)

lemma mem_stepFSet {B : ℕ} {s : ℝ} {C' : Finset R2} {a b : ℕ} {p : R2}
    (ha : a < B) (hb : b < B) (hp : p ∈ C') :
    phiFNat s a b p ∈ stepFSet B s C' := by
  open scoped Classical in
  exact Finset.mem_image.mpr ⟨((a, b), p),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, hp⟩, rfl⟩

lemma card_stepFSet_le (B : ℕ) (s : ℝ) (C' : Finset R2) :
    (stepFSet B s C').card ≤ (B * B) * C'.card := by
  open scoped Classical in
  calc (stepFSet B s C').card
      ≤ (((Finset.range B) ×ˢ (Finset.range B)) ×ˢ C').card := Finset.card_image_le
    _ = (B * B) * C'.card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range]

lemma mem_stepGSet {B : ℕ} {C' : Finset R2} {d : ℕ} {p : R2} (hd : d < B) (hp : p ∈ C') :
    phiGNat d p ∈ stepGSet B C' := by
  open scoped Classical in
  exact Finset.mem_image.mpr ⟨(d, p),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, hp⟩, rfl⟩

lemma card_stepGSet_le (B : ℕ) (C' : Finset R2) :
    (stepGSet B C').card ≤ B * C'.card := by
  open scoped Classical in
  calc (stepGSet B C').card
      ≤ ((Finset.range B) ×ˢ C').card := Finset.card_image_le
    _ = B * C'.card := by
        rw [Finset.card_product, Finset.card_range]

lemma exists_stepFSet (B : ℕ) (s : ℝ) (C' : Finset R2) :
    ∃ C : Finset R2,
      (∀ a b : ℕ, a < B → b < B → ∀ p ∈ C', phiFNat s a b p ∈ C) ∧
      C.card ≤ (B * B) * C'.card :=
  ⟨stepFSet B s C', fun _ _ ha hb _ hp => mem_stepFSet ha hb hp, card_stepFSet_le B s C'⟩

lemma exists_stepGSet (B : ℕ) (C' : Finset R2) :
    ∃ C : Finset R2,
      (∀ d : ℕ, d < B → ∀ p ∈ C', phiGNat d p ∈ C) ∧
      C.card ≤ B * C'.card :=
  ⟨stepGSet B C', fun _ hd _ hp => mem_stepGSet hd hp, card_stepGSet_le B C'⟩

lemma exists_allWords_translations (s : ℝ) (σ : List SymType) :
    ∃ C : Finset R2,
      (∀ w : List Sym, w.map symType = σ → applyWord s w 0 ∈ C) ∧
      C.card ≤ 64 ^ (8 * countF σ + countG σ) := by
  induction σ with
  | nil =>
    refine ⟨{0}, ?_, by simp [countF, countG]⟩
    intro w hw
    have hw0 : w = [] := List.map_eq_nil_iff.mp hw
    subst hw0
    simp [applyWord]
  | cons t σ ih =>
    rcases ih with ⟨C', hC'_mem, hC'_card⟩
    cases t with
    | F =>
      obtain ⟨C, hC_mem, hC_card⟩ := exists_stepFSet Ma_val s C'
      refine ⟨C, ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => simp at hw
        | cons i u =>
          have hi : symType i = SymType.F := (List.cons.inj hw).1
          have hu : u.map symType = σ := (List.cons.inj hw).2
          cases i with
          | F a b =>
            have hstep : applyWord s (Sym.F a b :: u) 0 = phiFNat s a.val b.val (applyWord s u 0) := by
              simp only [applyWord, phiSym, symType, tauSym, phiFNat]
            rw [hstep]
            exact hC_mem a.val b.val a.isLt b.isLt (applyWord s u 0) (hC'_mem u hu)
          | G d => simp [symType] at hi
      · calc C.card
            ≤ (Ma_val * Ma_val) * C'.card := hC_card
          _ ≤ (Ma_val * Ma_val) * 64 ^ (8 * countF σ + countG σ) :=
              Nat.mul_le_mul_left _ hC'_card
          _ = 64 ^ (8 * countF (SymType.F :: σ) + countG (SymType.F :: σ)) := by
              rw [countF_cons_F, countG_cons_F]
              have hMa2 : Ma_val * Ma_val = 64 ^ 8 := by unfold Ma_val; ring
              rw [hMa2, ← pow_add]
              congr 1; omega
    | G =>
      obtain ⟨C, hC_mem, hC_card⟩ := exists_stepGSet M_val C'
      refine ⟨C, ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => simp at hw
        | cons i u =>
          have hi : symType i = SymType.G := (List.cons.inj hw).1
          have hu : u.map symType = σ := (List.cons.inj hw).2
          cases i with
          | F a b => simp [symType] at hi
          | G d =>
            have hstep : applyWord s (Sym.G d :: u) 0 = phiGNat d.val (applyWord s u 0) := by
              simp only [applyWord, phiSym, symType, tauSym, phiGNat]
            rw [hstep]
            exact hC_mem d.val d.isLt (applyWord s u 0) (hC'_mem u hu)
      · calc C.card
            ≤ M_val * C'.card := hC_card
          _ ≤ M_val * 64 ^ (8 * countF σ + countG σ) :=
              Nat.mul_le_mul_left _ hC'_card
          _ = 64 ^ (8 * countF (SymType.G :: σ) + countG (SymType.G :: σ)) := by
              rw [countF_cons_G, countG_cons_G]
              unfold M_val
              rw [show 8 * countF σ + (countG σ + 1) = (8 * countF σ + countG σ) + 1 by omega,
                  pow_succ']

/-! Prefix splitting: `applyWord (tTrunc n) w 0 = gPart w + mkR2 (fPart w) 0` -/

noncomputable def gPart (s : ℝ) : List Sym → R2
  | [] => 0
  | Sym.F _ _ :: u => aTypeCLM SymType.F (gPart s u)
  | Sym.G d :: u => phiSym s (Sym.G d) (gPart s u)

noncomputable def fPart (s : ℝ) : List Sym → ℝ
  | [] => 0
  | Sym.F a b :: u =>
    (64 : ℝ) ^ (-(4 : ℤ)) * (fPart s u + (a.val : ℝ) + s * (b.val : ℝ))
  | Sym.G _ :: u =>
    (64 : ℝ) ^ (-(4 : ℤ)) * fPart s u

def fNum (n : ℕ) : List Sym → ℕ
  | [] => 0
  | Sym.F a b :: u => fNum n u + (qNat n * a.val + pNat n * b.val) * Ma_val ^ u.length
  | Sym.G _ :: u => fNum n u

lemma applyWord_zero_eq_gPart_add_fPart (s : ℝ) (w : List Sym) :
    applyWord s w 0 = gPart s w + mkR2 (fPart s w) 0 := by
  induction w with
  | nil =>
    apply r2_ext <;> simp [applyWord, gPart, fPart]
  | cons i u ih =>
    cases i with
    | F a b =>
      simp only [applyWord, gPart, fPart, ih, phiSym, symType, map_add]
      apply r2_ext
      · simp only [PiLp.add_apply, aTypeCLM_apply, aTypeEquiv, aF_equiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_zero]
        ring
      · simp only [PiLp.add_apply, aTypeCLM_apply, aTypeEquiv, aF_equiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_one, mul_zero, add_zero]
    | G d =>
      simp only [applyWord, gPart, fPart, ih, phiSym, symType, map_add]
      apply r2_ext
      · simp only [PiLp.add_apply, aTypeCLM_apply, aTypeEquiv, aG_equiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_zero, mkR2_apply_one, mul_zero, add_zero]
        ring
      · simp only [PiLp.add_apply, aTypeCLM_apply, aTypeEquiv, aG_equiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_one, mul_zero, add_zero]

lemma fPart_eq_fNum_div (n : ℕ) (w : List Sym) :
    fPart (tTrunc n) w =
      (fNum n w : ℝ) / ((qNat n : ℝ) * (64 : ℝ) ^ (4 * w.length)) := by
  induction w with
  | nil => simp [fPart, fNum]
  | cons i u ih =>
    have hQne : (qNat n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qNat_pos n).ne'
    have hpow4 : (64 : ℝ) ^ (4 * (u.length + 1)) = (64 : ℝ) ^ (4 : ℕ) * (64 : ℝ) ^ (4 * u.length) := by
      rw [← pow_add]; congr 1; omega
    have hz4 : (64 : ℝ) ^ (-(4 : ℤ)) = ((64 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
    cases i with
    | F a b =>
      simp only [fPart, fNum, List.length_cons]
      rw [ih, tTrunc_eq_div n, hpow4, hz4]
      push_cast
      rw [← pow_mul (64 : ℝ) 4 u.length]
      have hne1 : (64 : ℝ) ^ (4 : ℕ) ≠ 0 := by positivity
      have hne2 : (64 : ℝ) ^ (4 * u.length) ≠ 0 := by positivity
      field_simp
      ring
    | G d =>
      simp only [fPart, fNum, List.length_cons]
      rw [ih, hpow4, hz4]
      have hne1 : (64 : ℝ) ^ (4 : ℕ) ≠ 0 := by positivity
      have hne2 : (64 : ℝ) ^ (4 * u.length) ≠ 0 := by positivity
      field_simp

lemma pNat_le_qNat (n : ℕ) : pNat n ≤ qNat n := by
  have h1 : tTrunc n < 1 := by linarith [tTrunc_lt_one_seventh n]
  rw [tTrunc_eq_div n, div_lt_one (Nat.cast_pos.mpr (qNat_pos n))] at h1
  exact_mod_cast h1.le

lemma fNum_lt (n : ℕ) (w : List Sym) :
    fNum n w < 2 * qNat n * 64 ^ (4 * w.length) := by
  induction w with
  | nil =>
    simp only [fNum, List.length_nil, mul_zero, pow_zero, mul_one]
    have := qNat_pos n; omega
  | cons i u ih =>
    have hMa_pow : Ma_val ^ u.length = 64 ^ (4 * u.length) := by
      unfold Ma_val; rw [← pow_mul]
    have hpow_step : 64 ^ (4 * (u.length + 1)) = 64 ^ (4 * u.length) * Ma_val := by
      unfold Ma_val
      rw [show 4 * (u.length + 1) = 4 * u.length + 4 by omega, pow_add]
    cases i with
    | G d =>
      simp only [fNum, List.length_cons]
      calc fNum n u < 2 * qNat n * 64 ^ (4 * u.length) := ih
        _ ≤ 2 * qNat n * 64 ^ (4 * (u.length + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 64) (by omega))
    | F a b =>
      simp only [fNum, List.length_cons]
      have ha : a.val ≤ Ma_val - 1 := Nat.le_sub_one_of_lt a.isLt
      have hb : b.val ≤ Ma_val - 1 := Nat.le_sub_one_of_lt b.isLt
      have hp : pNat n ≤ qNat n := pNat_le_qNat n
      have hlin : qNat n * a.val + pNat n * b.val ≤ 2 * qNat n * (Ma_val - 1) := by
        have h1 : qNat n * a.val ≤ qNat n * (Ma_val - 1) := Nat.mul_le_mul_left _ ha
        have h2 : pNat n * b.val ≤ qNat n * (Ma_val - 1) := Nat.mul_le_mul hp hb
        have h3 : 2 * qNat n * (Ma_val - 1) = qNat n * (Ma_val - 1) + qNat n * (Ma_val - 1) := by ring
        omega
      rw [hMa_pow, hpow_step]
      have h1 : (qNat n * a.val + pNat n * b.val) * 64 ^ (4 * u.length) ≤
          2 * qNat n * (Ma_val - 1) * 64 ^ (4 * u.length) :=
        Nat.mul_le_mul_right _ hlin
      have hMa_pos : 1 ≤ Ma_val := by unfold Ma_val; norm_num
      have hsum_eq : 2 * qNat n * 64 ^ (4 * u.length) +
          2 * qNat n * (Ma_val - 1) * 64 ^ (4 * u.length) =
          2 * qNat n * (64 ^ (4 * u.length) * Ma_val) := by
        calc 2 * qNat n * 64 ^ (4 * u.length) + 2 * qNat n * (Ma_val - 1) * 64 ^ (4 * u.length)
            = 2 * qNat n * 64 ^ (4 * u.length) * (1 + (Ma_val - 1)) := by ring
          _ = 2 * qNat n * 64 ^ (4 * u.length) * Ma_val := by rw [Nat.add_sub_of_le hMa_pos]
          _ = 2 * qNat n * (64 ^ (4 * u.length) * Ma_val) := by ring
      omega

lemma exists_gPart_finset (s : ℝ) (σ : List SymType) :
    ∃ G : Finset R2,
      (∀ w : List Sym, w.map symType = σ → gPart s w ∈ G) ∧
      G.card ≤ 64 ^ countG σ := by
  classical
  induction σ with
  | nil =>
    refine ⟨{0}, ?_, by simp [countG]⟩
    intro w hw
    have hw0 : w = [] := List.map_eq_nil_iff.mp hw
    subst hw0
    simp [gPart]
  | cons t σ ih =>
    rcases ih with ⟨G', hG'_mem, hG'_card⟩
    cases t with
    | F =>
      refine ⟨G'.image (aTypeCLM SymType.F), ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => simp at hw
        | cons i u =>
          simp only [List.map_cons, List.cons.injEq] at hw
          rcases hw with ⟨hi, hu⟩
          cases i with
          | F a b => exact Finset.mem_image.mpr ⟨gPart s u, hG'_mem u hu, rfl⟩
          | G d => simp [symType] at hi
      · rw [countG_cons_F]
        exact Finset.card_image_le.trans hG'_card
    | G =>
      let G : Finset R2 :=
        ((Finset.univ : Finset (Fin M_val)) ×ˢ G').image (fun x => phiSym s (Sym.G x.1) x.2)
      refine ⟨G, ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => simp at hw
        | cons i u =>
          simp only [List.map_cons, List.cons.injEq] at hw
          rcases hw with ⟨hi, hu⟩
          cases i with
          | F a b => simp [symType] at hi
          | G d =>
            exact Finset.mem_image.mpr ⟨(d, gPart s u),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, hG'_mem u hu⟩, rfl⟩
      · rw [countG_cons_G]
        calc G.card
            ≤ ((Finset.univ : Finset (Fin M_val)) ×ˢ G').card := Finset.card_image_le
          _ = 64 * G'.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ 64 * 64 ^ countG σ := Nat.mul_le_mul_left _ hG'_card
          _ = 64 ^ (countG σ + 1) := (pow_succ' 64 _).symm

lemma exists_transFinset (n : ℕ) (σ : List SymType) :
    ∃ C : Finset R2,
      (∀ w : List Sym, w.map symType = σ → applyWord (tTrunc n) w 0 ∈ C) ∧
      C.card ^ 8 ≤ (2 * qNat n) ^ 8 * 64 ^ (9 * ePeak σ) := by
  classical
  -- Choose `r* ≤ σ.length` attaining `fVal σ r* = ePeak σ`
  obtain ⟨r, hr_le, hr_eq⟩ := exists_ePeak_attained σ
  let σ₁ := σ.take r
  let σ₂ := σ.drop r
  have hσ₁_len : σ₁.length = r := List.length_take_of_le hr_le
  have hE_eq : ePeak σ = 4 * r + 8 * countF σ₂ + countG σ₂ := hr_eq.symm
  let m₁ := countG σ₁
  -- Bound 1 finset `C₁` with `C₁.card ≤ 2 * qNat n * 64 ^ (ePeak σ + m₁)`
  obtain ⟨G₁, hG₁_mem, hG₁_card⟩ := exists_gPart_finset (tTrunc n) σ₁
  obtain ⟨S₂, hS₂_mem, hS₂_card⟩ := exists_allWords_translations (tTrunc n) σ₂
  let F₁ : Finset ℝ :=
    (Finset.range (2 * qNat n * 64 ^ (4 * r))).image
      (fun K : ℕ => (K : ℝ) / ((qNat n : ℝ) * (64 : ℝ) ^ (4 * r)))
  let C₁ : Finset R2 :=
    ((G₁ ×ˢ F₁) ×ˢ S₂).image (fun x => aWord σ₁ x.2 + x.1.1 + mkR2 x.1.2 0)
  have hC₁_mem : ∀ w : List Sym, w.map symType = σ → applyWord (tTrunc n) w 0 ∈ C₁ := by
    intro w hw
    have hw_len : w.length = σ.length := by rw [← hw, List.length_map]
    let w₁ := w.take r
    let w₂ := w.drop r
    have hw₁_type : w₁.map symType = σ₁ := by
      simp [w₁, σ₁, ← hw, List.map_take]
    have hw₂_type : w₂.map symType = σ₂ := by
      simp [w₂, σ₂, ← hw, List.map_drop]
    have hw₁_len : w₁.length = r := List.length_take_of_le (by omega)
    have hsplit : applyWord (tTrunc n) w 0 =
        aWord σ₁ (applyWord (tTrunc n) w₂ 0) + gPart (tTrunc n) w₁ + mkR2 (fPart (tTrunc n) w₁) 0 := by
      have happ : w = w₁ ++ w₂ := (List.take_append_drop r w).symm
      conv_lhs => rw [happ]
      rw [applyWord_append, applyWord_eq_add, hw₁_type,
          applyWord_zero_eq_gPart_add_fPart (tTrunc n) w₁, add_assoc]
    rw [hsplit]
    refine Finset.mem_image.mpr ⟨((gPart (tTrunc n) w₁, fPart (tTrunc n) w₁), applyWord (tTrunc n) w₂ 0),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hG₁_mem w₁ hw₁_type, ?_⟩, hS₂_mem w₂ hw₂_type⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨fNum n w₁, Finset.mem_range.mpr ?_, ?_⟩
    · have hlt := fNum_lt n w₁
      rwa [hw₁_len] at hlt
    · rw [fPart_eq_fNum_div n w₁, hw₁_len]
  have hC₁_card : C₁.card ≤ 2 * qNat n * 64 ^ (ePeak σ + m₁) := by
    have hF₁_card : F₁.card ≤ 2 * qNat n * 64 ^ (4 * r) :=
      Finset.card_image_le.trans (by simp)
    calc C₁.card
        ≤ ((G₁ ×ˢ F₁) ×ˢ S₂).card := Finset.card_image_le
      _ = G₁.card * F₁.card * S₂.card := by simp [Finset.card_product]
      _ ≤ 64 ^ m₁ * (2 * qNat n * 64 ^ (4 * r)) * 64 ^ (8 * countF σ₂ + countG σ₂) := by
          gcongr
      _ = 2 * qNat n * (64 ^ (4 * r) * 64 ^ (8 * countF σ₂ + countG σ₂) * 64 ^ m₁) := by ring
      _ = 2 * qNat n * 64 ^ (ePeak σ + m₁) := by
          rw [← pow_add, ← pow_add, hE_eq]
          congr 2; omega
  -- Bound 2 finset `C₂` with `C₂.card ≤ 64 ^ (8 * countF σ + countG σ)`
  obtain ⟨C₂, hC₂_mem, hC₂_card⟩ := exists_allWords_translations (tTrunc n) σ
  -- Combine `C₁` and `C₂` by picking the smaller one
  let C : Finset R2 := if C₁.card ≤ C₂.card then C₁ else C₂
  have hC_mem : ∀ w : List Sym, w.map symType = σ → applyWord (tTrunc n) w 0 ∈ C := by
    intro w hw
    by_cases hle : C₁.card ≤ C₂.card
    · simpa [C, hle] using hC₁_mem w hw
    · simpa [C, hle] using hC₂_mem w hw
  have hC_le1 : C.card ≤ 2 * qNat n * 64 ^ (ePeak σ + m₁) := by
    by_cases hle : C₁.card ≤ C₂.card
    · simpa [C, hle] using hC₁_card
    · have : C.card = C₂.card := by simp [C, hle]
      omega
  have hC_le2 : C.card ≤ 64 ^ (8 * countF σ + countG σ) := by
    by_cases hle : C₁.card ≤ C₂.card
    · have : C.card = C₁.card := by simp [C, hle]
      omega
    · simpa [C, hle] using hC₂_card
  have hexp_cancel : 7 * (ePeak σ + m₁) + (8 * countF σ + countG σ) ≤ 9 * ePeak σ := by
    have hk_sum : countF σ₁ + countF σ₂ = countF σ := countF_take_add_drop σ r
    have hm_sum : countG σ₁ + countG σ₂ = countG σ := countG_take_add_drop σ r
    have hlen1 : countF σ₁ + countG σ₁ = r := by rw [countF_add_countG, hσ₁_len]
    omega
  refine ⟨C, hC_mem, ?_⟩
  have h1 : C.card ^ 7 ≤ (2 * qNat n * 64 ^ (ePeak σ + m₁)) ^ 7 := Nat.pow_le_pow_left hC_le1 7
  have hq_ge : 1 ≤ 2 * qNat n := by have := qNat_pos n; omega
  calc C.card ^ 8 = C.card ^ 7 * C.card := by ring
    _ ≤ (2 * qNat n * 64 ^ (ePeak σ + m₁)) ^ 7 * 64 ^ (8 * countF σ + countG σ) :=
        Nat.mul_le_mul h1 hC_le2
    _ = (2 * qNat n) ^ 7 * (64 ^ (7 * (ePeak σ + m₁)) * 64 ^ (8 * countF σ + countG σ)) := by
        rw [mul_pow, ← pow_mul]; ring
    _ = (2 * qNat n) ^ 7 * 64 ^ (7 * (ePeak σ + m₁) + (8 * countF σ + countG σ)) := by
        rw [← pow_add]
    _ ≤ (2 * qNat n) ^ 8 * 64 ^ (9 * ePeak σ) := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by norm_num) hexp_cancel)
        calc (2 * qNat n) ^ 7 = (2 * qNat n) ^ 7 * 1 := (mul_one _).symm
          _ ≤ (2 * qNat n) ^ 7 * (2 * qNat n) := Nat.mul_le_mul_left _ hq_ge
          _ = (2 * qNat n) ^ 8 := by ring

/-! ### Covering a Closed Box Around `c` by `(2B + 1)²` Open Balls of Radius `ρ` -/

noncomputable def gridCoverAround (c : R2) (B : ℕ) (ρ : ℝ) : Finset R2 :=
  ((Finset.range (2 * B + 1)) ×ˢ (Finset.range (2 * B + 1))).image
    (fun ij : ℕ × ℕ =>
      mkR2 (c 0 + ((ij.1 : ℝ) - (B : ℝ)) * ρ) (c 1 + ((ij.2 : ℝ) - (B : ℝ)) * ρ))

lemma card_gridCoverAround_le (c : R2) (B : ℕ) (ρ : ℝ) :
    (gridCoverAround c B ρ).card ≤ (2 * B + 1) ^ 2 := by
  calc (gridCoverAround c B ρ).card
      ≤ ((Finset.range (2 * B + 1)) ×ˢ (Finset.range (2 * B + 1))).card := Finset.card_image_le
    _ = (2 * B + 1) ^ 2 := by simp [Finset.card_product, sq]

lemma mem_gridCoverAround_ball {c p : R2} {B : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdist : dist p c ≤ (B : ℝ) * ρ) :
    ∃ z ∈ gridCoverAround c B ρ, p ∈ Metric.ball z ρ := by
  have hx_abs : |p 0 - c 0| ≤ (B : ℝ) * ρ := by
    have h1 : |p 0 - c 0| ≤ dist p c := by
      have hsq : |p 0 - c 0| ^ 2 ≤ dist p c ^ 2 := by
        rw [sq_abs, dist_sq_r2]; nlinarith [sq_nonneg (p 1 - c 1)]
      nlinarith [abs_nonneg (p 0 - c 0), dist_nonneg (x := p) (y := c)]
    linarith
  have hy_abs : |p 1 - c 1| ≤ (B : ℝ) * ρ := by
    have h1 : |p 1 - c 1| ≤ dist p c := by
      have hsq : |p 1 - c 1| ^ 2 ≤ dist p c ^ 2 := by
        rw [sq_abs, dist_sq_r2]; nlinarith [sq_nonneg (p 0 - c 0)]
      nlinarith [abs_nonneg (p 1 - c 1), dist_nonneg (x := p) (y := c)]
    linarith
  let ux : ℝ := (p 0 - c 0) / ρ + (B : ℝ)
  let uy : ℝ := (p 1 - c 1) / ρ + (B : ℝ)
  have hux_lo : 0 ≤ ux := by
    have h := (abs_le.mp hx_abs).1
    have hdiv : -(B : ℝ) ≤ (p 0 - c 0) / ρ := (le_div_iff₀ hρ).mpr (by linarith)
    linarith
  have hux_hi : ux ≤ 2 * (B : ℝ) := by
    have h := (abs_le.mp hx_abs).2
    have hdiv : (p 0 - c 0) / ρ ≤ (B : ℝ) := (div_le_iff₀ hρ).mpr (by linarith)
    linarith
  have huy_lo : 0 ≤ uy := by
    have h := (abs_le.mp hy_abs).1
    have hdiv : -(B : ℝ) ≤ (p 1 - c 1) / ρ := (le_div_iff₀ hρ).mpr (by linarith)
    linarith
  have huy_hi : uy ≤ 2 * (B : ℝ) := by
    have h := (abs_le.mp hy_abs).2
    have hdiv : (p 1 - c 1) / ρ ≤ (B : ℝ) := (div_le_iff₀ hρ).mpr (by linarith)
    linarith
  let i : ℕ := Nat.floor (ux + 1 / 2)
  let j : ℕ := Nat.floor (uy + 1 / 2)
  have hi_lt : i < 2 * B + 1 := by
    have h1 : (i : ℝ) ≤ ux + 1 / 2 := Nat.floor_le (by linarith)
    have h2 : (i : ℝ) < (2 * B + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast h2
  have hj_lt : j < 2 * B + 1 := by
    have h1 : (j : ℝ) ≤ uy + 1 / 2 := Nat.floor_le (by linarith)
    have h2 : (j : ℝ) < (2 * B + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast h2
  let z : R2 := mkR2 (c 0 + ((i : ℝ) - (B : ℝ)) * ρ) (c 1 + ((j : ℝ) - (B : ℝ)) * ρ)
  refine ⟨z, Finset.mem_image.mpr ⟨(i, j),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  have hi1 : (i : ℝ) ≤ ux + 1 / 2 := Nat.floor_le (by linarith)
  have hi2 : ux + 1 / 2 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj1 : (j : ℝ) ≤ uy + 1 / 2 := Nat.floor_le (by linarith)
  have hj2 : uy + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdx : p 0 - z 0 = (ux - (i : ℝ)) * ρ := by
    simp only [z, ux, mkR2_apply_zero]
    field_simp
    ring
  have hdy : p 1 - z 1 = (uy - (j : ℝ)) * ρ := by
    simp only [z, uy, mkR2_apply_one]
    field_simp
    ring
  refine dist_mkR2_lt hρ ?_
  rw [hdx, hdy]
  have hux_sq : (ux - (i : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
  have huy_sq : (uy - (j : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_pos_of_pos hρ]

/-! ### Covering Number Upper Bound at `ρ_n = 64^(-N_n)` with `N_n = 2 * (n + 1)!` -/

lemma coveringNumber_tVal_pow8_le {n : ℕ} (hn : 2 ≤ n) :
    let N : ℕ := 2 * (n + 1).factorial
    (coveringNumber (attractor tVal) (((64 : ℝ) ^ N)⁻¹)) ^ 8 ≤
      (6 * N + 15) ^ 16 * 2 ^ (8 * N) * (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) := by
  classical
  intro N
  have hN_ge : 12 ≤ N := by
    have hfac : Nat.factorial 3 ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    rw [h3] at hfac
    omega
  set ρ : ℝ := ((64 : ℝ) ^ N)⁻¹
  have hρ_pos : 0 < ρ := by positivity
  have ht0 : 0 ≤ tVal := tVal_pos.le
  have ht1 : tVal ≤ 1 := by linarith [tVal_lt_one_seventh]
  have htn0 : 0 ≤ tTrunc n := tTrunc_nonneg n
  have htn1 : tTrunc n ≤ 1 := by linarith [tTrunc_lt_one_seventh n]
  have hdiff_le_ρ : tVal - tTrunc n ≤ ρ := by
    have h1 := tVal_sub_tTrunc_le n
    have h4 : 4 * (n + 1).factorial = 2 * N := by omega
    rw [h4] at h1
    have h2N : (64 : ℝ) ^ (2 * N) = (64 : ℝ) ^ N * (64 : ℝ) ^ N := by
      rw [← pow_add]; congr 1; omega
    rw [h2N, mul_inv] at h1
    have h64N : (2 : ℝ) ≤ (64 : ℝ) ^ N := by
      calc (2 : ℝ) ≤ (64 : ℝ) ^ 1 := by norm_num
        _ ≤ (64 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv_le : 2 * ((64 : ℝ) ^ N)⁻¹ ≤ 1 := by
      rw [show (2 : ℝ) * ((64 : ℝ) ^ N)⁻¹ = 2 / (64 : ℝ) ^ N by ring]
      exact (div_le_one (by positivity)).mpr h64N
    have hprod : 2 * (((64 : ℝ) ^ N)⁻¹ * ((64 : ℝ) ^ N)⁻¹) ≤ ((64 : ℝ) ^ N)⁻¹ := by
      have : (0 : ℝ) ≤ ((64 : ℝ) ^ N)⁻¹ := by positivity
      nlinarith
    linarith
  -- Choose `C σ` for every `σ : List SymType`
  choose C hC_mem hC_card using exists_transFinset n
  let B : ℕ := 3 * N + 7
  let S : Finset R2 :=
    (cutset N).biUnion (fun σ => (C σ).biUnion (fun c => gridCoverAround c B ρ))
  have hcov : ∀ p, p ∈ attractor tVal → ∃ z, z ∈ S ∧ p ∈ Metric.ball z ρ := by
    rintro p ⟨ω, rfl⟩
    obtain ⟨L, hL_mem⟩ := exists_cutset_prefix (by omega : 1 ≤ N) ω
    set σ := typePrefix ω L
    have hσ_len : σ.length = L := typePrefix_length ω L
    have hL_le : L ≤ N := by rw [← hσ_len]; exact cutset_length_le hL_mem
    have ⟨hE_ge, _⟩ := cutset_ePeak_bounds hL_mem
    let w := wordPrefix ω L
    have hw_type : w.map symType = σ := rfl
    let c : R2 := applyWord (tTrunc n) w 0
    have hc_mem : c ∈ C σ := hC_mem σ w hw_type
    -- Bound `dist (codingMap tVal ω) c ≤ B * ρ`
    have hd1 : dist (codingMap tVal ω) (codingMap (tTrunc n) ω) ≤ ρ := by
      calc dist (codingMap tVal ω) (codingMap (tTrunc n) ω)
          ≤ |tVal - tTrunc n| := dist_codingMap_le ht0 ht1 htn0 htn1 ω
        _ = tVal - tTrunc n := abs_of_pos (tVal_sub_tTrunc_pos n)
        _ ≤ ρ := hdiff_le_ρ
    have hd2 : dist (codingMap (tTrunc n) ω) c ≤ (3 * (N : ℝ) + 6) * ρ := by
      rw [codingMap_eq_applyWord htn0 htn1 ω L, applyWord_eq_add]
      change dist (aWord σ (codingMap (tTrunc n) (fun k => ω (k + L))) + c) c ≤ _
      rw [dist_eq_norm, add_sub_cancel_right]
      have hnorm_a := norm_aWord_le_ePeak σ (codingMap (tTrunc n) (fun k => ω (k + L)))
      have hnorm_tail := norm_codingMap_le htn0 htn1 (fun k => ω (k + L))
      have hinvE : ((64 : ℝ) ^ ePeak σ)⁻¹ ≤ ρ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hE_ge)
      have hL_real : (σ.length : ℝ) ≤ (N : ℝ) := by rw [hσ_len]; exact_mod_cast hL_le
      calc ‖aWord σ (codingMap (tTrunc n) (fun k => ω (k + L)))‖
          ≤ ((σ.length : ℝ) + 2) * ((64 : ℝ) ^ ePeak σ)⁻¹ *
            ‖codingMap (tTrunc n) (fun k => ω (k + L))‖ := hnorm_a
        _ ≤ ((N : ℝ) + 2) * ρ * 3 := by gcongr
        _ = (3 * (N : ℝ) + 6) * ρ := by ring
    have hd_tot : dist (codingMap tVal ω) c ≤ (B : ℝ) * ρ := by
      have htri := dist_triangle (codingMap tVal ω) (codingMap (tTrunc n) ω) c
      have hB : (B : ℝ) = 3 * (N : ℝ) + 7 := by simp [B]
      rw [hB]
      linarith
    obtain ⟨z, hz_grid, hz_ball⟩ := mem_gridCoverAround_ball hρ_pos hd_tot
    refine ⟨z, Finset.mem_biUnion.mpr ⟨σ, hL_mem, Finset.mem_biUnion.mpr ⟨c, hc_mem, hz_grid⟩⟩, hz_ball⟩
  -- Bound `S.card`
  let K : ℕ := (cutset N).sup (fun σ => (C σ).card)
  have hS_le : S.card ≤ (2 * B + 1) ^ 2 * 2 ^ N * K := by
    have h1 : S.card ≤ ∑ σ ∈ cutset N, ((C σ).biUnion (fun c => gridCoverAround c B ρ)).card :=
      Finset.card_biUnion_le
    have h2 : ∀ σ ∈ cutset N,
        ((C σ).biUnion (fun c => gridCoverAround c B ρ)).card ≤ (2 * B + 1) ^ 2 * K := by
      intro σ hσ
      have h3 : ((C σ).biUnion (fun c => gridCoverAround c B ρ)).card ≤
          ∑ c ∈ C σ, (gridCoverAround c B ρ).card := Finset.card_biUnion_le
      have h4 : ∑ c ∈ C σ, (gridCoverAround c B ρ).card ≤ (C σ).card * (2 * B + 1) ^ 2 := by
        calc ∑ c ∈ C σ, (gridCoverAround c B ρ).card
            ≤ ∑ _c ∈ C σ, (2 * B + 1) ^ 2 :=
              Finset.sum_le_sum fun c _ => card_gridCoverAround_le c B ρ
          _ = (C σ).card * (2 * B + 1) ^ 2 := by simp
      have hC_le_K : (C σ).card ≤ K := Finset.le_sup (f := fun σ => (C σ).card) hσ
      calc ((C σ).biUnion (fun c => gridCoverAround c B ρ)).card
          ≤ (C σ).card * (2 * B + 1) ^ 2 := h3.trans h4
        _ ≤ K * (2 * B + 1) ^ 2 := Nat.mul_le_mul_right _ hC_le_K
        _ = (2 * B + 1) ^ 2 * K := mul_comm _ _
    calc S.card
        ≤ ∑ σ ∈ cutset N, ((C σ).biUnion (fun c => gridCoverAround c B ρ)).card := h1
      _ ≤ ∑ _σ ∈ cutset N, ((2 * B + 1) ^ 2 * K) := Finset.sum_le_sum h2
      _ = (cutset N).card * ((2 * B + 1) ^ 2 * K) := by simp
      _ ≤ 2 ^ N * ((2 * B + 1) ^ 2 * K) := Nat.mul_le_mul_right _ (card_cutset_le N)
      _ = (2 * B + 1) ^ 2 * 2 ^ N * K := by ring
  have hK8 : K ^ 8 ≤ (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) := by
    by_cases hne : (cutset N).Nonempty
    · obtain ⟨σ, hσ_mem, hσ_eq⟩ := Finset.exists_mem_eq_sup (cutset N) hne (fun σ => (C σ).card)
      have hK_eq : K = (C σ).card := hσ_eq
      rw [hK_eq]
      have ⟨_, hE_hi⟩ := cutset_ePeak_bounds hσ_mem
      calc (C σ).card ^ 8
          ≤ (2 * qNat n) ^ 8 * 64 ^ (9 * ePeak σ) := hC_card σ
        _ ≤ (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have hempty : cutset N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hK0 : K = 0 := by simp [K, hempty]
      rw [hK0]
      simp
  have hcov_le : coveringNumber (attractor tVal) ρ ≤ (2 * B + 1) ^ 2 * 2 ^ N * K :=
    (coveringNumber_le hcov).trans hS_le
  have h2B : 2 * B + 1 = 6 * N + 15 := by omega
  rw [h2B] at hcov_le
  calc (coveringNumber (attractor tVal) ρ) ^ 8
      ≤ ((6 * N + 15) ^ 2 * 2 ^ N * K) ^ 8 := Nat.pow_le_pow_left hcov_le 8
    _ = (6 * N + 15) ^ 16 * 2 ^ (8 * N) * K ^ 8 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (6 * N + 15) ^ 16 * 2 ^ (8 * N) * ((2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7))) :=
        Nat.mul_le_mul_left _ hK8
    _ = (6 * N + 15) ^ 16 * 2 ^ (8 * N) * (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) := by ring

/-! ### Lemma 4 Conclusion: `\underline{dim}_B(F^{(t)}) ≤ 31/24` -/

lemma ereal_le_coe_of_forall_add' {d : ℝ} {a : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((d + ε : ℝ) : EReal)) : a ≤ (d : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact EReal.coe_le_coe_iff.mp (h ε hε)

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hpos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hpos.ne' hpos.ne']
    ring
  linarith

theorem lowerBoxDim_attractor_tVal_le :
    lowerBoxDim (attractor tVal) ≤ ((31 / 24 : ℝ) : EReal) := by
  refine ereal_le_coe_of_forall_add' fun ε hε => ?_
  refine Filter.liminf_le_of_frequently_le' ?_
  refine frequently_nhdsWithin_Ioi_of_seq fun δ hδ => ?_
  -- Choose `n ≥ 2` large enough so all error terms are `< ε` and `ρ_n < δ`
  have htend_N : Filter.Tendsto (fun n : ℕ => ((2 * (n + 1).factorial : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have : n ≤ 2 * (n + 1).factorial := by
      have := Nat.self_le_factorial (n + 1); omega
    exact_mod_cast this
  have htend_n : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hEv1 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hEv2 : ∀ᶠ n : ℕ in Filter.atTop, (1 / δ) + 1 < ((2 * (n + 1).factorial : ℕ) : ℝ) :=
    htend_N.eventually_gt_atTop _
  have hEv3 : ∀ᶠ n : ℕ in Filter.atTop, 6 / ε < (n : ℝ) :=
    htend_n.eventually_gt_atTop _
  have hEv4 : ∀ᶠ n : ℕ in Filter.atTop, (400 / ε) ^ 2 + 100 < ((2 * (n + 1).factorial : ℕ) : ℝ) :=
    htend_N.eventually_gt_atTop _
  rcases (hEv1.and (hEv2.and (hEv3.and hEv4))).exists with ⟨n, hn2, hNδ, hnε, hNε⟩
  set N : ℕ := 2 * (n + 1).factorial
  set ρ : ℝ := ((64 : ℝ) ^ N)⁻¹
  have hN_ge : 12 ≤ N := by
    have hfac : Nat.factorial 3 ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    rw [h3] at hfac
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_δ : ρ < δ := by
    have hN_lt_64N : (N : ℝ) < (64 : ℝ) ^ N := by
      have hnat : N < 64 ^ N := by
        calc N < 2 ^ N := Nat.lt_two_pow_self
          _ ≤ 64 ^ N := Nat.pow_le_pow_left (by norm_num) _
      exact_mod_cast hnat
    have h1 : 1 / δ < (64 : ℝ) ^ N := by linarith
    rw [show ρ = ((64 : ℝ) ^ N)⁻¹ from rfl, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  refine ⟨ρ, hρ_pos, hρ_lt_δ, ?_⟩
  rw [EReal.coe_le_coe_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    push_cast; rfl
  have hneg_log_ρ : -Real.log ρ = 6 * (N : ℝ) * Real.log 2 := by
    simp only [ρ, Real.log_inv, neg_neg, Real.log_pow, hlog64]
    ring
  have hcov_pos : 0 < (coveringNumber (attractor tVal) ρ : ℝ) := by
    have hne : (attractor tVal).Nonempty := Set.range_nonempty _
    have ht0 : 0 ≤ tVal := tVal_pos.le
    have ht1 : tVal ≤ 1 := by linarith [tVal_lt_one_seventh]
    have hfin := exists_finite_cover_attractor ht0 ht1 hρ_pos
    have hge1 : 1 ≤ coveringNumber (attractor tVal) ρ := by
      rcases hne with ⟨p₀, hp₀⟩
      have hT := le_coveringNumber_of_separated_radius (E := attractor tVal) (r := ρ) (ρ := ρ)
        (T := {p₀}) (fun S hS x hx => by
          simp only [Finset.mem_singleton] at hx
          rw [hx]
          rcases hS p₀ hp₀ with ⟨c, hc, hball⟩
          exact ⟨c, hc, hball⟩)
        (by simp) hfin
      simpa using hT
    exact_mod_cast (by omega : 0 < coveringNumber (attractor tVal) ρ)
  have hpow8_real : ((coveringNumber (attractor tVal) ρ : ℝ)) ^ 8 ≤
      ((6 * (N : ℝ) + 15) ^ 16) * ((2 : ℝ) ^ (8 * N)) *
      ((2 * (qNat n : ℝ)) ^ 8) * ((64 : ℝ) ^ (9 * (N + 7))) := by
    have hnat : (coveringNumber (attractor tVal) ρ) ^ 8 ≤
        (6 * N + 15) ^ 16 * 2 ^ (8 * N) * (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) :=
      coveringNumber_tVal_pow8_le hn2
    have hcast : (((coveringNumber (attractor tVal) ρ) ^ 8 : ℕ) : ℝ) ≤
        (((6 * N + 15) ^ 16 * 2 ^ (8 * N) * (2 * qNat n) ^ 8 * 64 ^ (9 * (N + 7)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast
  have hlog8 : 8 * Real.log (coveringNumber (attractor tVal) ρ : ℝ) ≤
      16 * Real.log (6 * (N : ℝ) + 15) + 8 * (N : ℝ) * Real.log 2 +
      8 * Real.log 2 + 8 * Real.log (qNat n : ℝ) + 9 * ((N : ℝ) + 7) * (6 * Real.log 2) := by
    have h1 := Real.log_le_log (by positivity) hpow8_real
    have hq_pos : (0 : ℝ) < (qNat n : ℝ) := Nat.cast_pos.mpr (qNat_pos n)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num) hq_pos.ne', hlog64] at h1
    push_cast at h1
    linarith
  have hlog_q : Real.log (qNat n : ℝ) = 24 * (n.factorial : ℝ) * Real.log 2 := by
    have hqR : (qNat n : ℝ) = (64 : ℝ) ^ (4 * n.factorial) := by unfold qNat; push_cast; rfl
    rw [hqR, Real.log_pow, hlog64]
    push_cast; ring
  have hN_fac : (N : ℝ) = 2 * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    have hnat : N = 2 * (n + 1) * n.factorial := by
      change 2 * (n + 1).factorial = 2 * (n + 1) * n.factorial
      rw [Nat.factorial_succ]; ring
    exact_mod_cast hnat
  -- Bound each of the three error terms by `ε / 3` after dividing by `48 * N * log 2`
  have hdenom_pos : 0 < 48 * (N : ℝ) * Real.log 2 := by positivity
  -- Error term 1: `8 * log q_n = 192 * n! * log 2 = (96 / (n+1)) * N * log 2 ≤ (ε/3) * 48 * N * log 2`
  have herr1 : 8 * Real.log (qNat n : ℝ) ≤ (ε / 3) * (48 * (N : ℝ) * Real.log 2) := by
    rw [hlog_q, hN_fac]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h6 := (div_lt_iff₀ hε).mp hnε
    have hstep : 192 ≤ 32 * ε * ((n : ℝ) + 1) := by nlinarith
    have hmul : 192 * ((n.factorial : ℝ) * Real.log 2) ≤
        (32 * ε * ((n : ℝ) + 1)) * ((n.factorial : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    linarith
  -- Error term 2: `8 * log 2 + 378 * log 2 = 386 * log 2 ≤ (ε/3) * 48 * N * log 2`
  have herr2 : 8 * Real.log 2 + 9 * 7 * (6 * Real.log 2) ≤ (ε / 3) * (48 * (N : ℝ) * Real.log 2) := by
    have hsqrt_pos : 0 < 400 / ε := by positivity
    have hN_gt : 400 / ε < (N : ℝ) := by
      have hsq : 400 / ε ≤ (400 / ε) ^ 2 + 100 := by
        nlinarith [sq_nonneg (400 / ε - 1)]
      linarith
    have h400 := (div_lt_iff₀ hε).mp hN_gt
    have hstep : (386 : ℝ) ≤ 16 * ε * (N : ℝ) := by linarith
    have hmul : (386 : ℝ) * Real.log 2 ≤ (16 * ε * (N : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hstep hlog2_pos.le
    linarith
  -- Error term 3: `16 * log (6 * N + 15) ≤ 16 * 2 * sqrt(8 * N) ≤ 96 * sqrt N ≤ (ε/3) * 48 * N * log 2`
  have herr3 : 16 * Real.log (6 * (N : ℝ) + 15) ≤ (ε / 3) * (48 * (N : ℝ) * Real.log 2) := by
    have hlog_le := log_le_two_sqrt (by positivity : (0 : ℝ) < 6 * (N : ℝ) + 15)
    have h6N_le : 6 * (N : ℝ) + 15 ≤ 9 * (N : ℝ) := by
      have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have hsqrt_le : Real.sqrt (6 * (N : ℝ) + 15) ≤ 3 * Real.sqrt (N : ℝ) := by
      calc Real.sqrt (6 * (N : ℝ) + 15)
          ≤ Real.sqrt (9 * (N : ℝ)) := Real.sqrt_le_sqrt h6N_le
        _ = Real.sqrt 9 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 3 * Real.sqrt (N : ℝ) := by
            have h9 : Real.sqrt 9 = 3 := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h9]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h1
      linarith
    have hsqrtN_gt : 400 / ε < Real.sqrt (N : ℝ) := by
      have h1 : (400 / ε) ^ 2 < (N : ℝ) := by linarith
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have h400 := (div_lt_iff₀ hε).mp hsqrtN_gt
    have h96 : 96 * Real.sqrt (N : ℝ) ≤ 8 * ε * (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hmul : 96 * Real.sqrt (N : ℝ) ≤ (8 * ε * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
        nlinarith
      rw [mul_assoc, hsq] at hmul
      exact hmul
    have h8log : 8 * ε * (N : ℝ) ≤ 16 * ε * (N : ℝ) * Real.log 2 := by
      have hpos : 0 ≤ ε * (N : ℝ) := by positivity
      nlinarith
    linarith
  rw [hneg_log_ρ, div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (N : ℝ) * Real.log 2)]
  linarith

end Banaji2612

end
