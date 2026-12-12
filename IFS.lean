module

public import Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.Discrete

@[expose] public section

namespace Banaji2612

abbrev R2 := EuclideanSpace ℝ (Fin 2)

def mkR2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

@[simp] lemma mkR2_apply_zero (x y : ℝ) : (mkR2 x y) 0 = x := rfl
@[simp] lemma mkR2_apply_one (x y : ℝ) : (mkR2 x y) 1 = y := rfl

lemma r2_ext {p q : R2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_sq_r2 (p q : R2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.dist_eq]

lemma norm_sq_r2 (p : R2) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

lemma dist_mkR2_lt {p q : R2} {r : ℝ} (hr : 0 < r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < r ^ 2) : dist p q < r := by
  have hsq : dist p q ^ 2 < r ^ 2 := by rw [dist_sq_r2]; exact h
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma le_dist_of_coord_zero {p q : R2} {d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ |p 0 - q 0|) : d ≤ dist p q := by
  have h1 : d ^ 2 ≤ (p 0 - q 0) ^ 2 := by
    rw [← sq_abs (p 0 - q 0)]
    nlinarith [abs_nonneg (p 0 - q 0)]
  have h2 : d ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_r2]
    nlinarith [sq_nonneg (p 1 - q 1)]
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma le_dist_of_coord_one {p q : R2} {d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ |p 1 - q 1|) : d ≤ dist p q := by
  have h1 : d ^ 2 ≤ (p 1 - q 1) ^ 2 := by
    rw [← sq_abs (p 1 - q 1)]
    nlinarith [abs_nonneg (p 1 - q 1)]
  have h2 : d ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_r2]
    nlinarith [sq_nonneg (p 0 - q 0)]
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma coveringNumber_le {E : Set R2} {r : ℝ} {S : Finset R2}
    (hcov : ∀ y, y ∈ E → ∃ x, x ∈ S ∧ y ∈ Metric.ball x r) :
    coveringNumber E r ≤ S.card :=
  Nat.sInf_le ⟨S, le_rfl, hcov⟩

lemma le_coveringNumber_of_separated_radius {E : Set R2} {r ρ : ℝ} {T : Finset R2}
    (hTcov : ∀ S : Finset R2, (∀ y, y ∈ E → ∃ c, c ∈ S ∧ y ∈ Metric.ball c r) →
      ∀ x ∈ T, ∃ c ∈ S, dist x c < ρ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * ρ ≤ dist x y)
    (hfin : ∃ S : Finset R2, ∀ y, y ∈ E → ∃ c, c ∈ S ∧ y ∈ Metric.ball c r) :
    T.card ≤ coveringNumber E r := by
  have hne : { n : ℕ | ∃ S : Finset R2, S.card ≤ n ∧
      ∀ y, y ∈ E → ∃ x, x ∈ S ∧ y ∈ Metric.ball x r }.Nonempty := by
    rcases hfin with ⟨S, hS⟩
    exact ⟨S.card, S, le_rfl, hS⟩
  refine le_csInf hne ?_
  rintro n ⟨S, hSn, hS⟩
  choose f hfS hfdist using hTcov S hS
  have hinj : ∀ (x : R2) (hx : x ∈ T) (y : R2) (hy : y ∈ T), f x hx = f y hy → x = y := by
    intro x hx y hy hxy
    by_contra hne_xy
    have h1 := hsep x hx y hy hne_xy
    have h2 : dist x y ≤ dist x (f x hx) + dist (f x hx) y := dist_triangle _ _ _
    have h3 : dist x (f x hx) < ρ := hfdist x hx
    have h4 : dist (f x hx) y < ρ := by rw [hxy, dist_comm]; exact hfdist y hy
    linarith
  have hcard : T.card ≤ S.card := by
    classical
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ T then f x hx else 0) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      simp [hx, hfS]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only [hx, hy, ↓reduceDIte] at hxy
      exact hinj x hx y hy hxy
  exact hcard.trans hSn

/-! ### Alphabet and Linear/Affine Maps for `(α, M) = (4, 64)` -/

inductive SymType where
  | F : SymType
  | G : SymType
  deriving DecidableEq

instance : Fintype SymType where
  elems := {SymType.F, SymType.G}
  complete := fun x => by cases x <;> simp

lemma card_symType : Fintype.card SymType = 2 := rfl

abbrev M_val : ℕ := 64
abbrev alpha_val : ℕ := 4
abbrev Ma_val : ℕ := 64 ^ 4

inductive Sym where
  | F (a b : Fin Ma_val) : Sym
  | G (d : Fin M_val) : Sym
  deriving DecidableEq

def symType : Sym → SymType
  | Sym.F _ _ => SymType.F
  | Sym.G _ => SymType.G

def symEquivSum : Sym ≃ (Fin Ma_val × Fin Ma_val) ⊕ Fin M_val where
  toFun
    | Sym.F a b => Sum.inl (a, b)
    | Sym.G d => Sum.inr d
  invFun
    | Sum.inl (a, b) => Sym.F a b
    | Sum.inr d => Sym.G d
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | d <;> rfl

instance : Fintype Sym := Fintype.ofEquiv _ symEquivSum.symm

instance : Inhabited Sym := ⟨Sym.G ⟨0, by norm_num⟩⟩

instance : TopologicalSpace Sym := ⊥
instance : DiscreteTopology Sym := ⟨rfl⟩

lemma card_sym : Fintype.card Sym = 64 ^ 8 + 64 := by
  rw [Fintype.card_congr symEquivSum, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  norm_num [Ma_val, M_val]

noncomputable def aF_equiv : R2 ≃ₗ[ℝ] R2 where
  toFun p := mkR2 ((64 : ℝ) ^ (-(4 : ℤ)) * p 0) ((64 : ℝ) ^ (-(8 : ℤ)) * p 1)
  invFun p := mkR2 ((64 : ℝ) ^ (4 : ℕ) * p 0) ((64 : ℝ) ^ (8 : ℕ) * p 1)
  map_add' p q := by
    apply r2_ext <;> simp [mul_add]
  map_smul' r p := by
    apply r2_ext <;> simp <;> ring
  left_inv p := by
    apply r2_ext <;> simp [zpow_neg]
  right_inv p := by
    apply r2_ext <;> simp [zpow_neg]

noncomputable def aG_equiv : R2 ≃ₗ[ℝ] R2 where
  toFun p := mkR2 ((64 : ℝ) ^ (-(4 : ℤ)) * p 0 + ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * p 1)
                  ((64 : ℝ)⁻¹ * p 1)
  invFun p := mkR2 ((64 : ℝ) ^ (4 : ℕ) * p 0 - ((64 : ℝ) ^ (4 : ℕ) - 64) * p 1)
                   ((64 : ℝ) * p 1)
  map_add' p q := by
    apply r2_ext <;> (simp; ring)
  map_smul' r p := by
    apply r2_ext <;> (simp; ring)
  left_inv p := by
    apply r2_ext
    · simp [zpow_neg]; ring
    · simp [zpow_neg]
  right_inv p := by
    apply r2_ext
    · simp [zpow_neg]; ring
    · simp [zpow_neg]

noncomputable def aTypeEquiv : SymType → (R2 ≃ₗ[ℝ] R2)
  | SymType.F => aF_equiv
  | SymType.G => aG_equiv

lemma norm_aF_le (v : R2) : ‖aF_equiv v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  have hsq : ‖aF_equiv v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_r2, norm_sq_r2]
    simp only [aF_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mkR2_apply_zero, mkR2_apply_one]
    have h1 : ((64 : ℝ) ^ (-(4 : ℤ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
    have h2 : ((64 : ℝ) ^ (-(8 : ℤ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (aF_equiv v), norm_nonneg v]

lemma norm_aG_le (v : R2) : ‖aG_equiv v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  have hsq : ‖aG_equiv v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_r2, norm_sq_r2]
    simp only [aG_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mkR2_apply_zero, mkR2_apply_one]
    have hc : ∀ x y : ℝ, ((64 : ℝ) ^ (-(4 : ℤ)) * x + ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * y) ^ 2
        + ((64 : ℝ)⁻¹ * y) ^ 2 ≤ (1 / 4 : ℝ) * (x ^ 2 + y ^ 2) := by
      intro x y
      have hsub : (1 / 4 : ℝ) * (x ^ 2 + y ^ 2) -
          (((64 : ℝ) ^ (-(4 : ℤ)) * x + ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * y) ^ 2
          + ((64 : ℝ)⁻¹ * y) ^ 2) ≥ 0 := by
        have hcross : 2 * ((64 : ℝ) ^ (-(4 : ℤ)) * x) * (((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * y)
            ≤ ((64 : ℝ) ^ (-(4 : ℤ)) * x) ^ 2 + (((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * y) ^ 2 := by
          nlinarith [sq_nonneg ((64 : ℝ) ^ (-(4 : ℤ)) * x - ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * y)]
        have h1 : 2 * ((64 : ℝ) ^ (-(4 : ℤ))) ^ 2 ≤ (1 / 4 : ℝ) := by norm_num
        have h2 : 2 * ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) ^ 2 + ((64 : ℝ)⁻¹) ^ 2 ≤ (1 / 4 : ℝ) := by norm_num
        nlinarith [sq_nonneg x, sq_nonneg y]
      linarith
    have := hc (v 0) (v 1)
    linarith
  nlinarith [norm_nonneg (aG_equiv v), norm_nonneg v]

lemma norm_aType_le (t : SymType) (v : R2) : ‖aTypeEquiv t v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  cases t
  · exact norm_aF_le v
  · exact norm_aG_le v

noncomputable def aTypeCLM (t : SymType) : R2 →L[ℝ] R2 :=
  (aTypeEquiv t).toLinearMap.mkContinuous (1 / 2) (norm_aType_le t)

@[simp] lemma aTypeCLM_apply (t : SymType) (v : R2) : aTypeCLM t v = aTypeEquiv t v := rfl

lemma aTypeCLM_e1 (t : SymType) :
    aTypeCLM t (mkR2 1 0) = ((64 : ℝ) ^ (-(4 : ℤ))) • mkR2 1 0 := by
  cases t <;> apply r2_ext <;> simp [aTypeEquiv, aF_equiv, aG_equiv]

noncomputable def tauSym (s : ℝ) : Sym → R2
  | Sym.F a b => mkR2 (((64 : ℝ) ^ (-(4 : ℤ))) * ((a.val : ℝ) + s * (b.val : ℝ))) 0
  | Sym.G d => mkR2 ((64 : ℝ)⁻¹ * (d.val : ℝ)) ((64 : ℝ)⁻¹ * (d.val : ℝ))

noncomputable def phiSym (s : ℝ) (i : Sym) (p : R2) : R2 :=
  aTypeCLM (symType i) p + tauSym s i

lemma phiSym_isContraction (s : ℝ) (i : Sym) :
    IsInvertibleAffineContraction (phiSym s i) := by
  refine ⟨⟨aTypeEquiv (symType i), tauSym s i, fun _ => rfl⟩, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro x y
  simp only [phiSym]
  rw [dist_add_right, dist_eq_norm, ← map_sub]
  exact norm_aType_le (symType i) (x - y)

lemma norm_tauSym_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Sym) :
    ‖tauSym s i‖ ≤ 3 := by
  cases i with
  | F a b =>
    have ha : (a.val : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) := by exact_mod_cast a.isLt.le
    have hb : (b.val : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) := by exact_mod_cast b.isLt.le
    have hx0 : 0 ≤ (64 : ℝ) ^ (-(4 : ℤ)) * ((a.val : ℝ) + s * (b.val : ℝ)) := by positivity
    have hx1 : (64 : ℝ) ^ (-(4 : ℤ)) * ((a.val : ℝ) + s * (b.val : ℝ)) ≤ 2 := by
      have : (a.val : ℝ) + s * (b.val : ℝ) ≤ 2 * (64 : ℝ) ^ (4 : ℕ) := by nlinarith
      have hpos : (0 : ℝ) < (64 : ℝ) ^ (-(4 : ℤ)) := by norm_num
      have hmul : (64 : ℝ) ^ (-(4 : ℤ)) * (2 * (64 : ℝ) ^ (4 : ℕ)) = 2 := by norm_num
      nlinarith
    have hsq : ‖tauSym s (Sym.F a b)‖ ^ 2 ≤ 3 ^ 2 := by
      rw [norm_sq_r2]
      simp only [tauSym, mkR2_apply_zero, mkR2_apply_one, zero_pow two_ne_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (tauSym s (Sym.F a b))]
  | G d =>
    have hd : (d.val : ℝ) ≤ 64 := by exact_mod_cast d.isLt.le
    have h0 : 0 ≤ (64 : ℝ)⁻¹ * (d.val : ℝ) := by positivity
    have h1 : (64 : ℝ)⁻¹ * (d.val : ℝ) ≤ 1 := by nlinarith
    have hsq : ‖tauSym s (Sym.G d)‖ ^ 2 ≤ 3 ^ 2 := by
      rw [norm_sq_r2]
      simp only [tauSym, mkR2_apply_zero, mkR2_apply_one]
      nlinarith
    nlinarith [norm_nonneg (tauSym s (Sym.G d))]

/-! ### Words, Linear Products, and Affine Compositions -/

noncomputable def applyWord (s : ℝ) : List Sym → R2 → R2
  | [], p => p
  | i :: w, p => phiSym s i (applyWord s w p)

noncomputable def aWord : List SymType → (R2 →L[ℝ] R2)
  | [] => ContinuousLinearMap.id ℝ R2
  | t :: σ => (aTypeCLM t).comp (aWord σ)

lemma aWord_append (σ₁ σ₂ : List SymType) :
    aWord (σ₁ ++ σ₂) = (aWord σ₁).comp (aWord σ₂) := by
  induction σ₁ with
  | nil => ext p; simp [aWord]
  | cons t σ ih =>
    ext p
    simp [aWord, ih]

lemma aWord_e1 (σ : List SymType) :
    aWord σ (mkR2 1 0) = (((64 : ℝ) ^ (-(4 : ℤ))) ^ σ.length) • mkR2 1 0 := by
  induction σ with
  | nil => simp [aWord]
  | cons t σ ih =>
    simp only [aWord, ContinuousLinearMap.comp_apply, ih, map_smul, aTypeCLM_e1,
      smul_smul, List.length_cons, pow_succ]

lemma applyWord_eq_add (s : ℝ) (w : List Sym) (p : R2) :
    applyWord s w p = aWord (w.map symType) p + applyWord s w 0 := by
  induction w with
  | nil => simp [applyWord, aWord]
  | cons i w ih =>
    simp only [applyWord, List.map_cons, aWord, ContinuousLinearMap.comp_apply, phiSym]
    rw [ih, map_add, add_assoc]

lemma applyWord_append (s : ℝ) (w₁ w₂ : List Sym) (p : R2) :
    applyWord s (w₁ ++ w₂) p = applyWord s w₁ (applyWord s w₂ p) := by
  induction w₁ with
  | nil => rfl
  | cons i w ih => simp [applyWord, ih]

lemma norm_aWord_le (σ : List SymType) (v : R2) :
    ‖aWord σ v‖ ≤ (1 / 2 : ℝ) ^ σ.length * ‖v‖ := by
  induction σ with
  | nil => simp [aWord]
  | cons t σ ih =>
    simp only [aWord, ContinuousLinearMap.comp_apply, List.length_cons, pow_succ']
    calc ‖aTypeCLM t (aWord σ v)‖
        ≤ (1 / 2 : ℝ) * ‖aWord σ v‖ := norm_aType_le t _
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ σ.length * ‖v‖) := by nlinarith
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ σ.length * ‖v‖ := by ring

/-! ### Liouville Number `t` and Rational Truncations `t_n = p_n / q_n` -/

noncomputable def tTerm (j : ℕ) : ℝ :=
  ((64 : ℝ) ^ (4 * (j + 1).factorial))⁻¹

lemma tTerm_pos (j : ℕ) : 0 < tTerm j := by
  unfold tTerm; positivity

lemma tTerm_le_geom (j : ℕ) : tTerm j ≤ (1 / 2 : ℝ) ^ j := by
  unfold tTerm
  have hfac : j ≤ 4 * (j + 1).factorial := by
    have h1 : j + 1 ≤ (j + 1).factorial := Nat.self_le_factorial (j + 1)
    omega
  have hpow : (2 : ℝ) ^ j ≤ (64 : ℝ) ^ (4 * (j + 1).factorial) := by
    calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (4 * (j + 1).factorial) :=
          pow_le_pow_right₀ (by norm_num) hfac
      _ ≤ (64 : ℝ) ^ (4 * (j + 1).factorial) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hpow

lemma summable_tTerm : Summable tTerm :=
  Summable.of_nonneg_of_le (fun j => (tTerm_pos j).le) tTerm_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

noncomputable def tVal : ℝ := ∑' j : ℕ, tTerm j

noncomputable def tTrunc (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, tTerm j

def qNat (n : ℕ) : ℕ := 64 ^ (4 * n.factorial)

def pNat (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, 64 ^ (4 * (n.factorial - (j + 1).factorial))

lemma qNat_pos (n : ℕ) : 0 < qNat n := by
  unfold qNat; positivity

lemma tTrunc_eq_div (n : ℕ) : tTrunc n = (pNat n : ℝ) / (qNat n : ℝ) := by
  unfold tTrunc pNat qNat tTerm
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hfac_le : (j + 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.succ_le_of_lt hj_lt)
  have hmul_le : 4 * (j + 1).factorial ≤ 4 * n.factorial := Nat.mul_le_mul_left 4 hfac_le
  push_cast
  have hq : (64 : ℝ) ^ (4 * n.factorial) =
      (64 : ℝ) ^ (4 * (n.factorial - (j + 1).factorial)) * (64 : ℝ) ^ (4 * (j + 1).factorial) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hfac_le]
  rw [hq]
  have hne1 : (64 : ℝ) ^ (4 * (n.factorial - (j + 1).factorial)) ≠ 0 := by positivity
  have hne2 : (64 : ℝ) ^ (4 * (j + 1).factorial) ≠ 0 := by positivity
  field_simp

lemma tVal_sub_tTrunc_eq (n : ℕ) :
    tVal - tTrunc n = ∑' k : ℕ, tTerm (k + n) := by
  have h := summable_tTerm.sum_add_tsum_nat_add n
  unfold tVal tTrunc
  linarith

lemma tVal_sub_tTrunc_pos (n : ℕ) : 0 < tVal - tTrunc n := by
  rw [tVal_sub_tTrunc_eq]
  have hsum : Summable (fun k => tTerm (k + n)) :=
    (summable_nat_add_iff n).mpr summable_tTerm
  have h0 : tTerm (0 + n) ≤ ∑' k : ℕ, tTerm (k + n) :=
    hsum.le_tsum 0 (fun k _ => (tTerm_pos _).le)
  exact lt_of_lt_of_le (tTerm_pos _) h0

lemma tVal_sub_tTrunc_le (n : ℕ) :
    tVal - tTrunc n ≤ 2 * ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ := by
  rw [tVal_sub_tTrunc_eq]
  have hsum1 : Summable (fun k => tTerm (k + n)) :=
    (summable_nat_add_iff n).mpr summable_tTerm
  have hsum2 : Summable (fun k : ℕ => ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, tTerm (k + n) ≤ ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ * (1 / 2 : ℝ) ^ k := by
    intro k
    unfold tTerm
    have hfac : (n + 1).factorial + k ≤ (k + n + 1).factorial := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (k + 1 + n + 1).factorial = (k + 1 + n + 1) * (k + n + 1).factorial := by
          have : k + 1 + n + 1 = (k + n + 1) + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hpos : 1 ≤ (k + n + 1).factorial := Nat.factorial_pos _
        have h2 : 2 * (k + n + 1).factorial ≤ (k + 1 + n + 1) * (k + n + 1).factorial :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hexp : 4 * (n + 1).factorial + k ≤ 4 * (k + n + 1).factorial := by omega
    have hpow : (64 : ℝ) ^ (4 * (n + 1).factorial) * (2 : ℝ) ^ k ≤
        (64 : ℝ) ^ (4 * (k + n + 1).factorial) := by
      calc (64 : ℝ) ^ (4 * (n + 1).factorial) * (2 : ℝ) ^ k
          ≤ (64 : ℝ) ^ (4 * (n + 1).factorial) * (64 : ℝ) ^ k := by
            gcongr; norm_num
        _ = (64 : ℝ) ^ (4 * (n + 1).factorial + k) := (pow_add _ _ _).symm
        _ ≤ (64 : ℝ) ^ (4 * (k + n + 1).factorial) :=
            pow_le_pow_right₀ (by norm_num) hexp
    rw [one_div, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) hpow
  calc ∑' k : ℕ, tTerm (k + n)
      ≤ ∑' k : ℕ, ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ * (1 / 2 : ℝ) ^ k :=
        hsum1.tsum_le_tsum hle hsum2
    _ = ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 2 * ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ := by ring

lemma tVal_pos : 0 < tVal := by
  have := tVal_sub_tTrunc_pos 0
  simpa [tTrunc] using this

lemma tVal_lt_one_seventh : tVal < 1 / 7 := by
  have h := tVal_sub_tTrunc_le 0
  simp only [tTrunc, Finset.range_zero, Finset.sum_empty, sub_zero, zero_add,
    Nat.factorial_one, mul_one] at h
  have hnum : 2 * ((64 : ℝ) ^ 4)⁻¹ < 1 / 7 := by norm_num
  linarith

lemma tTrunc_nonneg (n : ℕ) : 0 ≤ tTrunc n :=
  Finset.sum_nonneg fun j _ => (tTerm_pos j).le

lemma tTrunc_lt_one_seventh (n : ℕ) : tTrunc n < 1 / 7 := by
  have h1 := tVal_sub_tTrunc_pos n
  have h2 := tVal_lt_one_seventh
  linarith

lemma tVal_irrational_linear {a b a' b' : ℕ}
    (h : (a : ℝ) + tVal * (b : ℝ) = (a' : ℝ) + tVal * (b' : ℝ)) :
    a = a' ∧ b = b' := by
  suffices hb : b = b' by
    subst hb
    have ha : (a : ℝ) = (a' : ℝ) := by linarith
    exact ⟨by exact_mod_cast ha, rfl⟩
  by_contra hne
  wlog hlt : b' < b generalizing a b a' b'
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) hne)
  let d : ℕ := b - b'
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_real : (d : ℝ) = (b : ℝ) - (b' : ℝ) := Nat.cast_sub hlt.le
  -- Choose `n = d + 2`, so `d * qNat n * (tVal - tTrunc n)` is a positive integer < 1
  let n : ℕ := d + 2
  have hdiff_pos : 0 < tVal - tTrunc n := tVal_sub_tTrunc_pos n
  have hdiff_le : tVal - tTrunc n ≤ 2 * ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ :=
    tVal_sub_tTrunc_le n
  have hmul_eq : (d : ℝ) * (qNat n : ℝ) * (tVal - tTrunc n) =
      ((a' : ℤ) - (a : ℤ)) * (qNat n : ℝ) - (d : ℝ) * (pNat n : ℝ) := by
    have hdt : (d : ℝ) * tVal = (a' : ℝ) - (a : ℝ) := by
      rw [hd_real]; linarith
    rw [tTrunc_eq_div n]
    have hqne : (qNat n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qNat_pos n).ne'
    have h1 : (d : ℝ) * (qNat n : ℝ) * (tVal - (pNat n : ℝ) / (qNat n : ℝ)) =
        ((d : ℝ) * tVal) * (qNat n : ℝ) - (d : ℝ) * (pNat n : ℝ) := by field_simp
    rw [h1, hdt]
    push_cast
    ring
  let m : ℤ := ((a' : ℤ) - (a : ℤ)) * (qNat n : ℤ) - (d : ℤ) * (pNat n : ℤ)
  have hm_eq : (m : ℝ) = (d : ℝ) * (qNat n : ℝ) * (tVal - tTrunc n) := by
    rw [hmul_eq]
    simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm_eq]
    have hq : (0 : ℝ) < (qNat n : ℝ) := Nat.cast_pos.mpr (qNat_pos n)
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    positivity
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    have : (1 : ℤ) ≤ m := by omega
    exact_mod_cast this
  have hm_lt_one : (m : ℝ) < 1 := by
    rw [hm_eq]
    have hq : (qNat n : ℝ) = (64 : ℝ) ^ (4 * n.factorial) := by
      unfold qNat; push_cast; rfl
    have hsub_fac : n ≤ (n + 1).factorial - n.factorial := by
      have h1 : (n + 1).factorial - n.factorial = n * n.factorial := by
        rw [Nat.factorial_succ]
        have : (n + 1) * n.factorial = n * n.factorial + n.factorial := by ring
        omega
      rw [h1]
      exact Nat.le_mul_of_pos_right n (Nat.factorial_pos n)
    have h2d : 2 * d < 64 ^ (4 * ((n + 1).factorial - n.factorial)) := by
      have h1 : 2 * d < 2 ^ n := by
        have haux : ∀ k : ℕ, 2 * k < 2 ^ (k + 2) := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih =>
            have hp : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
              have : k + 1 + 2 = (k + 2) + 1 := by omega
              rw [this, pow_succ']
            have hge : 2 ≤ 2 ^ (k + 2) :=
              le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k + 2))
            omega
        exact haux d
      have h2 : 2 ^ n ≤ 64 ^ (4 * ((n + 1).factorial - n.factorial)) := by
        calc 2 ^ n ≤ 2 ^ (4 * ((n + 1).factorial - n.factorial)) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 64 ^ (4 * ((n + 1).factorial - n.factorial)) :=
              Nat.pow_le_pow_left (by norm_num) _
      omega
    have h2d_real : (2 : ℝ) * (d : ℝ) < (64 : ℝ) ^ (4 * ((n + 1).factorial - n.factorial)) := by
      exact_mod_cast h2d
    have hsplit : (64 : ℝ) ^ (4 * (n + 1).factorial) =
        (64 : ℝ) ^ (4 * n.factorial) * (64 : ℝ) ^ (4 * ((n + 1).factorial - n.factorial)) := by
      rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (Nat.factorial_le (Nat.le_succ n))]
    calc (d : ℝ) * (qNat n : ℝ) * (tVal - tTrunc n)
        ≤ (d : ℝ) * (qNat n : ℝ) * (2 * ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹) := by
          gcongr
      _ = (2 * (d : ℝ)) / (64 : ℝ) ^ (4 * ((n + 1).factorial - n.factorial)) := by
          rw [hq, hsplit]
          have hne1 : (64 : ℝ) ^ (4 * n.factorial) ≠ 0 := by positivity
          have hne2 : (64 : ℝ) ^ (4 * ((n + 1).factorial - n.factorial)) ≠ 0 := by positivity
          field_simp
      _ < 1 := (div_lt_one (by positivity)).mpr h2d_real
  linarith

lemma phiSym_tVal_injective : Function.Injective (phiSym tVal) := by
  intro i j hij
  cases i with
  | F a b =>
    cases j with
    | F a' b' =>
      have h0 := congrArg (fun f => (f 0) 0) hij
      simp only [phiSym, map_zero, zero_add, tauSym, mkR2_apply_zero] at h0
      have hne : (64 : ℝ) ^ (-(4 : ℤ)) ≠ 0 := by norm_num
      have hlin : (a.val : ℝ) + tVal * (b.val : ℝ) = (a'.val : ℝ) + tVal * (b'.val : ℝ) :=
        mul_left_cancel₀ hne h0
      have ⟨ha, hb⟩ := tVal_irrational_linear hlin
      exact congrArg₂ Sym.F (Fin.ext ha) (Fin.ext hb)
    | G d =>
      -- Compare linear part applied to (0, 1) - (0, 0) in coordinate 1
      have h1 := congrArg (fun f => (f (mkR2 0 1) - f 0) 1) hij
      simp only [phiSym, PiLp.sub_apply, add_sub_add_right_eq_sub, map_zero, sub_zero,
        symType, aTypeCLM_apply, aTypeEquiv, aF_equiv, aG_equiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        mkR2_apply_zero, mkR2_apply_one, mul_one] at h1
      norm_num at h1
  | G d =>
    cases j with
    | F a b =>
      have h1 := congrArg (fun f => (f (mkR2 0 1) - f 0) 1) hij
      simp only [phiSym, PiLp.sub_apply, add_sub_add_right_eq_sub, map_zero, sub_zero,
        symType, aTypeCLM_apply, aTypeEquiv, aF_equiv, aG_equiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        mkR2_apply_zero, mkR2_apply_one, mul_one] at h1
      norm_num at h1
    | G d' =>
      have h1 := congrArg (fun f => (f 0) 1) hij
      simp only [phiSym, map_zero, zero_add, tauSym, mkR2_apply_one] at h1
      have hd : (d.val : ℝ) = (d'.val : ℝ) := mul_left_cancel₀ (by norm_num : (64 : ℝ)⁻¹ ≠ 0) h1
      exact congrArg Sym.G (Fin.ext (by exact_mod_cast hd))

/-! ### Coding Map `π^{(s)}` and Attractor `F^{(s)}` -/

noncomputable def wordPrefix (ω : ℕ → Sym) (L : ℕ) : List Sym :=
  List.ofFn (fun j : Fin L => ω j)

noncomputable def typePrefix (ω : ℕ → Sym) (L : ℕ) : List SymType :=
  (wordPrefix ω L).map symType

lemma wordPrefix_zero (ω : ℕ → Sym) : wordPrefix ω 0 = [] := rfl

lemma wordPrefix_succ (ω : ℕ → Sym) (L : ℕ) :
    wordPrefix ω (L + 1) = ω 0 :: wordPrefix (fun k => ω (k + 1)) L := by
  unfold wordPrefix
  rw [List.ofFn_succ]
  rfl

lemma typePrefix_length (ω : ℕ → Sym) (L : ℕ) : (typePrefix ω L).length = L := by
  simp [typePrefix, wordPrefix]

noncomputable def aPrefix (ω : ℕ → Sym) (j : ℕ) : R2 →L[ℝ] R2 :=
  aWord (typePrefix ω j)

lemma aPrefix_zero (ω : ℕ → Sym) : aPrefix ω 0 = ContinuousLinearMap.id ℝ R2 := rfl

lemma aPrefix_succ (ω : ℕ → Sym) (j : ℕ) :
    aPrefix ω (j + 1) = (aTypeCLM (symType (ω 0))).comp (aPrefix (fun k => ω (k + 1)) j) := by
  simp [aPrefix, typePrefix, wordPrefix_succ, aWord]

lemma norm_aPrefix_le (ω : ℕ → Sym) (j : ℕ) (v : R2) :
    ‖aPrefix ω j v‖ ≤ (1 / 2 : ℝ) ^ j * ‖v‖ := by
  have h := norm_aWord_le (typePrefix ω j) v
  rwa [typePrefix_length] at h

lemma aPrefix_e1 (ω : ℕ → Sym) (j : ℕ) :
    aPrefix ω j (mkR2 1 0) = (((64 : ℝ) ^ (-(4 : ℤ))) ^ j) • mkR2 1 0 := by
  have h := aWord_e1 (typePrefix ω j)
  rwa [typePrefix_length] at h

lemma summable_norm_codingTerm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) :
    Summable (fun j : ℕ => ‖aPrefix ω j (tauSym s (ω j))‖) := by
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right 3)
  calc ‖aPrefix ω j (tauSym s (ω j))‖
      ≤ (1 / 2 : ℝ) ^ j * ‖tauSym s (ω j)‖ := norm_aPrefix_le ω j _
    _ ≤ (1 / 2 : ℝ) ^ j * 3 := by gcongr; exact norm_tauSym_le hs0 hs1 (ω j)

lemma summable_codingTerm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) :
    Summable (fun j : ℕ => aPrefix ω j (tauSym s (ω j))) :=
  (summable_norm_codingTerm hs0 hs1 ω).of_norm

noncomputable def codingMap (s : ℝ) (ω : ℕ → Sym) : R2 :=
  ∑' j : ℕ, aPrefix ω j (tauSym s (ω j))

noncomputable def attractor (s : ℝ) : Set R2 :=
  Set.range (codingMap s)

lemma applyWord_zero_eq_sum (s : ℝ) (ω : ℕ → Sym) (L : ℕ) :
    applyWord s (wordPrefix ω L) 0 =
      ∑ j ∈ Finset.range L, aPrefix ω j (tauSym s (ω j)) := by
  induction L generalizing ω with
  | zero => simp [wordPrefix_zero, applyWord]
  | succ L ih =>
    rw [wordPrefix_succ, applyWord, ih (fun k => ω (k + 1)), phiSym,
        Finset.sum_range_succ']
    simp only [aPrefix_zero, ContinuousLinearMap.id_apply, aPrefix_succ,
      ContinuousLinearMap.comp_apply, map_sum, add_comm]

lemma codingMap_succ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) :
    codingMap s ω = phiSym s (ω 0) (codingMap s (fun k => ω (k + 1))) := by
  unfold codingMap
  have hsum := summable_codingTerm hs0 hs1 ω
  rw [hsum.tsum_eq_zero_add]
  simp only [aPrefix_zero, ContinuousLinearMap.id_apply, phiSym, add_comm (tauSym s (ω 0))]
  congr 1
  have hsum' := summable_codingTerm hs0 hs1 (fun k => ω (k + 1))
  have hmap : HasSum (fun j : ℕ => aTypeCLM (symType (ω 0))
      (aPrefix (fun k => ω (k + 1)) j (tauSym s (ω (j + 1)))))
      (aTypeCLM (symType (ω 0)) (∑' j : ℕ, aPrefix (fun k => ω (k + 1)) j (tauSym s (ω (j + 1))))) :=
    hsum'.hasSum.map (aTypeCLM (symType (ω 0))).toAddMonoidHom (aTypeCLM (symType (ω 0))).continuous
  have heq : (fun j : ℕ => aPrefix ω (j + 1) (tauSym s (ω (j + 1)))) =
      (fun j : ℕ => aTypeCLM (symType (ω 0))
        (aPrefix (fun k => ω (k + 1)) j (tauSym s (ω (j + 1))))) := by
    ext j
    simp [aPrefix_succ]
  rw [heq]
  exact hmap.tsum_eq

lemma codingMap_eq_applyWord {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) (L : ℕ) :
    codingMap s ω = applyWord s (wordPrefix ω L) (codingMap s (fun k => ω (k + L))) := by
  induction L generalizing ω with
  | zero => simp [wordPrefix_zero, applyWord]
  | succ L ih =>
    rw [wordPrefix_succ, applyWord, codingMap_succ hs0 hs1 ω]
    congr 1
    rw [ih (fun k => ω (k + 1))]
    have hshift : (fun k => ω (k + L + 1)) = (fun k => ω (k + (L + 1))) := by
      ext k; simp [Nat.add_assoc]
    rw [hshift]

lemma continuous_codingMap {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Continuous (codingMap s) := by
  rw [Metric.continuous_iff']
  intro ω ε hε
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 12 * (1 / 2 : ℝ) ^ L < ε := by
    have htend : Filter.Tendsto (fun L : ℕ => 12 * (1 / 2 : ℝ) ^ L) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 12
    exact (htend.eventually (gt_mem_nhds hε)).exists
  let U : Set (ℕ → Sym) := { ω' | ∀ j < L, ω' j = ω j }
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ j ∈ Finset.range L, { ω' : ℕ → Sym | ω' j = ω j } := by
      ext ω'; simp [U]
    rw [hEq]
    refine isOpen_biInter_finset fun j _ => ?_
    exact (isOpen_discrete ({ω j} : Set Sym)).preimage
      (continuous_apply j : Continuous (fun ω' : ℕ → Sym => ω' j))
  have hωU : ω ∈ U := fun _ _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hωU) ?_
  intro ω' hω'
  change dist (codingMap s ω') (codingMap s ω) < ε
  have hpref : wordPrefix ω' L = wordPrefix ω L := by
    unfold wordPrefix
    refine List.ofFn_inj.mpr ?_
    ext j
    exact hω' j.val j.isLt
  have htail_bound : ∀ η : ℕ → Sym, ‖codingMap s η‖ ≤ 6 := by
    intro η
    have h1 := norm_tsum_le_tsum_norm (summable_norm_codingTerm hs0 hs1 η)
    have h2 : ∑' j : ℕ, ‖aPrefix η j (tauSym s (η j))‖ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * 3 := by
      refine (summable_norm_codingTerm hs0 hs1 η).tsum_le_tsum (fun j => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_right 3)
      calc ‖aPrefix η j (tauSym s (η j))‖
          ≤ (1 / 2 : ℝ) ^ j * ‖tauSym s (η j)‖ := norm_aPrefix_le η j _
        _ ≤ (1 / 2 : ℝ) ^ j * 3 := by gcongr; exact norm_tauSym_le hs0 hs1 (η j)
    have h3 : ∑' j : ℕ, (1 / 2 : ℝ) ^ j * 3 = 6 := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    unfold codingMap
    linarith
  rw [codingMap_eq_applyWord hs0 hs1 ω' L, codingMap_eq_applyWord hs0 hs1 ω L, hpref,
      applyWord_eq_add s (wordPrefix ω L) (codingMap s (fun k => ω' (k + L))),
      applyWord_eq_add s (wordPrefix ω L) (codingMap s (fun k => ω (k + L))),
      dist_add_right, dist_eq_norm, ← map_sub]
  have hlen : ((wordPrefix ω L).map symType).length = L := typePrefix_length ω L
  calc ‖aWord ((wordPrefix ω L).map symType)
        (codingMap s (fun k => ω' (k + L)) - codingMap s (fun k => ω (k + L)))‖
      ≤ (1 / 2 : ℝ) ^ ((wordPrefix ω L).map symType).length *
        ‖codingMap s (fun k => ω' (k + L)) - codingMap s (fun k => ω (k + L))‖ :=
        norm_aWord_le _ _
    _ = (1 / 2 : ℝ) ^ L * ‖codingMap s (fun k => ω' (k + L)) - codingMap s (fun k => ω (k + L))‖ := by
        rw [hlen]
    _ ≤ (1 / 2 : ℝ) ^ L * (‖codingMap s (fun k => ω' (k + L))‖ + ‖codingMap s (fun k => ω (k + L))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / 2 : ℝ) ^ L * (6 + 6) := by
        gcongr; exact htail_bound _; exact htail_bound _
    _ = 12 * (1 / 2 : ℝ) ^ L := by ring
    _ < ε := hL

lemma attractor_self_similar {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    attractor s = ⋃ i : Sym, phiSym s i '' attractor s := by
  ext p
  constructor
  · rintro ⟨ω, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨ω 0, codingMap s (fun k => ω (k + 1)), ⟨fun k => ω (k + 1), rfl⟩,
      (codingMap_succ hs0 hs1 ω).symm⟩
  · simp only [Set.mem_iUnion, Set.mem_image]
    rintro ⟨i, q, ⟨ω, rfl⟩, rfl⟩
    let ω' : ℕ → Sym := fun k => match k with | 0 => i | k + 1 => ω k
    refine ⟨ω', ?_⟩
    rw [codingMap_succ hs0 hs1 ω']

lemma applyWord_mem_attractor {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (w : List Sym) {p : R2} (hp : p ∈ attractor s) :
    applyWord s w p ∈ attractor s := by
  induction w with
  | nil => exact hp
  | cons i w ih =>
    rw [applyWord, attractor_self_similar hs0 hs1]
    exact Set.mem_iUnion.mpr ⟨i, applyWord s w p, ih, rfl⟩

lemma attractor_isSelfAffine_tVal : IsSelfAffineSet (attractor tVal) := by
  have ht0 : 0 ≤ tVal := tVal_pos.le
  have ht1 : tVal ≤ 1 := by linarith [tVal_lt_one_seventh]
  refine ⟨Set.range_nonempty _, isCompact_range (continuous_codingMap ht0 ht1), ?_⟩
  let e : Fin (64 ^ 8 + 64) ≃ Sym := (Fintype.equivFinOfCardEq card_sym).symm
  refine ⟨64 ^ 8 + 64, by positivity, fun k => phiSym tVal (e k), ?_, ?_, ?_⟩
  · exact phiSym_tVal_injective.comp e.injective
  · intro k; exact phiSym_isContraction tVal (e k)
  · conv_lhs => rw [attractor_self_similar ht0 ht1]
    ext p
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ => ⟨e k, hk⟩⟩

/-! ### Lemma 1(2): Invariant Box `[0, 2] × [0, 1]` -/

lemma phiSym_maps_box {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Sym) {p : R2}
    (hx0 : 0 ≤ p 0) (hx1 : p 0 ≤ 2) (hy0 : 0 ≤ p 1) (hy1 : p 1 ≤ 1) :
    0 ≤ phiSym s i p 0 ∧ phiSym s i p 0 ≤ 2 ∧
    0 ≤ phiSym s i p 1 ∧ phiSym s i p 1 ≤ 1 := by
  cases i with
  | F a b =>
    have ha : (a.val : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) - 1 := by
      have : a.val + 1 ≤ 64 ^ 4 := a.isLt
      have : (a.val : ℝ) + 1 ≤ (64 : ℝ) ^ (4 : ℕ) := by exact_mod_cast this
      linarith
    have hb : (b.val : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) - 1 := by
      have : b.val + 1 ≤ 64 ^ 4 := b.isLt
      have : (b.val : ℝ) + 1 ≤ (64 : ℝ) ^ (4 : ℕ) := by exact_mod_cast this
      linarith
    simp only [phiSym, PiLp.add_apply, symType, aTypeCLM_apply, aTypeEquiv, aF_equiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_zero, mkR2_apply_one,
      add_zero]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · have h1 : p 0 + ((a.val : ℝ) + s * (b.val : ℝ)) ≤ 2 * (64 : ℝ) ^ (4 : ℕ) := by nlinarith
      have hpos : (0 : ℝ) < (64 : ℝ) ^ (-(4 : ℤ)) := by norm_num
      have hmul : (64 : ℝ) ^ (-(4 : ℤ)) * (2 * (64 : ℝ) ^ (4 : ℕ)) = 2 := by norm_num
      nlinarith
    · have : (64 : ℝ) ^ (-(8 : ℤ)) ≤ 1 := by norm_num
      nlinarith
  | G d =>
    have hd : (d.val : ℝ) ≤ 63 := by
      have : d.val + 1 ≤ 64 := d.isLt
      have : (d.val : ℝ) + 1 ≤ 64 := by exact_mod_cast this
      linarith
    simp only [phiSym, PiLp.add_apply, symType, aTypeCLM_apply, aTypeEquiv, aG_equiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_zero, mkR2_apply_one]
    have hcoeff : (0 : ℝ) ≤ (64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ)) := by norm_num
    refine ⟨by nlinarith, ?_, by positivity, ?_⟩
    · have h1 : (64 : ℝ) ^ (-(4 : ℤ)) * 2 + ((64 : ℝ)⁻¹ - (64 : ℝ) ^ (-(4 : ℤ))) * 1 +
          (64 : ℝ)⁻¹ * 63 ≤ 2 := by norm_num
      nlinarith
    · have h1 : (64 : ℝ)⁻¹ * 1 + (64 : ℝ)⁻¹ * 63 = 1 := by norm_num
      nlinarith

lemma applyWord_zero_mem_box {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (w : List Sym) :
    0 ≤ applyWord s w 0 0 ∧ applyWord s w 0 0 ≤ 2 ∧
    0 ≤ applyWord s w 0 1 ∧ applyWord s w 0 1 ≤ 1 := by
  induction w with
  | nil => simp [applyWord]
  | cons i w ih =>
    exact phiSym_maps_box hs0 hs1 i ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

lemma codingMap_mem_box {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) :
    0 ≤ codingMap s ω 0 ∧ codingMap s ω 0 ≤ 2 ∧
    0 ≤ codingMap s ω 1 ∧ codingMap s ω 1 ≤ 1 := by
  have htend : Filter.Tendsto (fun L : ℕ => applyWord s (wordPrefix ω L) 0) Filter.atTop
      (nhds (codingMap s ω)) := by
    simp_rw [applyWord_zero_eq_sum]
    exact (summable_codingTerm hs0 hs1 ω).hasSum.tendsto_sum_nat
  have htend0 : Filter.Tendsto (fun L : ℕ => applyWord s (wordPrefix ω L) 0 0) Filter.atTop
      (nhds (codingMap s ω 0)) :=
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.tendsto _).comp htend
  have htend1 : Filter.Tendsto (fun L : ℕ => applyWord s (wordPrefix ω L) 0 1) Filter.atTop
      (nhds (codingMap s ω 1)) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.tendsto _).comp htend
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ge_of_tendsto htend0 (Filter.Eventually.of_forall fun L => (applyWord_zero_mem_box hs0 hs1 _).1)
  · exact le_of_tendsto htend0 (Filter.Eventually.of_forall fun L => (applyWord_zero_mem_box hs0 hs1 _).2.1)
  · exact ge_of_tendsto htend1 (Filter.Eventually.of_forall fun L => (applyWord_zero_mem_box hs0 hs1 _).2.2.1)
  · exact le_of_tendsto htend1 (Filter.Eventually.of_forall fun L => (applyWord_zero_mem_box hs0 hs1 _).2.2.2)

lemma norm_codingMap_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : ℕ → Sym) :
    ‖codingMap s ω‖ ≤ 3 := by
  have ⟨hx0, hx1, hy0, hy1⟩ := codingMap_mem_box hs0 hs1 ω
  have hsq : ‖codingMap s ω‖ ^ 2 ≤ 3 ^ 2 := by
    rw [norm_sq_r2]; nlinarith
  nlinarith [norm_nonneg (codingMap s ω)]

/-! ### Lemma 1(3): Invariant Diagonal Segment `I₀ ⊆ F^{(s)}` -/

lemma phiSym_G_diag (s : ℝ) (d : Fin M_val) (z : ℝ) :
    phiSym s (Sym.G d) (mkR2 z z) =
      mkR2 ((64 : ℝ)⁻¹ * (z + (d.val : ℝ))) ((64 : ℝ)⁻¹ * (z + (d.val : ℝ))) := by
  apply r2_ext <;>
    simp [phiSym, symType, aTypeCLM_apply, aTypeEquiv, aG_equiv, tauSym] <;> ring

noncomputable def base64State (z : ℝ) : ℕ → ℝ
  | 0 => z
  | k + 1 =>
    let x := base64State z k
    let d := min 63 (Nat.floor (64 * x))
    64 * x - (d : ℝ)

noncomputable def base64Digit (z : ℝ) (k : ℕ) : Fin M_val :=
  ⟨min 63 (Nat.floor (64 * base64State z k)), by unfold M_val; omega⟩

lemma base64State_mem {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    0 ≤ base64State z k ∧ base64State z k ≤ 1 := by
  induction k with
  | zero => exact ⟨hz0, hz1⟩
  | succ k ih =>
    simp only [base64State]
    set x := base64State z k
    set d := min 63 (Nat.floor (64 * x))
    have hfl_le : (Nat.floor (64 * x) : ℝ) ≤ 64 * x := Nat.floor_le (by linarith [ih.1])
    have hlt_fl : 64 * x < (Nat.floor (64 * x) : ℝ) + 1 := Nat.lt_floor_add_one (64 * x)
    constructor
    · have : (d : ℝ) ≤ (Nat.floor (64 * x) : ℝ) := by exact_mod_cast min_le_right 63 _
      linarith
    · by_cases h63 : Nat.floor (64 * x) ≤ 63
      · have hd : d = Nat.floor (64 * x) := min_eq_right h63
        rw [hd]; linarith
      · have hd : d = 63 := min_eq_left (by omega)
        rw [hd]; norm_num; linarith [ih.2]

lemma base64State_succ (z : ℝ) (k : ℕ) :
    base64State z (k + 1) =
      64 * base64State z k - ((min 63 (Nat.floor (64 * base64State z k)) : ℕ) : ℝ) := rfl

lemma applyWord_base64_diag (s : ℝ) (z : ℝ) (L : ℕ) :
    applyWord s (wordPrefix (fun k => Sym.G (base64Digit z k)) L)
      (mkR2 (base64State z L) (base64State z L)) = mkR2 z z := by
  induction L generalizing z with
  | zero => simp [wordPrefix_zero, applyWord, base64State]
  | succ L ih =>
    rw [wordPrefix_succ, applyWord]
    have hstate : ∀ k : ℕ, base64State (base64State z 1) k = base64State z (k + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [base64State_succ (base64State z 1) k, base64State_succ z (k + 1), hk]
    have hdig : (fun k => Sym.G (base64Digit z (k + 1))) =
        (fun k => Sym.G (base64Digit (base64State z 1) k)) := by
      ext k
      simp only [base64Digit, hstate]
    rw [hdig, ← hstate L, ih (base64State z 1), phiSym_G_diag]
    have hstep : (64 : ℝ)⁻¹ * (base64State z 1 + ((base64Digit z 0).val : ℝ)) = z := by
      simp only [base64State, base64Digit]
      ring
    rw [hstep]

lemma diag_mem_attractor {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    mkR2 z z ∈ attractor s := by
  let ω : ℕ → Sym := fun k => Sym.G (base64Digit z k)
  refine ⟨ω, ?_⟩
  have htend1 : Filter.Tendsto (fun L : ℕ => applyWord s (wordPrefix ω L) 0) Filter.atTop
      (nhds (codingMap s ω)) := by
    simp_rw [applyWord_zero_eq_sum]
    exact (summable_codingTerm hs0 hs1 ω).hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun L : ℕ => applyWord s (wordPrefix ω L) 0) Filter.atTop
      (nhds (mkR2 z z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (1 / 2 : ℝ) ^ N < ε := by
      have ht : Filter.Tendsto (fun L : ℕ => 2 * (1 / 2 : ℝ) ^ L) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      exact (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun L hL => ?_⟩
    have hdiag : applyWord s (wordPrefix ω L) (mkR2 (base64State z L) (base64State z L)) = mkR2 z z :=
      applyWord_base64_diag s z L
    rw [← hdiag, applyWord_eq_add s (wordPrefix ω L) (mkR2 (base64State z L) (base64State z L)),
        dist_comm, dist_eq_norm, add_sub_cancel_right]
    have hlen : ((wordPrefix ω L).map symType).length = L := typePrefix_length ω L
    have hst := base64State_mem hz0 hz1 L
    have hnorm_st : ‖mkR2 (base64State z L) (base64State z L)‖ ≤ 2 := by
      have hsq : ‖mkR2 (base64State z L) (base64State z L)‖ ^ 2 ≤ 2 ^ 2 := by
        rw [norm_sq_r2, mkR2_apply_zero, mkR2_apply_one]; nlinarith [hst.1, hst.2]
      nlinarith [norm_nonneg (mkR2 (base64State z L) (base64State z L))]
    calc ‖aWord ((wordPrefix ω L).map symType) (mkR2 (base64State z L) (base64State z L))‖
        ≤ (1 / 2 : ℝ) ^ ((wordPrefix ω L).map symType).length *
          ‖mkR2 (base64State z L) (base64State z L)‖ := norm_aWord_le _ _
      _ = (1 / 2 : ℝ) ^ L * ‖mkR2 (base64State z L) (base64State z L)‖ := by rw [hlen]
      _ ≤ (1 / 2 : ℝ) ^ L * 2 := by gcongr
      _ = 2 * (1 / 2 : ℝ) ^ L := by ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) hL)
            (by norm_num)
      _ < ε := hN
  exact tendsto_nhds_unique htend1 htend2

/-! ### Lemma 1(4): Uniform `s`-Lipschitzness -/

lemma tauSym_sub_eq (s u : ℝ) (i : Sym) :
    ∃ b : ℕ, b < Ma_val ∧
      tauSym s i - tauSym u i = ((s - u) * ((64 : ℝ) ^ (-(4 : ℤ))) * (b : ℝ)) • mkR2 1 0 := by
  cases i with
  | F a b =>
    refine ⟨b.val, b.isLt, ?_⟩
    apply r2_ext <;> simp [tauSym] <;> ring
  | G d =>
    refine ⟨0, by positivity, ?_⟩
    apply r2_ext <;> simp [tauSym]

lemma dist_codingMap_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ω : ℕ → Sym) :
    dist (codingMap s ω) (codingMap u ω) ≤ |s - u| := by
  rw [dist_eq_norm]
  unfold codingMap
  have hsum_s := summable_codingTerm hs0 hs1 ω
  have hsum_u := summable_codingTerm hu0 hu1 ω
  rw [← hsum_s.tsum_sub hsum_u]
  have hterm : ∀ j : ℕ, ‖aPrefix ω j (tauSym s (ω j)) - aPrefix ω j (tauSym u (ω j))‖ ≤
      |s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) * (((64 : ℝ) ^ (-(4 : ℤ))) ^ (j + 1)) := by
    intro j
    rw [← map_sub]
    rcases tauSym_sub_eq s u (ω j) with ⟨b, hb, hsub⟩
    rw [hsub, map_smul, aPrefix_e1, smul_smul, norm_smul]
    have he1 : ‖mkR2 1 0‖ = 1 := by
      have hsq : ‖mkR2 1 0‖ ^ 2 = 1 := by rw [norm_sq_r2]; norm_num
      nlinarith [norm_nonneg (mkR2 1 0)]
    rw [he1, mul_one, Real.norm_eq_abs]
    simp only [abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ (-(4 : ℤ))),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((64 : ℝ) ^ (-(4 : ℤ))) ^ j)]
    have hb_le : (b : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) - 1 := by
      have : b + 1 ≤ 64 ^ 4 := hb
      have : (b : ℝ) + 1 ≤ (64 : ℝ) ^ (4 : ℕ) := by exact_mod_cast this
      linarith
    have hpow : ((64 : ℝ) ^ (-(4 : ℤ))) ^ (j + 1) =
        (64 : ℝ) ^ (-(4 : ℤ)) * ((64 : ℝ) ^ (-(4 : ℤ))) ^ j := pow_succ' _ _
    rw [hpow]
    have hnonneg : 0 ≤ |s - u| * ((64 : ℝ) ^ (-(4 : ℤ)) * ((64 : ℝ) ^ (-(4 : ℤ))) ^ j) := by
      positivity
    nlinarith
  have hgeom : Summable (fun j : ℕ => |s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) *
      (((64 : ℝ) ^ (-(4 : ℤ))) ^ (j + 1))) := by
    have h1 : Summable (fun j : ℕ => ((64 : ℝ) ^ (-(4 : ℤ))) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun j : ℕ => |s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) *
        (((64 : ℝ) ^ (-(4 : ℤ))) ^ (j + 1))) =
        (fun j : ℕ => (|s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) * (64 : ℝ) ^ (-(4 : ℤ))) *
          ((64 : ℝ) ^ (-(4 : ℤ))) ^ j) := by
      ext j; rw [pow_succ']; ring
    rw [h2]
    exact h1.mul_left _
  have hsum_norm : Summable (fun j : ℕ => ‖aPrefix ω j (tauSym s (ω j)) - aPrefix ω j (tauSym u (ω j))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  calc ‖∑' j : ℕ, (aPrefix ω j (tauSym s (ω j)) - aPrefix ω j (tauSym u (ω j)))‖
      ≤ ∑' j : ℕ, ‖aPrefix ω j (tauSym s (ω j)) - aPrefix ω j (tauSym u (ω j))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, |s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) * (((64 : ℝ) ^ (-(4 : ℤ))) ^ (j + 1)) :=
        hsum_norm.tsum_le_tsum hterm hgeom
    _ = (|s - u| * ((64 : ℝ) ^ (4 : ℕ) - 1) * (64 : ℝ) ^ (-(4 : ℤ))) *
        ∑' j : ℕ, ((64 : ℝ) ^ (-(4 : ℤ))) ^ j := by
        rw [← tsum_mul_left]
        congr 1; ext j; rw [pow_succ']; ring
    _ = |s - u| := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
        ring

end Banaji2612

end
