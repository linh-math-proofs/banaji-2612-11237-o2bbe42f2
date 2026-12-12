module

public import IFS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace Banaji2612

/-! ### Helper: Finite Cover of the Invariant Box `[0, 2] × [0, 1]` -/

lemma exists_finite_cover_attractor {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset R2, ∀ y, y ∈ attractor s → ∃ c, c ∈ S ∧ y ∈ Metric.ball c r := by
  classical
  let m : ℕ := Nat.floor (4 / r)
  let S : Finset R2 :=
    ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).image
      (fun ab : ℕ × ℕ => mkR2 ((ab.1 : ℝ) * (r / 2)) ((ab.2 : ℝ) * (r / 2)))
  refine ⟨S, ?_⟩
  rintro p ⟨ω, rfl⟩
  have ⟨hx0, hx1, hy0, hy1⟩ := codingMap_mem_box hs0 hs1 ω
  let a : ℕ := Nat.floor (codingMap s ω 0 / (r / 2))
  let b : ℕ := Nat.floor (codingMap s ω 1 / (r / 2))
  have ha_le : a ≤ m := by
    refine Nat.floor_mono ?_
    have : codingMap s ω 0 / (r / 2) = 2 * codingMap s ω 0 / r := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hb_le : b ≤ m := by
    refine Nat.floor_mono ?_
    have : codingMap s ω 1 / (r / 2) = 2 * codingMap s ω 1 / r := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hmem : mkR2 ((a : ℝ) * (r / 2)) ((b : ℝ) * (r / 2)) ∈ S :=
    Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le),
                              Finset.mem_range.mpr (Nat.lt_succ_of_le hb_le)⟩, rfl⟩
  refine ⟨mkR2 ((a : ℝ) * (r / 2)) ((b : ℝ) * (r / 2)), hmem, ?_⟩
  rw [Metric.mem_ball]
  have ha1 : (a : ℝ) * (r / 2) ≤ codingMap s ω 0 :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < r / 2)).mp (Nat.floor_le (div_nonneg hx0 (by linarith)))
  have ha2 : codingMap s ω 0 < ((a : ℝ) + 1) * (r / 2) :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < r / 2)).mp (Nat.lt_floor_add_one _)
  have hb1 : (b : ℝ) * (r / 2) ≤ codingMap s ω 1 :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < r / 2)).mp (Nat.floor_le (div_nonneg hy0 (by linarith)))
  have hb2 : codingMap s ω 1 < ((b : ℝ) + 1) * (r / 2) :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < r / 2)).mp (Nat.lt_floor_add_one _)
  refine dist_mkR2_lt hr ?_
  rw [mkR2_apply_zero, mkR2_apply_one]
  have hda0 : 0 ≤ codingMap s ω 0 - (a : ℝ) * (r / 2) := by linarith
  have hda1 : codingMap s ω 0 - (a : ℝ) * (r / 2) < r / 2 := by linarith
  have hdb0 : 0 ≤ codingMap s ω 1 - (b : ℝ) * (r / 2) := by linarith
  have hdb1 : codingMap s ω 1 - (b : ℝ) * (r / 2) < r / 2 := by linarith
  nlinarith

/-! ### Step 1: Coprimality and Exact Residue Covering by `k`-fold `F`-Compositions -/

lemma pNat_mod_64 (n : ℕ) (hn : 1 ≤ n) : pNat n % 64 = 1 := by
  unfold pNat
  have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_succ, Nat.sub_add_cancel hn, Nat.sub_self, mul_zero, pow_zero]
  have hdvd : 64 ∣ ∑ j ∈ Finset.range (n - 1), 64 ^ (4 * (n.factorial - (j + 1).factorial)) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have h2 : 2 ≤ n := by omega
    have hfac_lt : (j + 1).factorial < n.factorial := by
      have hle : (j + 1).factorial ≤ (n - 1).factorial := Nat.factorial_le (by omega)
      have hstep : n.factorial = n * (n - 1).factorial := by
        conv_lhs => rw [hsplit]
        rw [Nat.factorial_succ, Nat.sub_add_cancel hn]
      have hpos : 0 < (n - 1).factorial := Nat.factorial_pos _
      nlinarith
    have hexp : 1 ≤ 4 * (n.factorial - (j + 1).factorial) := by omega
    exact dvd_pow_self 64 (by omega : 4 * (n.factorial - (j + 1).factorial) ≠ 0)
  rcases hdvd with ⟨k, hk⟩
  rw [hk]
  omega

lemma pNat_coprime_qNat (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (pNat n) (qNat n) := by
  unfold qNat
  have h64 : Nat.Coprime (pNat n) 64 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, pNat_mod_64 n hn]
    norm_num
  exact h64.pow_right _

def fWordOfNat : ℕ → ℕ → ℕ → List Sym
  | 0, _, _ => []
  | k + 1, Na, Nb =>
    let B := Ma_val
    let Bk := B ^ k
    Sym.F ⟨(Na / Bk) % B, Nat.mod_lt _ (by unfold B Ma_val; positivity)⟩
          ⟨(Nb / Bk) % B, Nat.mod_lt _ (by unfold B Ma_val; positivity)⟩ ::
      fWordOfNat k (Na % Bk) (Nb % Bk)

lemma applyWord_fWordOfNat (s : ℝ) (k Na Nb : ℕ)
    (hNa : Na < Ma_val ^ k) (hNb : Nb < Ma_val ^ k) (x y : ℝ) :
    applyWord s (fWordOfNat k Na Nb) (mkR2 x y) =
      mkR2 (((64 : ℝ) ^ (4 * k))⁻¹ * (x + (Na : ℝ) + s * (Nb : ℝ)))
           (((64 : ℝ) ^ (8 * k))⁻¹ * y) := by
  induction k generalizing Na Nb with
  | zero =>
    simp only [pow_zero] at hNa hNb
    have hNa0 : Na = 0 := by omega
    have hNb0 : Nb = 0 := by omega
    subst hNa0 hNb0
    simp [fWordOfNat, applyWord]
  | succ k ih =>
    simp only [fWordOfNat, applyWord]
    have hBk_pos : 0 < Ma_val ^ k := by unfold Ma_val; positivity
    have hNa_div : Na / Ma_val ^ k < Ma_val := by
      rw [Nat.div_lt_iff_lt_mul hBk_pos]
      simpa [pow_succ'] using hNa
    have hNb_div : Nb / Ma_val ^ k < Ma_val := by
      rw [Nat.div_lt_iff_lt_mul hBk_pos]
      simpa [pow_succ'] using hNb
    have hNa_mod : Na % Ma_val ^ k < Ma_val ^ k := Nat.mod_lt _ hBk_pos
    have hNb_mod : Nb % Ma_val ^ k < Ma_val ^ k := Nat.mod_lt _ hBk_pos
    rw [ih (Na % Ma_val ^ k) (Nb % Ma_val ^ k) hNa_mod hNb_mod]
    have hMa_pow : ((Ma_val : ℝ) ^ k) = (64 : ℝ) ^ (4 * k) := by
      have : (Ma_val : ℝ) = (64 : ℝ) ^ (4 : ℕ) := by unfold Ma_val; norm_num
      rw [this, ← pow_mul]
    have hNa_eq : (Na : ℝ) = ((Na / Ma_val ^ k : ℕ) : ℝ) * (64 : ℝ) ^ (4 * k) +
        ((Na % Ma_val ^ k : ℕ) : ℝ) := by
      have hdiv : (Na / Ma_val ^ k) * Ma_val ^ k + Na % Ma_val ^ k = Na := by
        rw [mul_comm]; exact Nat.div_add_mod Na (Ma_val ^ k)
      have hcast : (((Na / Ma_val ^ k) * Ma_val ^ k + Na % Ma_val ^ k : ℕ) : ℝ) = (Na : ℝ) :=
        congrArg Nat.cast hdiv
      rw [← hcast]
      push_cast
      rw [← pow_mul (64 : ℝ) 4 k]
    have hNb_eq : (Nb : ℝ) = ((Nb / Ma_val ^ k : ℕ) : ℝ) * (64 : ℝ) ^ (4 * k) +
        ((Nb % Ma_val ^ k : ℕ) : ℝ) := by
      have hdiv : (Nb / Ma_val ^ k) * Ma_val ^ k + Nb % Ma_val ^ k = Nb := by
        rw [mul_comm]; exact Nat.div_add_mod Nb (Ma_val ^ k)
      have hcast : (((Nb / Ma_val ^ k) * Ma_val ^ k + Nb % Ma_val ^ k : ℕ) : ℝ) = (Nb : ℝ) :=
        congrArg Nat.cast hdiv
      rw [← hcast]
      push_cast
      rw [← pow_mul (64 : ℝ) 4 k]
    have ha_mod : (Na / Ma_val ^ k) % Ma_val = Na / Ma_val ^ k := Nat.mod_eq_of_lt hNa_div
    have hb_mod : (Nb / Ma_val ^ k) % Ma_val = Nb / Ma_val ^ k := Nat.mod_eq_of_lt hNb_div
    apply r2_ext
    · simp only [phiSym, PiLp.add_apply, symType, aTypeCLM_apply, aTypeEquiv, aF_equiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_zero,
        ha_mod, hb_mod]
      rw [hNa_eq, hNb_eq]
      have hpow4 : (64 : ℝ) ^ (4 * (k + 1)) = (64 : ℝ) ^ (4 : ℕ) * (64 : ℝ) ^ (4 * k) := by
        rw [← pow_add]; congr 1; omega
      have hz4 : (64 : ℝ) ^ (-(4 : ℤ)) = ((64 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
      rw [hpow4, hz4, mul_inv]
      have hne1 : (64 : ℝ) ^ (4 : ℕ) ≠ 0 := by positivity
      have hne2 : (64 : ℝ) ^ (4 * k) ≠ 0 := by positivity
      field_simp
      ring
    · simp only [phiSym, PiLp.add_apply, symType, aTypeCLM_apply, aTypeEquiv, aF_equiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tauSym, mkR2_apply_one, add_zero]
      have hpow8 : (64 : ℝ) ^ (8 * (k + 1)) = (64 : ℝ) ^ (8 : ℕ) * (64 : ℝ) ^ (8 * k) := by
        rw [← pow_add]; congr 1; omega
      have hz8 : (64 : ℝ) ^ (-(8 : ℤ)) = ((64 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
      rw [hpow8, hz8, mul_inv]
      ring

lemma exists_fWord_translation (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (hm_lo : pNat n * qNat n ≤ m) (hm_hi : m < qNat n ^ 2) :
    ∃ w : List Sym, ∀ x y : ℝ,
      applyWord (tTrunc n) w (mkR2 x y) =
        mkR2 ((qNat n : ℝ)⁻¹ * x + (m : ℝ) / ((qNat n : ℝ) ^ 2))
             (((qNat n : ℝ) ^ 2)⁻¹ * y) := by
  have hQ_pos : 0 < qNat n := qNat_pos n
  haveI : NeZero (qNat n) := ⟨hQ_pos.ne'⟩
  have hcop : Nat.Coprime (pNat n) (qNat n) := pNat_coprime_qNat n hn
  let u : (ZMod (qNat n))ˣ := ZMod.unitOfCoprime (pNat n) hcop
  let Nb : ℕ := ((u⁻¹ : (ZMod (qNat n))ˣ) * (m : ZMod (qNat n))).val
  have hNb_lt : Nb < qNat n := ZMod.val_lt _
  have hmod : (pNat n * Nb) % qNat n = m % qNat n := by
    have hz : ((pNat n * Nb : ℕ) : ZMod (qNat n)) = (m : ZMod (qNat n)) := by
      push_cast
      have hu : (pNat n : ZMod (qNat n)) = (u : ZMod (qNat n)) := (ZMod.coe_unitOfCoprime _ _).symm
      rw [hu]
      simp only [Nb, ZMod.natCast_zmod_val]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
  have hpNb_le : pNat n * Nb ≤ m := by
    calc pNat n * Nb ≤ pNat n * qNat n := Nat.mul_le_mul_left _ hNb_lt.le
      _ ≤ m := hm_lo
  have hdvd : qNat n ∣ (m - pNat n * Nb) := by
    have hmeq : m ≡ pNat n * Nb [MOD qNat n] := hmod.symm
    have hsub : (m - pNat n * Nb) % qNat n = 0 := by
      have h1 : m = (m - pNat n * Nb) + pNat n * Nb := (Nat.sub_add_cancel hpNb_le).symm
      have h2 : (m - pNat n * Nb + pNat n * Nb) % qNat n = (pNat n * Nb) % qNat n := by
        rw [← h1]; exact hmod.symm
      have h3 : ((m - pNat n * Nb) % qNat n + (pNat n * Nb) % qNat n) % qNat n =
          (pNat n * Nb) % qNat n := by
        rw [← Nat.add_mod]; exact h2
      have hlt1 : (m - pNat n * Nb) % qNat n < qNat n := Nat.mod_lt _ hQ_pos
      have hlt2 : (pNat n * Nb) % qNat n < qNat n := Nat.mod_lt _ hQ_pos
      by_contra hne
      have hpos : 0 < (m - pNat n * Nb) % qNat n := Nat.pos_of_ne_zero hne
      by_cases hsum : (m - pNat n * Nb) % qNat n + (pNat n * Nb) % qNat n < qNat n
      · rw [Nat.mod_eq_of_lt hsum] at h3; omega
      · have hmod_sub : ((m - pNat n * Nb) % qNat n + (pNat n * Nb) % qNat n) % qNat n =
            (m - pNat n * Nb) % qNat n + (pNat n * Nb) % qNat n - qNat n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub] at h3; omega
    exact Nat.dvd_of_mod_eq_zero hsub
  let Na : ℕ := (m - pNat n * Nb) / qNat n
  have hsum_eq : Na * qNat n + pNat n * Nb = m := by
    have hmul : Na * qNat n = m - pNat n * Nb := Nat.div_mul_cancel hdvd
    rw [hmul, Nat.sub_add_cancel hpNb_le]
  have hNa_lt : Na < qNat n := by
    have : Na * qNat n < qNat n * qNat n := by
      calc Na * qNat n ≤ m := by omega
        _ < qNat n ^ 2 := hm_hi
        _ = qNat n * qNat n := sq _
    exact Nat.lt_of_mul_lt_mul_right this
  have hQ_eq : qNat n = Ma_val ^ n.factorial := by
    unfold qNat Ma_val; rw [← pow_mul]
  refine ⟨fWordOfNat n.factorial Na Nb, fun x y => ?_⟩
  rw [applyWord_fWordOfNat (tTrunc n) n.factorial Na Nb (hQ_eq ▸ hNa_lt) (hQ_eq ▸ hNb_lt) x y]
  have hqR : (qNat n : ℝ) = (64 : ℝ) ^ (4 * n.factorial) := by unfold qNat; push_cast; rfl
  have hq2R : (qNat n : ℝ) ^ 2 = (64 : ℝ) ^ (8 * n.factorial) := by
    rw [hqR, ← pow_mul]; congr 1; omega
  rw [← hqR, ← hq2R, tTrunc_eq_div n]
  apply r2_ext
  · simp only [mkR2_apply_zero]
    have hQne : (qNat n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hm_real : (m : ℝ) = (Na : ℝ) * (qNat n : ℝ) + (pNat n : ℝ) * (Nb : ℝ) := by
      exact_mod_cast hsum_eq.symm
    rw [hm_real]
    field_simp
    ring
  · simp only [mkR2_apply_one]

/-! ### Step 2: Filling the Rectangle `R_n` to Accuracy `r_n = Q⁻³` -/

lemma qNat_ge_1000 {n : ℕ} (hn : 3 ≤ n) : 1000 ≤ qNat n := by
  unfold qNat
  have hfac : 6 ≤ n.factorial := by
    have : Nat.factorial 3 ≤ n.factorial := Nat.factorial_le hn
    norm_num [Nat.factorial] at this
    exact this
  calc 1000 ≤ 64 ^ 2 := by norm_num
    _ ≤ 64 ^ (4 * n.factorial) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma rect_approx_tTrunc {n : ℕ} (hn : 3 ≤ n) {x₀ y₀ : ℝ}
    (hx_lo : tTrunc n + (qNat n : ℝ)⁻¹ + ((qNat n : ℝ) ^ 2)⁻¹ ≤ x₀)
    (hx_hi : x₀ ≤ 1 - ((qNat n : ℝ) ^ 2)⁻¹)
    (hy_lo : 0 ≤ y₀)
    (hy_hi : y₀ ≤ ((qNat n : ℝ) ^ 2)⁻¹ - ((qNat n : ℝ) ^ 3)⁻¹) :
    ∃ p ∈ attractor (tTrunc n), dist p (mkR2 x₀ y₀) < ((qNat n : ℝ) ^ 3)⁻¹ := by
  set Q : ℝ := (qNat n : ℝ)
  have hQ_ge : (1000 : ℝ) ≤ Q := by
    show (1000 : ℝ) ≤ (qNat n : ℝ)
    exact_mod_cast qNat_ge_1000 hn
  have hQ_pos : 0 < Q := by linarith
  have hQne : Q ≠ 0 := hQ_pos.ne'
  set z : ℝ := Q ^ 2 * y₀
  have hz_lo : 0 ≤ z := by positivity
  have hz_hi : z ≤ 1 - Q⁻¹ := by
    have hmul : Q ^ 2 * y₀ ≤ Q ^ 2 * ((Q ^ 2)⁻¹ - (Q ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left hy_hi (by positivity)
    have hsimp : Q ^ 2 * ((Q ^ 2)⁻¹ - (Q ^ 3)⁻¹) = 1 - Q⁻¹ := by field_simp
    linarith
  set xstar : ℝ := x₀ - Q⁻¹ * z
  have hxstar_lo : tTrunc n + 2 * (Q ^ 2)⁻¹ ≤ xstar := by
    have h1 : Q⁻¹ * z ≤ Q⁻¹ * (1 - Q⁻¹) := mul_le_mul_of_nonneg_left hz_hi (by positivity)
    have h2 : Q⁻¹ * (1 - Q⁻¹) = Q⁻¹ - (Q ^ 2)⁻¹ := by field_simp
    linarith
  have hxstar_hi : xstar ≤ 1 - (Q ^ 2)⁻¹ := by
    have h1 : 0 ≤ Q⁻¹ * z := by positivity
    linarith
  have hxstar_nonneg : 0 ≤ xstar := by
    have ht0 := tTrunc_nonneg n
    have hinv : 0 ≤ (Q ^ 2)⁻¹ := by positivity
    linarith
  set m : ℕ := Nat.floor (Q ^ 2 * xstar)
  have hm_lo_nat : pNat n * qNat n ≤ m := by
    refine Nat.le_floor ?_
    have h1 : (pNat n * qNat n : ℝ) = Q ^ 2 * tTrunc n := by
      rw [tTrunc_eq_div n]
      change (pNat n : ℝ) * Q = Q ^ 2 * ((pNat n : ℝ) / Q)
      field_simp
    have h2 : Q ^ 2 * tTrunc n ≤ Q ^ 2 * xstar := by
      have hpos : 0 ≤ (Q ^ 2)⁻¹ := by positivity
      nlinarith
    push_cast at h1 ⊢
    linarith
  have hm_hi_nat : m < qNat n ^ 2 := by
    have h1 : (m : ℝ) ≤ Q ^ 2 * xstar := Nat.floor_le (by positivity)
    have h2 : Q ^ 2 * xstar ≤ Q ^ 2 * (1 - (Q ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hxstar_hi (by positivity)
    have h3 : Q ^ 2 * (1 - (Q ^ 2)⁻¹) = Q ^ 2 - 1 := by field_simp
    have h4 : (m : ℝ) < (qNat n : ℝ) ^ 2 := by linarith
    exact_mod_cast h4
  obtain ⟨w, hw⟩ := exists_fWord_translation n (by omega) m hm_lo_nat hm_hi_nat
  have hm_le : (m : ℝ) ≤ Q ^ 2 * xstar := Nat.floor_le (by positivity)
  have hm_gt : Q ^ 2 * xstar < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff_lo : 0 ≤ xstar - (m : ℝ) / Q ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : (0 : ℝ) < Q ^ 2)]
    linarith
  have hdiff_hi : xstar - (m : ℝ) / Q ^ 2 < (Q ^ 2)⁻¹ := by
    have : xstar * Q ^ 2 - (m : ℝ) < 1 := by linarith
    have heq : xstar - (m : ℝ) / Q ^ 2 = (xstar * Q ^ 2 - (m : ℝ)) / Q ^ 2 := by field_simp
    rw [heq, div_lt_iff₀ (by positivity : (0 : ℝ) < Q ^ 2)]
    have hcancel : (Q ^ 2)⁻¹ * Q ^ 2 = 1 := by field_simp
    linarith
  set z' : ℝ := z + Q * (xstar - (m : ℝ) / Q ^ 2)
  have hz'_lo : 0 ≤ z' := by
    have : 0 ≤ Q * (xstar - (m : ℝ) / Q ^ 2) := mul_nonneg hQ_pos.le hdiff_lo
    linarith
  have hz'_hi : z' ≤ 1 := by
    have h1 : Q * (xstar - (m : ℝ) / Q ^ 2) < Q * (Q ^ 2)⁻¹ :=
      mul_lt_mul_of_pos_left hdiff_hi hQ_pos
    have h2 : Q * (Q ^ 2)⁻¹ = Q⁻¹ := by field_simp
    linarith
  have ht0 : 0 ≤ tTrunc n := tTrunc_nonneg n
  have ht1 : tTrunc n ≤ 1 := by linarith [tTrunc_lt_one_seventh n]
  have hdiag : mkR2 z' z' ∈ attractor (tTrunc n) := diag_mem_attractor ht0 ht1 hz'_lo hz'_hi
  refine ⟨applyWord (tTrunc n) w (mkR2 z' z'), applyWord_mem_attractor ht0 ht1 w hdiag, ?_⟩
  rw [hw z' z']
  have hpx : Q⁻¹ * z' + (m : ℝ) / Q ^ 2 = x₀ := by
    simp only [z', xstar]
    field_simp
    ring
  have hpy : (Q ^ 2)⁻¹ * z' - y₀ = Q⁻¹ * (xstar - (m : ℝ) / Q ^ 2) := by
    simp only [z', z]
    field_simp
    ring
  refine dist_mkR2_lt (by positivity) ?_
  rw [mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero, mkR2_apply_one, hpx, sub_self,
      zero_pow two_ne_zero, zero_add, hpy]
  have h1 : 0 ≤ Q⁻¹ * (xstar - (m : ℝ) / Q ^ 2) := mul_nonneg (by positivity) hdiff_lo
  have h2 : Q⁻¹ * (xstar - (m : ℝ) / Q ^ 2) < (Q ^ 3)⁻¹ := by
    have hmul : Q⁻¹ * (xstar - (m : ℝ) / Q ^ 2) < Q⁻¹ * (Q ^ 2)⁻¹ :=
      mul_lt_mul_of_pos_left hdiff_hi (by positivity)
    have heq : Q⁻¹ * (Q ^ 2)⁻¹ = (Q ^ 3)⁻¹ := by field_simp
    linarith
  nlinarith

/-! ### Step 3: Transfer to `F^{(t)}` and Grid Pigeonhole Lower Bound -/

lemma tVal_sub_tTrunc_lt_r {n : ℕ} (hn : 3 ≤ n) :
    tVal - tTrunc n < ((qNat n : ℝ) ^ 3)⁻¹ := by
  have h1 := tVal_sub_tTrunc_le n
  have hfac : 4 * n.factorial ≤ (n + 1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hQ_ge : (1000 : ℝ) ≤ (qNat n : ℝ) := by exact_mod_cast qNat_ge_1000 hn
  have hpow : (qNat n : ℝ) ^ 4 ≤ (64 : ℝ) ^ (4 * (n + 1).factorial) := by
    have hqR : (qNat n : ℝ) = (64 : ℝ) ^ (4 * n.factorial) := by unfold qNat; push_cast; rfl
    rw [hqR, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((64 : ℝ) ^ (4 * (n + 1).factorial))⁻¹ ≤ ((qNat n : ℝ) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) hpow
  have h2 : 2 * ((qNat n : ℝ) ^ 4)⁻¹ < ((qNat n : ℝ) ^ 3)⁻¹ := by
    have hQne : (qNat n : ℝ) ≠ 0 := by linarith
    have heq : ((qNat n : ℝ) ^ 3)⁻¹ = (qNat n : ℝ) * ((qNat n : ℝ) ^ 4)⁻¹ := by field_simp
    rw [heq]
    have hpos : (0 : ℝ) < ((qNat n : ℝ) ^ 4)⁻¹ := by positivity
    nlinarith
  linarith

lemma coveringNumber_tVal_ge {n : ℕ} (hn : 3 ≤ n) :
    ((qNat n : ℝ) ^ 4) / 576 ≤ (coveringNumber (attractor tVal) (((qNat n : ℝ) ^ 3)⁻¹) : ℝ) := by
  set Q : ℝ := (qNat n : ℝ)
  set r : ℝ := (Q ^ 3)⁻¹
  have hQ_ge : (1000 : ℝ) ≤ Q := by
    show (1000 : ℝ) ≤ (qNat n : ℝ)
    exact_mod_cast qNat_ge_1000 hn
  have hQ_pos : 0 < Q := by linarith
  have hr_pos : 0 < r := by positivity
  have ht0 : 0 ≤ tVal := tVal_pos.le
  have ht1 : tVal ≤ 1 := by linarith [tVal_lt_one_seventh]
  have htn0 : 0 ≤ tTrunc n := tTrunc_nonneg n
  have htn1 : tTrunc n ≤ 1 := by linarith [tTrunc_lt_one_seventh n]
  have hdiff_lt : tVal - tTrunc n < r := tVal_sub_tTrunc_lt_r hn
  -- Grid parameters inside R_n with spacing 6 * r
  let xBase : ℝ := tTrunc n + Q⁻¹ + (Q ^ 2)⁻¹
  let nx : ℕ := Nat.floor (Q ^ 3 / 12)
  let ny : ℕ := Nat.floor (Q / 12)
  let f : ℕ × ℕ → R2 := fun ij =>
    mkR2 (xBase + (ij.1 : ℝ) * (6 * r)) ((ij.2 : ℝ) * (6 * r))
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h0 := congrArg (fun p => p 0) hab
    have h1 := congrArg (fun p => p 1) hab
    simp only [f, mkR2_apply_zero, mkR2_apply_one] at h0 h1
    have h6r : (6 * r : ℝ) ≠ 0 := by positivity
    have h0' : a.1 = b.1 := by
      have : (a.1 : ℝ) * (6 * r) = (b.1 : ℝ) * (6 * r) := by linarith
      exact_mod_cast mul_right_cancel₀ h6r this
    have h1' : a.2 = b.2 := by
      exact_mod_cast mul_right_cancel₀ h6r h1
    exact Prod.ext h0' h1'
  classical
  let T : Finset R2 := ((Finset.range nx) ×ˢ (Finset.range ny)).image f
  have hT_card : T.card = nx * ny := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product,
        Finset.card_range, Finset.card_range]
  have hT_in_Rn : ∀ q ∈ T,
      tTrunc n + Q⁻¹ + (Q ^ 2)⁻¹ ≤ q 0 ∧ q 0 ≤ 1 - (Q ^ 2)⁻¹ ∧
      0 ≤ q 1 ∧ q 1 ≤ (Q ^ 2)⁻¹ - (Q ^ 3)⁻¹ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hi_lt : i < nx := Finset.mem_range.mp hi
    have hj_lt : j < ny := Finset.mem_range.mp hj
    have hi_le : (i : ℝ) ≤ Q ^ 3 / 12 :=
      le_trans (by exact_mod_cast hi_lt.le) (Nat.floor_le (by positivity))
    have hj_le : (j : ℝ) ≤ Q / 12 :=
      le_trans (by exact_mod_cast hj_lt.le) (Nat.floor_le (by positivity))
    simp only [f, mkR2_apply_zero, mkR2_apply_one]
    have h6r_pos : 0 ≤ 6 * r := by positivity
    have hix_le : (i : ℝ) * (6 * r) ≤ 1 / 2 := by
      have h1 : (i : ℝ) * (6 * r) ≤ (Q ^ 3 / 12) * (6 * (Q ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right hi_le h6r_pos
      have hQne : Q ≠ 0 := hQ_pos.ne'
      have h2 : (Q ^ 3 / 12) * (6 * (Q ^ 3)⁻¹) = 1 / 2 := by field_simp; ring
      linarith
    have hjy_le : (j : ℝ) * (6 * r) ≤ (1 / 2) * (Q ^ 2)⁻¹ := by
      have h1 : (j : ℝ) * (6 * r) ≤ (Q / 12) * (6 * (Q ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right hj_le h6r_pos
      have hQne : Q ≠ 0 := hQ_pos.ne'
      have h2 : (Q / 12) * (6 * (Q ^ 3)⁻¹) = (1 / 2) * (Q ^ 2)⁻¹ := by field_simp; ring
      linarith
    have hQinv : Q⁻¹ ≤ 1 / 1000 := by
      rw [inv_le_iff_one_le_mul₀ hQ_pos]; linarith
    have hQ2inv : (Q ^ 2)⁻¹ ≤ 1 / 1000 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < Q ^ 2)]; nlinarith
    have hQ3_le : (Q ^ 3)⁻¹ ≤ (1 / 2) * (Q ^ 2)⁻¹ := by
      have hQne : Q ≠ 0 := hQ_pos.ne'
      have heq : (Q ^ 3)⁻¹ = Q⁻¹ * (Q ^ 2)⁻¹ := by field_simp
      rw [heq]
      have : (0 : ℝ) ≤ (Q ^ 2)⁻¹ := by positivity
      nlinarith
    refine ⟨?_, ?_, mul_nonneg (Nat.cast_nonneg _) h6r_pos, by linarith⟩
    · have : 0 ≤ (i : ℝ) * (6 * r) := mul_nonneg (Nat.cast_nonneg _) h6r_pos
      linarith
    · have ht_lt := tTrunc_lt_one_seventh n
      linarith
  have hT_cov : ∀ S : Finset R2,
      (∀ y, y ∈ attractor tVal → ∃ c, c ∈ S ∧ y ∈ Metric.ball c r) →
      ∀ q ∈ T, ∃ c ∈ S, dist q c < 3 * r := by
    intro S hS q hq
    have ⟨hx0, hx1, hy0, hy1⟩ := hT_in_Rn q hq
    obtain ⟨p, hp_mem, hp_dist⟩ := rect_approx_tTrunc hn hx0 hx1 hy0 hy1
    rcases hp_mem with ⟨ω, rfl⟩
    let p' : R2 := codingMap tVal ω
    have hp'_mem : p' ∈ attractor tVal := ⟨ω, rfl⟩
    have hdist_pp' : dist p' (codingMap (tTrunc n) ω) < r := by
      calc dist p' (codingMap (tTrunc n) ω)
          ≤ |tVal - tTrunc n| := dist_codingMap_le ht0 ht1 htn0 htn1 ω
        _ = tVal - tTrunc n := abs_of_pos (tVal_sub_tTrunc_pos n)
        _ < r := hdiff_lt
    rcases hS p' hp'_mem with ⟨c, hcS, hc_ball⟩
    rw [Metric.mem_ball] at hc_ball
    have hq_eq : mkR2 (q 0) (q 1) = q := r2_ext rfl rfl
    rw [hq_eq] at hp_dist
    refine ⟨c, hcS, ?_⟩
    have h1 : dist q p' < 2 * r := by
      calc dist q p' ≤ dist q (codingMap (tTrunc n) ω) + dist (codingMap (tTrunc n) ω) p' :=
            dist_triangle _ _ _
        _ = dist (codingMap (tTrunc n) ω) q + dist p' (codingMap (tTrunc n) ω) := by
            rw [dist_comm q (codingMap (tTrunc n) ω), dist_comm (codingMap (tTrunc n) ω) p']
        _ < r + r := add_lt_add hp_dist hdist_pp'
        _ = 2 * r := by ring
    calc dist q c ≤ dist q p' + dist p' c := dist_triangle _ _ _
      _ < 2 * r + r := add_lt_add h1 hc_ball
      _ = 3 * r := by ring
  have hT_sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * (3 * r) ≤ dist x y := by
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hne (congrArg f h)
    by_cases h1 : a.1 ≠ b.1
    · refine le_dist_of_coord_zero (by positivity) ?_
      simp only [f, mkR2_apply_zero]
      have heq : xBase + (a.1 : ℝ) * (6 * r) - (xBase + (b.1 : ℝ) * (6 * r)) =
          ((a.1 : ℝ) - (b.1 : ℝ)) * (6 * r) := by ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * r)]
      have hdiff : (1 : ℝ) ≤ |(a.1 : ℝ) - (b.1 : ℝ)| := by
        rcases lt_or_gt_of_ne h1 with h | h
        · have : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (b.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    · push Not at h1
      have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      refine le_dist_of_coord_one (by positivity) ?_
      simp only [f, mkR2_apply_one]
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * r)]
      have hdiff : (1 : ℝ) ≤ |(a.2 : ℝ) - (b.2 : ℝ)| := by
        rcases lt_or_gt_of_ne h2 with h | h
        · have : (a.2 : ℝ) + 1 ≤ (b.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (b.2 : ℝ) + 1 ≤ (a.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
  have hcard_le : nx * ny ≤ coveringNumber (attractor tVal) r := by
    rw [← hT_card]
    exact le_coveringNumber_of_separated_radius hT_cov hT_sep
      (exists_finite_cover_attractor ht0 ht1 hr_pos)
  have hnx_ge : Q ^ 3 / 24 ≤ (nx : ℝ) := by
    have hfl : Q ^ 3 / 12 - 1 < (nx : ℝ) := by
      have := Nat.lt_floor_add_one (Q ^ 3 / 12); linarith
    have hQ3 : (1000 : ℝ) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ_ge 3
    have hbig : (1 : ℝ) ≤ Q ^ 3 / 24 := by linarith
    linarith
  have hny_ge : Q / 24 ≤ (ny : ℝ) := by
    have hfl : Q / 12 - 1 < (ny : ℝ) := by
      have := Nat.lt_floor_add_one (Q / 12); linarith
    have hbig : (1 : ℝ) ≤ Q / 24 := by linarith
    linarith
  have hprod : Q ^ 4 / 576 ≤ (nx : ℝ) * (ny : ℝ) := by
    have h1 : (Q ^ 3 / 24) * (Q / 24) ≤ (nx : ℝ) * (ny : ℝ) :=
      mul_le_mul hnx_ge hny_ge (by positivity) (by positivity)
    have h2 : (Q ^ 3 / 24) * (Q / 24) = Q ^ 4 / 576 := by ring
    linarith
  have hcast : (nx : ℝ) * (ny : ℝ) ≤ (coveringNumber (attractor tVal) r : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-! ### Lemma 2 Conclusion: `\overline{dim}_B(F^{(t)}) ≥ 4/3` -/

lemma ereal_coe_le_of_forall_sub' {d : ℝ} {a : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((d - ε : ℝ) : EReal) ≤ a) : (d : EReal) ≤ a := by
  cases a using EReal.rec with
  | top => exact le_top
  | bot =>
    have h1 := h 1 zero_lt_one
    exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := EReal.coe_le_coe_iff.mp (h ε hε)
    linarith

lemma frequently_nhdsWithin_Ioi_of_seq {P : ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ P r) :
    ∃ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), P r := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  rcases hU with ⟨δ, hδ, hsub⟩
  rcases h δ hδ with ⟨r, hr0, hrδ, hPr⟩
  refine ⟨r, hsub ⟨?_, hr0⟩, hPr⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
  exact hrδ

theorem upperBoxDim_attractor_tVal_ge :
    ((4 / 3 : ℝ) : EReal) ≤ upperBoxDim (attractor tVal) := by
  refine ereal_coe_le_of_forall_sub' fun ε hε => ?_
  refine Filter.le_limsup_of_frequently_le' ?_
  refine frequently_nhdsWithin_Ioi_of_seq fun δ hδ => ?_
  -- Pick `n ≥ 3` large enough that `r_n < δ` and `log 576 / (3 * log Q_n) < ε`
  have htend_Q : Filter.Tendsto (fun n : ℕ => (qNat n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 : n ≤ 64 ^ (4 * n.factorial) := by
      have h2 : n ≤ n.factorial := Nat.self_le_factorial n
      have h3 : n < 2 ^ n := Nat.lt_two_pow_self
      calc n ≤ 2 ^ n := h3.le
        _ ≤ 2 ^ (4 * n.factorial) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 64 ^ (4 * n.factorial) := Nat.pow_le_pow_left (by norm_num) _
    exact_mod_cast h1
  have hEv1 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
  have hEv2 : ∀ᶠ n : ℕ in Filter.atTop, (1 / δ) + 1 < (qNat n : ℝ) :=
    htend_Q.eventually_gt_atTop _
  have hEv3 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (Real.log 576 / (3 * ε)) < (qNat n : ℝ) :=
    htend_Q.eventually_gt_atTop _
  rcases (hEv1.and (hEv2.and hEv3)).exists with ⟨n, hn3, hQδ, hQε⟩
  set Q : ℝ := (qNat n : ℝ)
  set r : ℝ := (Q ^ 3)⁻¹
  have hQ_ge : (1000 : ℝ) ≤ Q := by
    show (1000 : ℝ) ≤ (qNat n : ℝ)
    exact_mod_cast qNat_ge_1000 hn3
  have hQ_pos : 0 < Q := by linarith
  have hr_pos : 0 < r := by positivity
  have hr_lt_δ : r < δ := by
    have h1 : 1 / δ < Q := by linarith
    have h2 : Q⁻¹ < δ := by
      rw [inv_lt_iff_one_lt_mul₀ hQ_pos]
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    have hQ3 : Q ≤ Q ^ 3 := by
      have hQ2 : Q ≤ Q ^ 2 := by nlinarith
      nlinarith
    have h3 : (Q ^ 3)⁻¹ ≤ Q⁻¹ := inv_anti₀ hQ_pos hQ3
    linarith
  refine ⟨r, hr_pos, hr_lt_δ, ?_⟩
  rw [EReal.coe_le_coe_iff]
  have hN_ge : Q ^ 4 / 576 ≤ (coveringNumber (attractor tVal) r : ℝ) :=
    coveringNumber_tVal_ge hn3
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hneg_log_r : -Real.log r = 3 * Real.log Q := by
    simp only [r, Real.log_inv, neg_neg, Real.log_pow]
    push_cast; ring
  have hlogN_ge : 4 * Real.log Q - Real.log 576 ≤ Real.log (coveringNumber (attractor tVal) r : ℝ) := by
    have hpos : 0 < Q ^ 4 / 576 := by positivity
    calc 4 * Real.log Q - Real.log 576
        = Real.log (Q ^ 4) - Real.log 576 := by rw [Real.log_pow]; push_cast; rfl
      _ = Real.log (Q ^ 4 / 576) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log (coveringNumber (attractor tVal) r : ℝ) := Real.log_le_log hpos hN_ge
  have hlog576_lt : Real.log 576 / (3 * ε) < Real.log Q := by
    have := Real.log_lt_log (Real.exp_pos _) hQε
    rwa [Real.log_exp] at this
  have hstep : Real.log 576 < 3 * ε * Real.log Q := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp hlog576_lt
    linarith
  rw [hneg_log_r, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log Q)]
  linarith

end Banaji2612

end
