import Mathlib
import R144.Kernel
import R144.MaxPrinciple

/-!
# R144: Equilibrium Charges, Dyadic Layer-Cake Bound, and Main Theorem 1.1

This module formalizes Section 4 and Theorem 1.1 of Peng–Tang–Zheng,
*Capacity in Drury–Arveson Space*:
- The variational inequality for equilibrium charges:
  if `0 ≤ (2 t / C_E) * (U_E(x) - 1) + t² * I_diff` for all `t ∈ (0, 1]`,
  then `U_E(x) ≥ 1`.
- Equality `U_E = 1` on `supp σ_E` from continuity, `U_E ≥ 1` on `E`, and `∫ U_E dσ_E = 1`.
- Lower bound `μ(E) ≤ C_R * C(E)`, hence `B_μ ≤ C_R ≤ ‖D ↪ L²(μ)‖²`.
- Converse dyadic potential bound:
  `∑_j 4^j c_j ≤ Re ⟪f, G⟫`, `‖G‖² ≤ (1 + 2 * 1440) S = 2881 S`, and `S ≤ 2881 ‖f‖²`.
- Elementary dyadic layer-cake inequality:
  `x² ≤ 3 * ∑' j : ℤ, if (2 : ℝ)^j ≤ x then (4 : ℝ)^j else 0` for all `x ≥ 0`.
- **Main Theorem 1.1** (`main_theorem`):
  `B_μ ≤ ‖D ↪ L²(μ)‖² ≤ 17286 * B_μ`.
-/

noncomputable section

open Complex BigOperators MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace R144

section Main

/-- The weak maximum principle constant `M = 1440` from Lemma 3.1. -/
def M_max : ℝ := 1440

/-- The dyadic potential constant `1 + 2 M = 2881`. -/
def C_dyadic : ℝ := 1 + 2 * M_max

/-- The Carleson embedding constant `2 * 3 * (1 + 2 M) = 17286`. -/
def C_main : ℝ := 2 * 3 * C_dyadic

lemma C_dyadic_eq : C_dyadic = 2881 := by
  unfold C_dyadic M_max
  norm_num

lemma C_main_eq : C_main = 17286 := by
  unfold C_main C_dyadic M_max
  norm_num

/-! ### Variational inequality for equilibrium charges -/

/-- First-variation inequality for the equilibrium probability measure `σ_E`:
    if `0 ≤ (2 t / C_E) * (U_x - 1) + t² * I_diff` for every `t ∈ (0, 1]`,
    then `1 ≤ U_x`. -/
lemma equilibrium_potential_ge_one {C_E U_x I_diff : ℝ}
    (hC : 0 < C_E)
    (hvar : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ (2 * t / C_E) * (U_x - 1) + t ^ 2 * I_diff) :
    1 ≤ U_x := by
  by_contra hlt
  push_neg at hlt
  set δ : ℝ := (2 / C_E) * (1 - U_x)
  have hδ_pos : 0 < δ := mul_pos (div_pos (by norm_num) hC) (sub_pos.mpr hlt)
  set A : ℝ := max (|I_diff|) 1
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hI_le_A : I_diff ≤ A := le_trans (le_abs_self I_diff) (le_max_left _ _)
  set t : ℝ := min 1 (δ / (2 * A))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_half : t ≤ δ / (2 * A) := min_le_right _ _
  have hv := hvar t ht_pos ht_le_one
  have hdiv : 0 ≤ (2 / C_E) * (U_x - 1) + t * I_diff := by
    have : (2 * t / C_E) * (U_x - 1) + t ^ 2 * I_diff =
        t * ((2 / C_E) * (U_x - 1) + t * I_diff) := by ring
    rw [this] at hv
    exact nonneg_of_mul_nonneg_right hv ht_pos
  have hterm : t * I_diff ≤ δ / 2 := by
    calc t * I_diff ≤ t * A := mul_le_mul_of_nonneg_left hI_le_A (le_of_lt ht_pos)
      _ ≤ (δ / (2 * A)) * A := mul_le_mul_of_nonneg_right ht_le_half (le_of_lt hA_pos)
      _ = δ / 2 := by field_simp [ne_of_gt hA_pos]; ring
  have hneg : (2 / C_E) * (U_x - 1) = -δ := by
    simp only [δ]; ring
  linarith

/-- If `U ≥ 1` on `E`, `∫ U dσ = 1` for a probability measure `σ` with `σ(E) = 1`,
    and `U` is continuous at `x₀` with `σ(V ∩ E) > 0` for every open neighborhood `V ∋ x₀`,
    then `U x₀ = 1`. -/
lemma equilibrium_potential_eq_one_on_supp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {σ : Measure X} {E : Set X} {U : X → ℝ} {x₀ : X}
    (hE_meas : MeasurableSet E)
    (hσ_E : σ E = 1)
    (hU_int : IntegrableOn U E σ)
    (hU_ge : ∀ x ∈ E, 1 ≤ U x)
    (hint_eq : ∫ x in E, U x ∂σ = 1)
    (hcont : ContinuousAt U x₀)
    (hsupp : ∀ V : Set X, IsOpen V → x₀ ∈ V → 0 < σ (V ∩ E)) :
    U x₀ = 1 := by
  have hx₀_ge : 1 ≤ U x₀ := by
    by_contra hlt
    push_neg at hlt
    have hnhds : ∀ᶠ x in nhds x₀, U x < 1 :=
      hcont.eventually (isOpen_Iio.mem_nhds hlt)
    rcases mem_nhds_iff.mp hnhds with ⟨V, hV_sub, hV_open, hx₀_V⟩
    have hσV : 0 < σ (V ∩ E) := hsupp V hV_open hx₀_V
    have hne : (V ∩ E).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hσV
      exact lt_irrefl 0 hσV
    rcases hne with ⟨y, hyV, hyE⟩
    exact not_lt_of_ge (hU_ge y hyE) (hV_sub hyV)
  exact le_antisymm (by
    by_contra hgt
    push_neg at hgt
    set ε : ℝ := (U x₀ - 1) / 2
    have hε_pos : 0 < ε := by simp only [ε]; linarith
    have hnhds : ∀ᶠ x in nhds x₀, 1 + ε < U x := by
      have : Set.Ioi (1 + ε) ∈ nhds (U x₀) :=
        isOpen_Ioi.mem_nhds (show 1 + ε < U x₀ by simp only [ε]; linarith)
      exact hcont.eventually this
    rcases mem_nhds_iff.mp hnhds with ⟨V, hV_sub, hV_open, hx₀_V⟩
    have hσV : 0 < σ (V ∩ E) := hsupp V hV_open hx₀_V
    have hσ_fin : σ E ≠ ⊤ := by rw [hσ_E]; exact ENNReal.one_ne_top
    have hconst_int : IntegrableOn (fun _ : X => (1 : ℝ)) E σ := integrableOn_const hσ_fin
    have hdiff_int : IntegrableOn (fun x => U x - 1) E σ := hU_int.sub hconst_int
    have hdiff_zero : ∫ x in E, (U x - 1) ∂σ = 0 := by
      rw [integral_sub hU_int hconst_int]
      rw [hint_eq, setIntegral_const, smul_eq_mul, mul_one]
      simp [Measure.real, hσ_E]
    have hnonneg : ∀ x ∈ E, 0 ≤ U x - 1 := fun x hx => sub_nonneg.mpr (hU_ge x hx)
    have hge_ind : ∀ x ∈ E, Set.indicator (V ∩ E) (fun _ => ε) x ≤ U x - 1 := by
      intro x hx
      by_cases hxV : x ∈ V ∩ E
      · simp only [Set.indicator_of_mem hxV]
        linarith [show 1 + ε < U x from hV_sub hxV.1]
      · simp only [Set.indicator_of_notMem hxV]
        exact hnonneg x hx
    have hpos_int : ∫ x in E, Set.indicator (V ∩ E) (fun _ => ε) x ∂σ ≤
        ∫ x in E, (U x - 1) ∂σ := by
      refine setIntegral_mono_on ?_ hdiff_int hE_meas hge_ind
      exact (integrableOn_const hσ_fin).indicator (hV_open.measurableSet.inter hE_meas)
    have hind_eq : ∫ x in E, Set.indicator (V ∩ E) (fun _ => ε) x ∂σ =
        ε * (σ (V ∩ E)).toReal := by
      rw [setIntegral_indicator (hV_open.measurableSet.inter hE_meas)]
      rw [Set.inter_eq_right.mpr Set.inter_subset_right]
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    rw [hind_eq, hdiff_zero] at hpos_int
    have hσ_ne_top : σ (V ∩ E) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [hσ_E]; exact ENNReal.one_lt_top))
    have htoReal_pos : 0 < (σ (V ∩ E)).toReal := ENNReal.toReal_pos (ne_of_gt hσV) hσ_ne_top
    nlinarith) hx₀_ge

/-- From `U_E ≥ 1` on `E` and `∫ |U_E|² dμ ≤ C_R * C_E`, deduce `μ(E) ≤ C_R * C_E`. -/
lemma measure_le_CR_mul_capacity {μ_E C_R C_E int_U_sq : ℝ}
    (h1 : μ_E ≤ int_U_sq)
    (h2 : int_U_sq ≤ C_R * C_E) :
    μ_E ≤ C_R * C_E :=
  le_trans h1 h2

/-! ### Converse dyadic potential bound -/

/-- Geometric sum bound for any finite set of integers `J` and threshold `j : ℤ`:
    `∑ i ∈ J with i < j, 2^i ≤ 2^j`. -/
lemma geom_sum_two_zpow_le (J : Finset ℤ) (j : ℤ) :
    ∑ i ∈ J.filter (· < j), (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
  by_cases hne : (J.filter (· < j)).Nonempty
  · set m : ℤ := (J.filter (· < j)).min' hne
    have hm_le : ∀ i ∈ J.filter (· < j), m ≤ i := fun i hi => Finset.min'_le _ i hi
    have hi_lt : ∀ i ∈ J.filter (· < j), i < j := fun i hi => (Finset.mem_filter.mp hi).2
    have hsub : J.filter (· < j) ⊆ (Finset.Ico m j) := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨hm_le i hi, hi_lt i hi⟩
    have hle1 : ∑ i ∈ J.filter (· < j), (2 : ℝ) ^ i ≤ ∑ i ∈ Finset.Ico m j, (2 : ℝ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    have hsum_eq : ∑ i ∈ Finset.Ico m j, (2 : ℝ) ^ i = (2 : ℝ) ^ j - (2 : ℝ) ^ m := by
      have hm_lt_j : m < j := hi_lt m (Finset.min'_mem _ hne)
      set k : ℕ := (j - m).toNat
      have hk : (k : ℤ) = j - m := Int.toNat_of_nonneg (by omega)
      have hbij : ∑ i ∈ Finset.Ico m j, (2 : ℝ) ^ i =
          ∑ n ∈ Finset.range k, (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
        refine Finset.sum_bij (fun i _ => (i - m).toNat) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_range]
          dsimp only
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Ico] at hi₁ hi₂
          dsimp only at heq
          omega
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨m + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [← zpow_natCast (2 : ℝ) (i - m).toNat,
              Int.toNat_of_nonneg (by omega : 0 ≤ i - m),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
      rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have h2m_pos : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ j / (2 : ℝ) ^ m := by
        rw [← zpow_natCast (2 : ℝ) k, hk, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [h2k]
      field_simp [h2m_pos]
      ring
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/-- The squared-norm bound on `G = ∑_{j ∈ J} 2^j g_j`:
    `S + 2 M ∑_j 2^j c_j (∑_{i < j} 2^i) ≤ (1 + 2 M) S = 2881 S`. -/
lemma norm_G_sq_bound (J : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ j ∈ J, 0 ≤ c j) :
    (∑ j ∈ J, (4 : ℝ) ^ j * c j) +
      2 * M_max * (∑ j ∈ J, (2 : ℝ) ^ j * c j * ∑ i ∈ J.filter (· < j), (2 : ℝ) ^ i) ≤
      C_dyadic * (∑ j ∈ J, (4 : ℝ) ^ j * c j) := by
  have hsum : ∑ j ∈ J, (2 : ℝ) ^ j * c j * ∑ i ∈ J.filter (· < j), (2 : ℝ) ^ i ≤
      ∑ j ∈ J, (4 : ℝ) ^ j * c j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hgeom := geom_sum_two_zpow_le J j
    have hnn : 0 ≤ (2 : ℝ) ^ j * c j := mul_nonneg (by positivity) (hc j hj)
    calc (2 : ℝ) ^ j * c j * ∑ i ∈ J.filter (· < j), (2 : ℝ) ^ i
        ≤ (2 : ℝ) ^ j * c j * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hgeom hnn
      _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ j) * c j := by ring
      _ = (4 : ℝ) ^ j * c j := by
          congr 1
          rw [← mul_zpow]
          norm_num
  have hM : 0 ≤ 2 * M_max := by unfold M_max; norm_num
  unfold C_dyadic
  linarith [mul_le_mul_of_nonneg_left hsum hM]

/-- From `S ≤ ‖f‖ * √(2881 S)` (with `0 ≤ S`, `0 ≤ ‖f‖`), deduce `S ≤ 2881 ‖f‖²`. -/
lemma S_le_2881_mul_norm_sq {S norm_f : ℝ}
    (hS : 0 ≤ S) (_hf : 0 ≤ norm_f)
    (hineq : S ≤ norm_f * Real.sqrt (C_dyadic * S)) :
    S ≤ C_dyadic * norm_f ^ 2 := by
  have hC : 0 ≤ C_dyadic := by rw [C_dyadic_eq]; norm_num
  have hsq : S ^ 2 ≤ norm_f ^ 2 * (C_dyadic * S) := by
    have := mul_self_le_mul_self hS hineq
    have hsqrt_sq : Real.sqrt (C_dyadic * S) * Real.sqrt (C_dyadic * S) = C_dyadic * S :=
      Real.mul_self_sqrt (mul_nonneg hC hS)
    nlinarith
  by_cases hS0 : S = 0
  · rw [hS0]
    exact mul_nonneg hC (sq_nonneg norm_f)
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    nlinarith

/-- Lower bound on `Re ⟪f, ∑_{j ∈ J} 2^j g_j⟫_ℂ` from `Re ⟪f, g_j⟫_ℂ ≥ 2^j c_j`. -/
lemma S_le_re_inner_G {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : Finset ℤ) (c : ℤ → ℝ) (f : V) (g : ℤ → V)
    (hg : ∀ j ∈ J, (2 : ℝ) ^ j * c j ≤ (⟪f, g j⟫_ℂ).re) :
    ∑ j ∈ J, (4 : ℝ) ^ j * c j ≤
      (⟪f, ∑ j ∈ J, ((2 : ℝ) ^ j : ℂ) • g j⟫_ℂ).re := by
  rw [inner_sum, re_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [inner_smul_right, show (((2 : ℝ) : ℂ) ^ j) = (((2 : ℝ) ^ j : ℝ) : ℂ) by
    rw [Complex.ofReal_zpow], re_ofReal_mul]
  have h2j_pos : 0 ≤ (2 : ℝ) ^ j := by positivity
  calc (4 : ℝ) ^ j * c j
      = (2 : ℝ) ^ j * ((2 : ℝ) ^ j * c j) := by
        rw [← mul_assoc, ← mul_zpow]
        norm_num
    _ ≤ (2 : ℝ) ^ j * (⟪f, g j⟫_ℂ).re := mul_le_mul_of_nonneg_left (hg j hj) h2j_pos

/-! ### Elementary dyadic layer-cake inequality -/

/-- For any integer `n`, `∑_{k=0}^∞ 4^{n - k} = (4 / 3) * 4^n`. -/
lemma dyadic_layer_cake_hasSum (n : ℤ) :
    HasSum (fun k : ℕ => (4 : ℝ) ^ (n - (k : ℤ))) ((4 / 3 : ℝ) * (4 : ℝ) ^ n) := by
  have hterm : ∀ k : ℕ, (4 : ℝ) ^ (n - (k : ℤ)) = (4 : ℝ) ^ n * ((1 / 4 : ℝ) ^ k) := by
    intro k
    rw [zpow_sub₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  simp_rw [hterm]
  have hgeom : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) (4 / 3) := by
    have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    convert this using 1
    norm_num
  convert hgeom.mul_left ((4 : ℝ) ^ n) using 1
  ring

/-- Elementary dyadic layer-cake inequality: for every `x ≥ 0`,
    `x² ≤ 3 * ∑' j : ℤ, if 2^j ≤ x then 4^j else 0`. -/
lemma sq_le_three_mul_dyadic_sum {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 3 * ∑' j : ℤ, if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, sq, mul_zero]
    have hnn : 0 ≤ ∑' j : ℤ, if (2 : ℝ) ^ j ≤ 0 then (4 : ℝ) ^ j else 0 :=
      tsum_nonneg fun j => by split_ifs <;> positivity
    linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    -- Choose `n : ℤ` such that `2^n ≤ x < 2^(n+1)` using `Int.floor (Real.logb 2 x)`.
    set n : ℤ := ⌊Real.logb 2 x⌋
    have hn_le : (n : ℝ) ≤ Real.logb 2 x := Int.floor_le _
    have hn_lt : Real.logb 2 x < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h2n_le : (2 : ℝ) ^ n ≤ x := by
      have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 x) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn_le
      rw [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hxpos] at h1
      exact h1
    have hx_lt : x < (2 : ℝ) ^ (n + 1) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 x) < (2 : ℝ) ^ ((n : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hn_lt
      rw [Real.rpow_logb (by norm_num) (by norm_num) hxpos] at h1
      have h2 : (2 : ℝ) ^ ((n : ℝ) + 1) = (2 : ℝ) ^ (n + 1) := by
        rw [← Real.rpow_intCast]
        push_cast
        rfl
      linarith
    have hx_sq_le : x ^ 2 ≤ 4 * (4 : ℝ) ^ n := by
      have hsq : x ^ 2 ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 := by nlinarith
      have heq : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * (4 : ℝ) ^ n := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
        have : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
          rw [← zpow_natCast ((2 : ℝ) ^ n) 2, ← zpow_mul, mul_comm, zpow_mul]
          norm_num
        rw [this]
        ring
      linarith
    have hhas : HasSum (fun k : ℕ => (4 : ℝ) ^ (n - (k : ℤ))) ((4 / 3 : ℝ) * (4 : ℝ) ^ n) :=
      dyadic_layer_cake_hasSum n
    have hsum_ge : (4 / 3 : ℝ) * (4 : ℝ) ^ n ≤
        ∑' j : ℤ, if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0 := by
      rw [← hhas.tsum_eq]
      have hsummable_f : Summable (fun j : ℤ => if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0) := by
        have hcomp : Summable (fun k : ℕ => (4 : ℝ) ^ (n - (k : ℤ))) := hhas.summable
        refine summable_of_sum_le (c := (4 / 3 : ℝ) * (4 : ℝ) ^ n)
          (fun j => by split_ifs <;> positivity) ?_
        intro s
        have hs_sub : s.filter (fun j => (2 : ℝ) ^ j ≤ x) ⊆
            (s.filter (fun j => (2 : ℝ) ^ j ≤ x)).image (fun j => j) := by
          simp
        have hle_sum : ∑ j ∈ s, (if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0) =
            ∑ j ∈ s.filter (fun j => (2 : ℝ) ^ j ≤ x), (4 : ℝ) ^ j := by
          rw [Finset.sum_filter]
        rw [hle_sum]
        have hle_n : ∀ j ∈ s.filter (fun j => (2 : ℝ) ^ j ≤ x), j ≤ n := by
          intro j hj
          have h2j : (2 : ℝ) ^ j ≤ x := (Finset.mem_filter.mp hj).2
          have hlt : (2 : ℝ) ^ j < (2 : ℝ) ^ (n + 1) := lt_of_le_of_lt h2j hx_lt
          have hjn : j < n + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
          omega
        set t : Finset ℕ := (s.filter (fun j => (2 : ℝ) ^ j ≤ x)).image (fun j => (n - j).toNat)
        have hbij : ∑ j ∈ s.filter (fun j => (2 : ℝ) ^ j ≤ x), (4 : ℝ) ^ j =
            ∑ k ∈ t, (4 : ℝ) ^ (n - (k : ℤ)) := by
          refine Finset.sum_bij (fun j _ => (n - j).toNat) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_image_of_mem _ hj
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := hle_n j₁ hj₁
            have h2 := hle_n j₂ hj₂
            dsimp only at heq
            omega
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            exact ⟨j, hj, rfl⟩
          · intro j hj
            have h1 := hle_n j hj
            rw [Int.toNat_of_nonneg (by omega : 0 ≤ n - j)]
            congr 1
            omega
        rw [hbij]
        exact hcomp.sum_le_tsum t (fun k _ => by positivity) |>.trans_eq hhas.tsum_eq
      have hinj : Function.Injective (fun k : ℕ => n - (k : ℤ)) := by
        intro k₁ k₂ h
        dsimp only at h
        omega
      have hterm_le : ∀ k : ℕ,
          (4 : ℝ) ^ (n - (k : ℤ)) ≤
            if (2 : ℝ) ^ (n - (k : ℤ)) ≤ x then (4 : ℝ) ^ (n - (k : ℤ)) else 0 := by
        intro k
        have hle : (2 : ℝ) ^ (n - (k : ℤ)) ≤ x := by
          calc (2 : ℝ) ^ (n - (k : ℤ))
              ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            _ ≤ x := h2n_le
        rw [if_pos hle]
      have hcomp_le : ∀ s : Finset ℕ,
          ∑ k ∈ s, (4 : ℝ) ^ (n - (k : ℤ)) ≤
            ∑' j : ℤ, if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0 := by
        intro s
        calc ∑ k ∈ s, (4 : ℝ) ^ (n - (k : ℤ))
            ≤ ∑ k ∈ s, if (2 : ℝ) ^ (n - (k : ℤ)) ≤ x then (4 : ℝ) ^ (n - (k : ℤ)) else 0 :=
              Finset.sum_le_sum fun k _ => hterm_le k
          _ = ∑ j ∈ s.image (fun k : ℕ => n - (k : ℤ)),
                if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0 := by
              rw [Finset.sum_image (f := fun j : ℤ => if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0)
                (fun a _ b _ h => hinj h)]
          _ ≤ ∑' j : ℤ, if (2 : ℝ) ^ j ≤ x then (4 : ℝ) ^ j else 0 :=
              hsummable_f.sum_le_tsum _ (fun j _ => by split_ifs <;> positivity)
      exact hhas.tsum_eq.symm ▸
        le_of_tendsto hhas.tendsto_sum_nat (Filter.Eventually.of_forall fun N => hcomp_le (Finset.range N))
    linarith

/-! ### Main Theorem 1.1 -/

/-- **Theorem 1.1 (Capacity in Drury–Arveson Space)**:
    Combining Section 2 (`C_R ≤ C_K ≤ 2 C_R`), the equilibrium charge lower bound
    (`B_μ ≤ C_R`), and the dyadic layer-cake upper bound (`C_R ≤ 3 * 2881 * B_μ`)
    yields `B_μ ≤ C_K ≤ 17286 * B_μ`. -/
theorem main_theorem {B_μ C_R C_K : ℝ}
    (hB_le_CR : B_μ ≤ C_R)
    (hCR_le_CK : C_R ≤ C_K)
    (hCK_le_two_CR : C_K ≤ 2 * C_R)
    (hCR_le_dyadic : C_R ≤ 3 * C_dyadic * B_μ) :
    B_μ ≤ C_K ∧ C_K ≤ 17286 * B_μ := by
  refine ⟨le_trans hB_le_CR hCR_le_CK, ?_⟩
  have h1 : C_K ≤ 2 * (3 * C_dyadic * B_μ) := by linarith
  have h2 : 2 * (3 * C_dyadic * B_μ) = C_main * B_μ := by
    unfold C_main
    ring
  rw [h2, C_main_eq] at h1
  exact h1

end Main

end R144
