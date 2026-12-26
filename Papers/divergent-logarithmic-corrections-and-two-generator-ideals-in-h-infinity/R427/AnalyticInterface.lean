import R427.Threshold
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Actual analytic interfaces for R427, Version 2, theorem 1.1.
PaperTheorem1_1 is the independent target proposition, not an asserted theorem.
-/
namespace R427

open Set MeasureTheory
open scoped ENNReal

def unitDisk : Set ℂ := Metric.ball 0 1

def IsHInfinity (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f unitDisk ∧ ∃ M : ℝ, ∀ z ∈ unitDisk, ‖f z‖ ≤ M

noncomputable def rowNorm (f1 f2 : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.sqrt (‖f1 z‖ ^ 2 + ‖f2 z‖ ^ 2)

def MonotoneWeight.HasActualDivergentIntegral (ψ : MonotoneWeight) : Prop :=
  (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t)) = ⊤

def AnalyticBezout (f1 f2 tau : ℂ → ℂ) : Prop :=
  ∃ g1 g2 : ℂ → ℂ, IsHInfinity g1 ∧ IsHInfinity g2 ∧
    (∀ z ∈ unitDisk, f1 z * g1 z + f2 z * g2 z = tau z)

def AnalyticCounterexample (ψ : MonotoneWeight) (f1 f2 tau : ℂ → ℂ) : Prop :=
  IsHInfinity f1 ∧ IsHInfinity f2 ∧ IsHInfinity tau ∧
  (∀ z ∈ unitDisk, rowNorm f1 f2 z ≤ 1) ∧
  (∀ z ∈ unitDisk, ‖tau z‖ ≤ Phi ψ (rowNorm f1 f2 z)) ∧
  (∀ z ∈ unitDisk, f1 z ≠ 0 ∨ f2 z ≠ 0) ∧
  ¬ AnalyticBezout f1 f2 tau

def PaperTheorem1_1 : Prop :=
  ∀ ψ : MonotoneWeight, ψ.HasActualDivergentIntegral →
    ∃ f1 f2 tau : ℂ → ℂ, AnalyticCounterexample ψ f1 f2 tau

lemma mem_unitDisk_iff (z : ℂ) : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk, Metric.mem_ball, dist_zero_right]

lemma isOpen_unitDisk : IsOpen unitDisk := Metric.isOpen_ball

lemma rowNorm_sq (f1 f2 : ℂ → ℂ) (z : ℂ) :
    rowNorm f1 f2 z ^ 2 = ‖f1 z‖ ^ 2 + ‖f2 z‖ ^ 2 := by
  unfold rowNorm
  exact Real.sq_sqrt (by positivity)

lemma rowNorm_nonneg (f1 f2 : ℂ → ℂ) (z : ℂ) : 0 ≤ rowNorm f1 f2 z :=
  Real.sqrt_nonneg _

lemma rowNorm_pos {f1 f2 : ℂ → ℂ} {z : ℂ}
    (h : f1 z ≠ 0 ∨ f2 z ≠ 0) : 0 < rowNorm f1 f2 z := by
  unfold rowNorm
  apply Real.sqrt_pos.2
  rcases h with h | h
  · have hp := norm_pos_iff.mpr h
    positivity
  · have hp := norm_pos_iff.mpr h
    positivity

lemma rowNorm_ge_first (f1 f2 : ℂ → ℂ) (z : ℂ) : ‖f1 z‖ ≤ rowNorm f1 f2 z := by
  have h := rowNorm_sq f1 f2 z
  have hnon := rowNorm_nonneg f1 f2 z
  nlinarith [norm_nonneg (f1 z), sq_nonneg ‖f2 z‖]

lemma rowNorm_ge_second (f1 f2 : ℂ → ℂ) (z : ℂ) : ‖f2 z‖ ≤ rowNorm f1 f2 z := by
  have h := rowNorm_sq f1 f2 z
  have hnon := rowNorm_nonneg f1 f2 z
  nlinarith [norm_nonneg (f2 z), sq_nonneg ‖f1 z‖]

lemma phi_le_sq_mul_zero (ψ : MonotoneWeight) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    Phi ψ s ≤ s ^ 2 * ψ 0 := by
  have hlog := log_inv_sq_nonneg h0 h1
  unfold Phi
  rw [if_pos h0]
  exact mul_le_mul_of_nonneg_left (ψ.bounded _ hlog) (sq_nonneg s)


lemma real_Ioi_eq_nat_Ioc_iUnion :
    Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ)+1) := by
  ext x
  constructor
  · intro hx
    have hxpos : 0 < x := hx
    let n := Nat.ceil x - 1
    have hn : n+1 = Nat.ceil x := by
      have hp := Nat.ceil_pos.mpr hxpos
      dsimp [n]
      omega
    refine mem_iUnion.mpr ⟨n, ?_⟩
    constructor
    · apply (Nat.lt_ceil).mp
      omega
    · have hcast : (n : ℝ)+1 = (Nat.ceil x : ℝ) := by exact_mod_cast hn
      rw [hcast]
      exact Nat.le_ceil x
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact lt_of_le_of_lt (Nat.cast_nonneg n) hn.1

lemma nat_Ioc_pairwiseDisjoint :
    Pairwise (fun n m : ℕ => Disjoint (Ioc (n : ℝ) ((n : ℝ)+1))
      (Ioc (m : ℝ) ((m : ℝ)+1))) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · have hh : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast h
    linarith [hn.2, hm.1]
  · have hh : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith [hm.2, hn.1]

lemma MonotoneWeight.actual_integral_bounds (ψ : MonotoneWeight) :
    (∑' n : ℕ, ENNReal.ofReal (ψ ((n : ℝ)+1))) ≤
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t)) ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t)) ≤
      ∑' n : ℕ, ENNReal.ofReal (ψ (n : ℝ)) := by
  rw [real_Ioi_eq_nat_Ioc_iUnion,
    lintegral_iUnion (fun n => measurableSet_Ioc) nat_Ioc_pairwiseDisjoint]
  constructor
  · apply ENNReal.tsum_le_tsum
    intro n
    calc ENNReal.ofReal (ψ ((n : ℝ)+1)) =
          ∫⁻ _ in Ioc (n : ℝ) ((n : ℝ)+1), ENNReal.ofReal (ψ ((n : ℝ)+1)) := by
            rw [setLIntegral_const, Real.volume_Ioc]
            simp
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        exact ψ.antitone (le_trans (Nat.cast_nonneg n) hx.1.le) hx.2
  · apply ENNReal.tsum_le_tsum
    intro n
    calc (∫⁻ t in Ioc (n : ℝ) ((n : ℝ)+1), ENNReal.ofReal (ψ t)) ≤
          ∫⁻ _ in Ioc (n : ℝ) ((n : ℝ)+1), ENNReal.ofReal (ψ (n : ℝ)) := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro x hx
            exact ENNReal.ofReal_le_ofReal (ψ.antitone (Nat.cast_nonneg n) hx.1.le)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp

theorem MonotoneWeight.discrete_of_actual_divergent (ψ : MonotoneWeight)
    (h : ψ.HasActualDivergentIntegral) : ψ.HasDivergentIntegral := by
  by_contra hnot
  unfold MonotoneWeight.HasDivergentIntegral at hnot
  push_neg at hnot
  obtain ⟨M, hM⟩ := hnot
  have hsum : (∑' n : ℕ, ENNReal.ofReal (ψ (n : ℝ))) ≤ ENNReal.ofReal M := by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ψ.nonneg _ (Nat.cast_nonneg i))]
    exact ENNReal.ofReal_le_ofReal (hM n).le
  have hh := ψ.actual_integral_bounds.2.trans hsum
  rw [MonotoneWeight.HasActualDivergentIntegral] at h
  rw [h] at hh
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)


theorem MonotoneWeight.actual_of_discrete_divergent (ψ : MonotoneWeight)
    (h : ψ.HasDivergentIntegral) : ψ.HasActualDivergentIntegral := by
  have ht : (∑' n : ℕ, ENNReal.ofReal (ψ (n : ℝ))) = ⊤ := by
    by_contra hne
    let M := (∑' n : ℕ, ENNReal.ofReal (ψ (n : ℝ))).toReal
    obtain ⟨n, hn⟩ := h (M+1)
    have hnnon : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, ψ (k : ℝ) :=
      Finset.sum_nonneg (fun i _ => ψ.nonneg _ (Nat.cast_nonneg i))
    have hle : ENNReal.ofReal (∑ k ∈ Finset.range n, ψ (k : ℝ)) ≤
        ∑' i : ℕ, ENNReal.ofReal (ψ (i : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ψ.nonneg _ (Nat.cast_nonneg i))]
      rw [ENNReal.tsum_eq_iSup_nat]
      exact le_iSup (fun k : ℕ => ∑ i ∈ Finset.range k, ENNReal.ofReal (ψ (i : ℝ))) n
    have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).2 hle
    rw [ENNReal.toReal_ofReal hnnon] at hh
    change _ ≤ M at hh
    linarith
  have htail := ENNReal.tsum_add_one_eq_top ht ENNReal.ofReal_ne_top
  have heq : (∑' n : ℕ, ENNReal.ofReal (ψ ((n : ℝ)+1))) = ⊤ := by
    simpa [Nat.cast_add] using htail
  unfold MonotoneWeight.HasActualDivergentIntegral
  have hh := ψ.actual_integral_bounds.1
  rw [heq] at hh
  exact top_le_iff.mp hh

theorem MonotoneWeight.actual_divergent_iff (ψ : MonotoneWeight) :
    ψ.HasActualDivergentIntegral ↔ ψ.HasDivergentIntegral :=
  ⟨ψ.discrete_of_actual_divergent, ψ.actual_of_discrete_divergent⟩


/-- The pointwise (not generally analytic) bounded solution exists under the
paper's target inequality and no-common-zero condition. This certifies why
excluding arbitrary functions instead of H-infinity pairs was incorrect. -/
theorem exists_bounded_pointwise_solution
    (ψ : MonotoneWeight) {f1 f2 tau : ℂ → ℂ}
    (hnorm : ∀ z ∈ unitDisk, rowNorm f1 f2 z ≤ 1)
    (hpoint : ∀ z ∈ unitDisk, ‖tau z‖ ≤ Phi ψ (rowNorm f1 f2 z))
    (hnz : ∀ z ∈ unitDisk, f1 z ≠ 0 ∨ f2 z ≠ 0) :
    ∃ g1 g2 : ℂ → ℂ,
      (∀ z ∈ unitDisk, f1 z * g1 z + f2 z * g2 z = tau z) ∧
      (∀ z ∈ unitDisk, ‖g1 z‖ ≤ ψ 0) ∧
      (∀ z ∈ unitDisk, ‖g2 z‖ ≤ ψ 0) := by
  let D : ℂ → ℝ := fun z => rowNorm f1 f2 z ^ 2
  let g1 : ℂ → ℂ := fun z => tau z * (starRingEnd ℂ) (f1 z) / (D z : ℂ)
  let g2 : ℂ → ℂ := fun z => tau z * (starRingEnd ℂ) (f2 z) / (D z : ℂ)
  have hd : ∀ z ∈ unitDisk, 0 < D z := by
    intro z hz
    exact sq_pos_of_pos (rowNorm_pos (hnz z hz))
  have ht : ∀ z ∈ unitDisk, ‖tau z‖ ≤ D z * ψ 0 :=
    fun z hz => (hpoint z hz).trans (phi_le_sq_mul_zero ψ (rowNorm_pos (hnz z hz)) (hnorm z hz))
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · intro z hz
    have hdc : (D z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (hd z hz))
    change f1 z * (tau z * (starRingEnd ℂ) (f1 z) / (D z : ℂ)) +
      f2 z * (tau z * (starRingEnd ℂ) (f2 z) / (D z : ℂ)) = tau z
    calc _ = tau z * (f1 z * (starRingEnd ℂ) (f1 z) + f2 z * (starRingEnd ℂ) (f2 z)) /
          (D z : ℂ) := by ring
         _ = tau z := by
          rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
            ← Complex.ofReal_add, ← rowNorm_sq]
          change tau z * (D z : ℂ) / (D z : ℂ) = tau z
          field_simp
  · intro z hz
    change ‖tau z * (starRingEnd ℂ) (f1 z) / (D z : ℂ)‖ ≤ ψ 0
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd z hz),
      div_le_iff₀ (hd z hz)]
    have hf : ‖f1 z‖ ≤ 1 := (rowNorm_ge_first f1 f2 z).trans (hnorm z hz)
    calc ‖tau z‖ * ‖f1 z‖ ≤ (D z * ψ 0) * ‖f1 z‖ :=
            mul_le_mul_of_nonneg_right (ht z hz) (norm_nonneg _)
         _ ≤ (D z * ψ 0) * 1 :=
            mul_le_mul_of_nonneg_left hf (mul_nonneg (hd z hz).le (ψ.nonneg 0 le_rfl))
         _ = ψ 0 * D z := by ring
  · intro z hz
    change ‖tau z * (starRingEnd ℂ) (f2 z) / (D z : ℂ)‖ ≤ ψ 0
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd z hz),
      div_le_iff₀ (hd z hz)]
    have hf : ‖f2 z‖ ≤ 1 := (rowNorm_ge_second f1 f2 z).trans (hnorm z hz)
    calc ‖tau z‖ * ‖f2 z‖ ≤ (D z * ψ 0) * ‖f2 z‖ :=
            mul_le_mul_of_nonneg_right (ht z hz) (norm_nonneg _)
         _ ≤ (D z * ψ 0) * 1 :=
            mul_le_mul_of_nonneg_left hf (mul_nonneg (hd z hz).le (ψ.nonneg 0 le_rfl))
         _ = ψ 0 * D z := by ring

end R427
