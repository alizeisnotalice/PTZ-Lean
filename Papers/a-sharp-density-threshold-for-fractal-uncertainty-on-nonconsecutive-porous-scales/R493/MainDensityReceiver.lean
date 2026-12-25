import R493.DensityTransfer
import R493.WeightMass
import R493.ChainBudget
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def dyadicLength (i : ℕ) : ℝ := ((2:ℝ)^i)⁻¹

lemma dyadicLength_pos (i : ℕ) : 0 < dyadicLength i := by unfold dyadicLength; positivity
lemma dyadicLength_step (i : ℕ) : dyadicLength (i+1)=dyadicLength i/2 := by
  unfold dyadicLength
  rw [pow_succ,mul_inv]
  ring
lemma dyadicLength_int (i : ℕ) : dyadicLength i=(2:ℝ)^(-(i:ℤ)) := by
  simp [dyadicLength,zpow_neg]

/-- Actual good-window contraction proposition. This is an explicitly
labelled analytic receiver to be proved from physical holes and BF. -/
def ActualWindowCapture (d : ℕ) (ν : ℝ) (K L : ℕ) (q : ℝ) : Prop :=
  ∀ (N : ℕ) (X Y : Set (DVec d)) (A B : Finset ℕ), GoodScales ν N X Y A B →
    MeasurableSet X → MeasurableSet Y → X.Nonempty → ∀ f : ActualL2 d, FreqSupport f Y →
    ∀ i ∈ enoughInWindow A B K L,
      weightedMass X (dyadicLength (i+1)) f ≤ q*weightedMass X (dyadicLength i) f

lemma exponentialExponent_pos (q η : ℝ) (hq : 0 < q) (hq' : q < 1) (hη : 0 < η) :
    0 < -η*Real.log q/(4*Real.log 2) := by
  have hlog := Real.log_neg hq hq'
  have hlog2 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  exact div_pos (by nlinarith) (by positivity)

lemma q_power_to_dyadic (q η : ℝ) (N H : ℕ) (hq : 0 < q) (hq' : q < 1) (hη : 0 < η)
    (hH : η*N/2 ≤ H) :
    Real.sqrt (q^H) ≤ dyadicLength N^(-η*Real.log q/(4*Real.log 2)) := by
  have hpos := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  have hlogq := Real.log_neg hq hq'
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hq.le]
  rw [Real.rpow_def_of_pos hq,Real.rpow_def_of_pos (dyadicLength_pos _)]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (dyadicLength N) = -(N:ℝ)*Real.log 2 := by
    unfold dyadicLength
    rw [Real.log_inv,Real.log_pow]
    ring
  rw [hlog]
  have heq : (-(N:ℝ)*Real.log 2)*(-η*Real.log q/(4*Real.log 2))=
      η*N/4*Real.log q := by field_simp [hpos.ne']; ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonpos_right hH hlogq.le]

/-- Actual full-density upper statement follows from the single local
window capture, with exact power exponent, small N controlled, and no
successive cutoff of f. This theorem remains CONDITIONAL on capture. -/
theorem paper_R493_upper_from_window (hcap : ∀ d : ℕ,1 ≤ d→∀ ν : ℝ,0 < ν→ν < 1/4→
    ∃ K : ℕ,0 < K ∧ ∀ L : ℕ,0 < L→∃ q : ℝ,0 < q ∧ q < 1 ∧ ActualWindowCapture d ν K L q) :
    PaperR493Upper := by
  intro d hd ν η hν hν' hη
  obtain ⟨K,hK,hKcap⟩ := hcap d hd ν hν hν'
  obtain ⟨L,hL,hKL⟩ := density_window_exists K η hη
  obtain ⟨q,hq,hq',hqcap⟩ := hKcap L hL
  let β := -η*Real.log q/(4*Real.log 2)
  have hβ : 0 < β := exponentialExponent_pos q η hq hq' hη
  let C := Real.exp (Real.log 2*(4*K/η)*β)
  have hC : 0 < C := Real.exp_pos _
  have hC1 : 1 ≤ C := Real.one_le_exp (by
    have hlog := Real.log_pos (show 1 < (2:ℝ) by norm_num)
    positivity)
  refine ⟨C,β,hC,hβ,?_⟩
  intro a b ha ha' hb hb' hab N hN X Y hX hY A B hGood haN hbN f hf
  by_cases hne : X.Nonempty
  swap
  · have he : X=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [he]
    simp only [regionNorm,regionEnergy,Measure.restrict_empty,lintegral_zero_measure,ENNReal.toReal_zero,Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
  let G := enoughInWindow A B K L
  have hG : G ⊆ Finset.range N := by
    intro i hi
    exact hGood.1 (Finset.mem_filter.mp hi).1
  by_cases hbig : (4:ℝ)*K ≤ η*N
  · have hcard := finiteWindow_density A B N K L η a b (by omega) hL hη hGood.1 hGood.2.1 haN hbN hab hKL hbig
    let M (i : ℕ) := weightedMass X (dyadicLength i) f
    have hM : ∀ i,0 ≤ M i := fun i=>weightedMass_nonneg X (dyadicLength_pos i) f
    have hstep : ∀ i < N,M (i+1) ≤ M i := by
      intro i hi
      apply weightedMass_mono X (dyadicLength_pos (i+1))
      rw [dyadicLength_step]
      linarith [dyadicLength_pos i]
    have hgood : ∀ i ∈ G,M (i+1) ≤ q*M i :=
      fun i hi=>hqcap N X Y A B hGood hX hY hne f hf i hi
    have hsurv := finiteSurvival M G N q hq.le hG hM hstep hgood
    have hreg := regionNorm_sq_le_weightedMass hX (dyadicLength_pos N) f
    have hM0 := weightedMass_le_normSq X (dyadicLength_pos 0) f
    have hsq : (regionNorm X f)^2 ≤ q^G.card*‖f‖^2 :=
      hreg.trans (hsurv.trans (mul_le_mul_of_nonneg_left hM0 (pow_nonneg hq.le _)))
    have hnorm : regionNorm X f ≤ Real.sqrt (q^G.card)*‖f‖ := by
      have HH := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (show 0 ≤ regionNorm X f from Real.sqrt_nonneg _),Real.sqrt_mul (pow_nonneg hq.le _),Real.sqrt_sq (norm_nonneg _)] at HH
      exact HH
    rw [←dyadicLength_int]
    have hqbound := q_power_to_dyadic q η N G.card hq hq' hη hcard
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (hqbound.trans (le_mul_of_one_le_left (Real.rpow_nonneg (dyadicLength_pos N).le _) hC1)) (norm_nonneg _))
  · have hsmall : (N:ℝ) < 4*K/η := (lt_div_iff₀ hη).2 (by linarith [lt_of_not_ge hbig])
    have hCsmall : 1 ≤ C*dyadicLength N^β := by
      unfold C
      rw [Real.rpow_def_of_pos (dyadicLength_pos _),←Real.exp_add]
      apply Real.one_le_exp
      have hlog : Real.log (dyadicLength N)=-(N:ℝ)*Real.log 2 := by
        unfold dyadicLength
        rw [Real.log_inv,Real.log_pow]; ring
      rw [hlog]
      have hnon := mul_nonneg (mul_nonneg (Real.log_pos (show 1 < (2:ℝ) by norm_num)).le
        (sub_nonneg.mpr hsmall.le)) hβ.le
      nlinarith only [hnon]
    rw [←dyadicLength_int]
    exact (regionNorm_le_norm X f).trans (le_mul_of_one_le_left (norm_nonneg _) hCsmall)

end
end R493
