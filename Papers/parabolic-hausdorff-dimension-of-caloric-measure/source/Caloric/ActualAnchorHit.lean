import Caloric.ActualAnchorFiber
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Draft physical return to one fixed fiber by time five with
probability at least 2^{-12}, derived from the actual uniform
potential and the true Wiener stopping theorem. The additional
Laplace-delay estimate and scaling/clock reversal remain separate. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory Metric ProbabilityTheory

def anchorTarget (B : ℕ) (onset : ℕ→ℤ→ℝ) : Set (SpaceTime 1) :=
  anchorFiber '' anchorGoodTime B onset

theorem anchorTarget_compact (B : ℕ) (onset : ℕ→ℤ→ℝ) :
    IsCompact (anchorTarget B onset) :=
  (anchorGoodTime_compact B onset).image anchorFiber_continuous

theorem anchorFiber_support {B : ℕ} {onset : ℕ→ℤ→ℝ}
    (σ : Measure ℝ) (hσ : σ (anchorGoodTime B onset)ᶜ=0) :
    anchorFiberMeasure σ (anchorTarget B onset)ᶜ=0 := by
  unfold anchorFiberMeasure
  rw [Measure.map_apply anchorFiber_continuous.measurable
    (anchorTarget_compact B onset).isClosed.measurableSet.compl]
  apply measure_mono_null _ hσ
  intro t ht
  exact fun h=>ht ⟨t,h,rfl⟩

theorem anchorTarget_time {B : ℕ} {onset : ℕ→ℤ→ℝ} {z : SpaceTime 1}
    (hz : z∈anchorTarget B onset) : z.1=0 ∧ 1≤timeValue z.2 ∧ timeValue z.2≤5 := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨rfl,ht.1.1,ht.1.2⟩

theorem anchorFiber_origin_lower {B : ℕ} {onset : ℕ→ℤ→ℝ}
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hs : σ (anchorGoodTime B onset)ᶜ=0)
    (hσ : ∀ l v : ℝ,0<v→v≤1→(σ (Icc l (l+v))).toReal≤6*v^(3/4:ℝ)) :
    1/9≤actualPotentialReal (anchorFiberMeasure σ) (originST 1) := by
  let ν := anchorFiberMeasure σ
  letI : IsProbabilityMeasure ν := anchorFiber_prob σ
  have hG := anchorFiber_growth σ hσ
  obtain ⟨M,hM,hInt⟩ := heatSource_integrable_uniform ν (by norm_num : (1:ℝ)<3/2)
    (by norm_num : (12:ℝ≥0∞)≠⊤) (by norm_num : (0:ℝ)<1/2) hG
  have hPoint : ∀ᵐ w ∂ν,1/9≤heatSourceKernel (originST 1) w := by
    filter_upwards [ae_iff.mpr (anchorFiber_support σ hs)] with w hw
    have h := anchorTarget_time (by simpa only [not_not] using hw)
    let t := timeValue w.2
    have ht : 0<t := zero_lt_one.trans_le h.2.1
    have ht5 : t≤5 := h.2.2
    have hK : heatSourceKernel (originST 1) w=1/√(4*π*t) := by
      unfold heatSourceKernel originST
      simp only [paraMake,timeValue_make,sub_zero,h.1]
      rw [heatKernel,if_pos ht]
      norm_num only [Nat.cast_one,neg_div,Real.rpow_neg (by positivity : 0≤4*π*t),←Real.sqrt_eq_rpow,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,neg_zero,Real.exp_zero,mul_one,one_div]
      change (4*π*t)^(-(1/2:ℝ))=(√(4*π*t))⁻¹
      rw [Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow]
    rw [hK]
    have hroot : √(4*π*t)≤9 := by
      have hP := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : (0:ℝ)≤4*t)
      nlinarith [sq_sqrt (by positivity : 0≤4*π*t),sqrt_nonneg (4*π*t)]
    exact one_div_le_one_div_of_le (sqrt_pos.2 (by positivity)) hroot
  have h := integral_mono_ae (integrable_const (1/9:ℝ)) (hInt (originST 1)).1 hPoint
  simpa [actualPotentialReal] using h

/-- Literal normalized deterministic anchor success probability.
Target is the genuine intersection of the closed complements of all
separated windows on one spatial fiber; first hitting is the actual
continuous Brownian exit and takes at most five. -/
theorem actual_anchor_hit_by_five {K : ℕ} (hK : 16≤K)
    (onsets : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*anchorRad (2*K) k≤onsets k j-onsets k i) :
    let T := anchorTarget (2*K) onsets
    let Ω := Tᶜ
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p | exitTime .forward Ω (originST 1) p≤5} := by
  obtain ⟨σ,hσProb,hs,hσ⟩ := actual_anchor_time_measure hK onsets hSep
  letI := hσProb
  let ν := anchorFiberMeasure σ
  letI : IsProbabilityMeasure ν := anchorFiber_prob σ
  let T := anchorTarget (2*K) onsets
  let Ω := Tᶜ
  have hT := anchorTarget_compact (2*K) onsets
  have hΩ : IsOpen Ω := hT.isClosed.isOpen_compl
  have hsν : ν Tᶜ=0 := anchorFiber_support σ hs
  have hTN : T.Nonempty := by
    by_contra! h
    simp [h] at hsν
  have hΩC : Ωᶜ.Nonempty := by simpa [Ω] using hTN
  have hKtime : ν {w | (6:ℝ)<timeValue w.2}=0 := by
    apply measure_mono_null _ hsν
    intro w hw hwT
    have hBound := (anchorTarget_time hwT).2.2
    change (6:ℝ)<timeValue w.2 at hw
    linarith
  have hG := anchorFiber_growth σ hσ
  have hStop := actualPotential_stop_exit (wienerLaw_actual 1) ν
    (by norm_num : (1:ℝ)<3/2) (by norm_num : (12:ℝ≥0∞)≠⊤)
    (by norm_num : (0:ℝ)<1/2) hG hΩ hΩC
    (by simp [Ω] : T⊆Ωᶜ) hsν (T:=6) (by norm_num) hKtime
  let μ := caloricMeasure (wienerMeasure 1) .forward Ω (originST 1)
  have hU := anchorFiber_potential_upper σ hσ
  have hL := anchorFiber_origin_lower σ hs hσ
  have hμFin : IsFiniteMeasure μ := by unfold μ caloricMeasure;infer_instance
  letI := hμFin
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform ν (by norm_num : (1:ℝ)<3/2)
    (by norm_num : (12:ℝ≥0∞)≠⊤) (by norm_num : (0:ℝ)<1/2) hG
  have hUv : Integrable (actualPotentialReal ν) μ :=
    Integrable.of_bound (actualPotential_continuous ν (by norm_num : (1:ℝ)<3/2)
      (by norm_num : (12:ℝ≥0∞)≠⊤) (by norm_num : (0:ℝ)<1/2) hG).aestronglyMeasurable _
      (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (hI w).2.1];exact hU w)
  have hUp := integral_mono hUv (integrable_const (257:ℝ)) hU
  simp only [integral_const,smul_eq_mul] at hUp
  change actualPotentialReal ν (originST 1)=∫ w,actualPotentialReal ν w ∂μ at hStop
  have hMass : 1/4096≤(μ univ).toReal := by
    rw [←hStop] at hUp
    change actualPotentialReal ν (originST 1)≤(μ univ).toReal*257 at hUp
    linarith [hL]
  have hE : (1/4096:ℝ≥0∞)≤μ univ := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact (by norm_num [ENNReal.ofReal_div_of_pos] : (1/4096:ℝ≥0∞)=ENNReal.ofReal (1/4096)) ▸ ENNReal.ofReal_le_ofReal hMass
  have hFin : finiteExitSet .forward Ω (originST 1)⊆
      {p | exitTime .forward Ω (originST 1) p≤5} := by
    intro p hp
    have hAt := (exitTime_isLeast hΩ hp).1
    have hAtT : trajectory .forward (originST 1) p
      (exitTime .forward Ω (originST 1) p).toNNReal∈T := by
      simpa only [hitTimes,mem_setOf_eq,Ω,mem_compl_iff,not_not] using hAt
    have ht := (anchorTarget_time hAtT).2.2
    change timeValue (trajectory .forward (originST 1) p
      (exitTime .forward Ω (originST 1) p).toNNReal).2≤5 at ht
    rw [trajectory_origin_forward] at ht
    have ht' : (exitTime .forward Ω (originST 1) p).toReal≤5 := by
      simpa [paraMake,ENNReal.coe_toNNReal_eq_toReal] using ht
    exact (ENNReal.toReal_le_toReal hp (by norm_num)).mp (by simpa using ht')
  change _≤wienerMeasure 1 {p | exitTime .forward Ω (originST 1) p≤5}
  unfold μ at hE
  rw [caloricMeasure_total (wienerMeasure 1) hΩ (originST 1)] at hE
  exact hE.trans (measure_mono hFin)

end Caloric.Actual
