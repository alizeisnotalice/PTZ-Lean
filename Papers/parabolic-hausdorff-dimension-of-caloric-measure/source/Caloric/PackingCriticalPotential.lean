import Caloric.ActualPotentialStop

/-! Actual critical source potentials. The proof reuses the verified
finite-grid loss and DCT argument, with the sole supercritical input
replaced by its precise consequence: uniform vanishing of the
local *actual heat kernel* integrals. This is proved for the packing
construction separately, not assumed in its theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def CriticalHeatTail {n : ℕ} (μ : Measure (SpaceTime n)) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ r>0, ∀ z : SpaceTime n,
    (∫⁻ w in ball z r, ENNReal.ofReal (heatSourceKernel z w) ∂μ) ≤ ENNReal.ofReal ε

theorem critical_heatSource_integrable_uniform {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ) :
    ∃ M : ℝ,0≤M ∧ ∀ z : SpaceTime n,Integrable (heatSourceKernel z) μ ∧
      0≤actualPotentialReal μ z ∧ actualPotentialReal μ z≤M := by
  obtain ⟨r,hr,hsmall⟩ := hTail 1 (by norm_num)
  let B := (1:ℝ≥0∞)+ENNReal.ofReal (heatDecayConstant n/r^n)*μ univ
  have hB : B≠∞ := by unfold B;finiteness
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro z
  let f := heatSourceKernel z
  let g (w : SpaceTime n) := ENNReal.ofReal (f w)
  have hfar : ∀ᵐ w ∂μ.restrict (ball z r)ᶜ,g w≤ENNReal.ofReal (heatDecayConstant n/r^n) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
    have hd : r≤dist w z := le_of_not_gt hw
    exact ENNReal.ofReal_le_ofReal (heatSource_far_bound hr hd)
  have hb : (∫⁻ w,g w ∂μ)≤B := by
    rw [←lintegral_add_compl g measurableSet_ball]
    apply add_le_add
    · simpa using hsmall z
    · calc
        _≤∫⁻ _ in (ball z r)ᶜ,ENNReal.ofReal (heatDecayConstant n/r^n) ∂μ := lintegral_mono_ae hfar
        _=ENNReal.ofReal (heatDecayConstant n/r^n)*μ (ball z r)ᶜ := by simp
        _≤_ := mul_le_mul_right (measure_mono (subset_univ _)) _
  have hfin : Integrable f μ := by
    refine ⟨(heatSourceKernel_measurable z).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he : (fun w=>ENNReal.ofReal ‖f w‖)=g := by
      funext w
      unfold f g
      rw [Real.norm_of_nonneg (heatSourceKernel_nonneg z w)]
    rw [he]
    exact hb.trans_lt (lt_top_iff_ne_top.mpr hB)
  refine ⟨hfin,?_ ,?_⟩
  · exact integral_nonneg (heatSourceKernel_nonneg z)
  · have hI := ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ (heatSourceKernel_nonneg z))
    have h := ENNReal.toReal_mono hB (hI.trans_le hb)
    simpa [actualPotentialReal,f,ENNReal.toReal_ofReal (integral_nonneg (heatSourceKernel_nonneg z))] using h


theorem critical_actualPotential_continuous {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ) :
    Continuous (actualPotentialReal μ) := by
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  have hInt (z : SpaceTime n) := (hI z).1
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := hTail (ε/8) (by positivity)
  let A := ball z (r/2)
  let U₁ (y : SpaceTime n) := ∫ w in A,heatSourceKernel y w ∂μ
  let U₂ (y : SpaceTime n) := ∫ w in Aᶜ,heatSourceKernel y w ∂μ
  have hsplit (y : SpaceTime n) : U₁ y+U₂ y=actualPotentialReal μ y :=
    integral_add_compl measurableSet_ball (hInt y)
  have hnear (y : SpaceTime n) (hy : dist y z<r/4) : 0≤U₁ y ∧ U₁ y≤ε/8 := by
    have hsub : A⊆ball y r := by
      intro w hw
      have hd : dist w z<r/2 := hw
      have hd' : dist z y<r/4 := by rw [dist_comm];exact hy
      exact (dist_triangle w z y).trans_lt (by linarith)
    have hbound : (∫⁻ w in A,ENNReal.ofReal (heatSourceKernel y w) ∂μ)≤ENNReal.ofReal (ε/8) :=
      (lintegral_mono_set hsub).trans (hsmall y)
    have hIntA : Integrable (heatSourceKernel y) (μ.restrict A) := (hInt y).integrableOn
    have he : ENNReal.ofReal (U₁ y)=∫⁻ w in A,ENNReal.ofReal (heatSourceKernel y w) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hIntA (ae_of_all _ (heatSourceKernel_nonneg y))
    exact ⟨integral_nonneg (heatSourceKernel_nonneg y),
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (he.trans_le hbound)⟩
  have hzsmall := hnear z (by rw [dist_self];positivity)
  let B : ℝ := heatDecayConstant n/(r/4)^n
  have hB : 0≤B := by unfold B;exact div_nonneg (heatDecayConstant_pos _).le (by positivity)
  have hU₂ : ContinuousAt U₂ z := by
    unfold U₂ ContinuousAt
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>B)
    · exact Eventually.of_forall (fun y=>(heatSourceKernel_measurable y).aestronglyMeasurable)
    · filter_upwards [ball_mem_nhds z (show 0<r/4 by positivity)] with y hy
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      have hy' : dist y z<r/4 := hy
      have hd : r/2≤dist w z := le_of_not_gt hw
      have hw' : r/4≤dist w y := by linarith [dist_triangle w y z]
      rw [Real.norm_of_nonneg (heatSourceKernel_nonneg y w)]
      exact heatSource_far_bound (by positivity) hw'
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      have hd : r/2≤dist w z := le_of_not_gt hw
      have hn : z≠w := (dist_pos.mp ((half_pos hr).trans_le hd)).symm
      exact (heatSourceKernel_continuousAt hn).tendsto
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hU₂ (ε/2) (by positivity)
  refine ⟨min δ (r/4),lt_min hδ (by positivity),?_⟩
  intro y hy
  have hdy := hδ' (hy.trans_le (min_le_left _ _))
  have hynear := hnear y (hy.trans_le (min_le_right _ _))
  rw [Real.dist_eq,←hsplit y,←hsplit z]
  rw [Real.dist_eq] at hdy
  apply abs_lt.mpr
  have hdy' := abs_lt.mp hdy
  constructor <;> linarith [hynear.1,hynear.2,hzsmall.1,hzsmall.2,hdy'.1,hdy'.2]

/-- The actual real potential is a bounded continuous test at each
fixed time, so it can be fed directly to the proved deterministic
Markov receiver. The bound and continuity derive from genuine
uniform Frostman growth, not hypotheses about the potential. -/
def critical_potentialBCF {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ) (t : ℝ) :
    BoundedContinuousFunction (Spatial n) ℝ := by
  let h := critical_heatSource_integrable_uniform μ hTail
  let M := Classical.choose h
  have hM := Classical.choose_spec h
  let f (x : Spatial n) := actualPotentialReal μ (paraMake (x,t))
  have hf : Continuous f := by
    exact (critical_actualPotential_continuous μ hTail).comp
      (continuous_paraMake.comp (continuous_id.prodMk continuous_const))
  exact BoundedContinuousFunction.ofNormedAddCommGroup f hf M (fun x=>by
    have hbound := hM.2 (paraMake (x,t))
    change ‖actualPotentialReal μ (paraMake (x,t))‖≤M
    rw [Real.norm_of_nonneg hbound.2.1]
    exact hbound.2.2)

@[simp] theorem critical_potentialBCF_apply {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ) (t : ℝ) (x : Spatial n) :
    critical_potentialBCF μ hTail t x=actualPotentialReal μ (paraMake (x,t)) := rfl


theorem critical_actualPotential_real_loss {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ)
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) :
    actualPotentialReal μ (paraMake (x,t))=
      heatTest (critical_potentialBCF μ hTail (t+(h:ℝ))) x h+
        ∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ := by
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  let φ := critical_potentialBCF μ hTail (t+(h:ℝ))
  let F (p : SpatialPath n) := φ (physicalPos x h p)
  have hFm : Measurable F := φ.continuous.measurable.comp (physicalPos_variable_measurable x measurable_const)
  have hFi : Integrable F (wienerMeasure n) := Integrable.of_bound hFm.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  have hFp (p : SpatialPath n) : 0≤F p := by
    unfold F φ
    rw [critical_potentialBCF_apply]
    exact (hI _).2.1
  have hK : Integrable (heatSourceKernel (paraMake (x,t))) μ := (hI _).1
  have hL := futurePotential_loss (μ:=μ) x t hh
  have hA : ENNReal.ofReal (actualPotentialReal μ (paraMake (x,t)))=futurePotentialWeight μ x t :=
    actualPotentialReal_ofReal μ _ hK
  have hB (p : SpatialPath n) : ENNReal.ofReal (F p)=
      futurePotentialWeight μ (physicalPos x h p) (t+(h:ℝ)) := by
    unfold F φ
    rw [critical_potentialBCF_apply]
    exact actualPotentialReal_ofReal μ _ (hI _).1
  have hD : (∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ)=
      ENNReal.ofReal (∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hK.integrableOn
      (ae_of_all _ (heatSourceKernel_nonneg _))).symm
  rw [←hA] at hL
  simp_rw [←hB] at hL
  rw [←ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hFp),hD] at hL
  have hnonF : 0≤∫ p,F p ∂wienerMeasure n := integral_nonneg hFp
  have hnonD : 0≤∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ :=
    integral_nonneg (heatSourceKernel_nonneg _)
  rw [←ENNReal.ofReal_add hnonF hnonD] at hL
  have hL' := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_ofReal (hI _).2.1,ENNReal.toReal_ofReal (add_nonneg hnonF hnonD)] at hL'
  exact hL'

/-- The same true intervening positive source defect has a real bound
of order h^(3/2) uniformly away from the source carrier. -/
theorem critical_actualPotential_real_passed_source_bound {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (hTail : CriticalHeatTail μ)
    {K : Set (SpaceTime n)} (hK : μ Kᶜ=0)
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) {δ : ℝ} (hδ : 0<δ)
    (hsmall : √(h:ℝ)<δ) (hsep : ∀ w∈K,δ≤dist w (paraMake (x,t))) :
    0≤(∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ) ∧
      (∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ)≤
        (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  let A := passedSource (n:=n) t h
  have hbound := futurePotential_passed_source_bound μ hK x t hh hδ hsmall hsep
  have hFi : Integrable (heatSourceKernel (paraMake (x,t))) (μ.restrict A) := (hI _).1.integrableOn
  have hnon : 0≤(∫ w in A,heatSourceKernel (paraMake (x,t)) w ∂μ) := integral_nonneg (heatSourceKernel_nonneg _)
  refine ⟨hnon,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ (heatSourceKernel_nonneg _))
  change ENNReal.ofReal (∫ w in A,heatSourceKernel (paraMake (x,t)) w ∂μ)=
      ∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ at he
  have h' := ENNReal.toReal_mono (by finiteness) (he.trans_le hbound)
  rw [ENNReal.toReal_ofReal hnon,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (heatTailConstant_pos _).le (by positivity)) (by positivity))] at h'
  exact h'


theorem critical_actualPotential_preExit_step {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] (hTail : CriticalHeatTail μ)
    {Ω K : Set (SpaceTime n)} (hΩC : Ωᶜ.Nonempty) (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0)
    {δ : ℝ} (hδ : 0<δ) (u : ℝ≥0) {h : ℝ≥0} (hh : 0<h) (hsmall : √(h:ℝ)<δ) :
    let A := preExitEvent (innerDistanceDomain Ω δ) u
    0≤(∫ p in A,actualPotentialPath μ u p-actualPotentialPath μ (u+h) p ∂P) ∧
    (∫ p in A,actualPotentialPath μ u p-actualPotentialPath μ (u+h) p ∂P)≤
      (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
  letI := hP.probability
  let D := innerDistanceDomain Ω δ
  let A := preExitEvent D u
  let φ := critical_potentialBCF μ hTail ((u:ℝ)+(h:ℝ))
  let U := actualPotentialPath μ u
  let V := actualPotentialPath μ (u+h)
  let H (p : SpatialPath n) := heatTest φ (physicalPos 0 u p) h
  let E := (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal
  have hE : 0≤E := by
    unfold E
    exact mul_nonneg (div_nonneg (mul_nonneg (heatTailConstant_pos _).le (by positivity)) (by positivity)) ENNReal.toReal_nonneg
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  have hUF (t : ℝ≥0) : Integrable (actualPotentialPath μ t) P := by
    have hpos : Measurable (physicalPos (0:Spatial n) t) := physicalPos_variable_measurable _ measurable_const
    let F (x : Spatial n) := actualPotentialReal μ (paraMake (x,(t:ℝ)))
    have hF : Measurable F := (critical_actualPotential_continuous μ hTail).measurable.comp
      (continuous_paraMake.measurable.comp (measurable_id.prodMk measurable_const))
    have hm : Measurable (actualPotentialPath μ t) := by
      change Measurable (F∘physicalPos (0:Spatial n) t)
      exact hF.comp hpos
    exact Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ (fun p=>by
      have hbound := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
      unfold actualPotentialPath
      rw [Real.norm_of_nonneg hbound.2.1]
      exact hbound.2.2))
  have hU : Integrable U P := hUF u
  have hV : Integrable V P := hUF (u+h)
  have hH : Integrable H P := by
    let F (w : Spatial n×ℝ≥0) := heatTest φ w.1 w.2
    let g (p : SpatialPath n) := (physicalPos 0 u p,h)
    have hF : Measurable F := (heatTest_continuous φ).measurable
    have hg : Measurable g := (physicalPos_variable_measurable _ measurable_const).prodMk measurable_const
    have hm : Measurable H := by change Measurable (F∘g);exact hF.comp hg
    exact Integrable.of_bound hm.aestronglyMeasurable ‖φ‖ (ae_of_all _ fun _=>heatTest_norm_le _ _ _)
  have hD : IsOpen D := innerDistanceDomain_open Ω δ
  have hDC : Dᶜ.Nonempty := hΩC.mono (compl_subset_compl.mpr (innerDistanceDomain_subset Ω hδ.le))
  have hA : MeasurableSet A := preExitEvent_measurable hD u
  have hEq : (∫ p in A,V p ∂P)=∫ p in A,H p ∂P := by
    let B := (pastHitEvent .forward D (originST n) u)ᶜ
    have hB : MeasurableSet B := (pastHitEvent_measurable _ _ _ _).compl
    have he := preExitEvent_actual_past hD hDC u
    change A=coordPast u ⁻¹' B at he
    rw [he]
    have hm := deterministic_markov_heatTest hP (0:Spatial n) u hh φ hB
    simpa [V,H,φ,physicalPos,actualPotentialPath] using hm
  have hLoss (p : SpatialPath n) (hp : p∈A) : 0≤U p-H p ∧ U p-H p≤E := by
    have hsep := preExitEvent_distance hK hp
    have ha := critical_actualPotential_real_loss μ hTail (physicalPos (0:Spatial n) u p) (u:ℝ) hh
    have hb := critical_actualPotential_real_passed_source_bound μ hTail hμK
      (physicalPos (0:Spatial n) u p) (u:ℝ) hh hδ hsmall hsep
    change U p=H p+_ at ha
    constructor
    · linarith [hb.1]
    · unfold E
      linarith [hb.2]
  have hDiff : (∫ p in A,U p-V p ∂P)=∫ p in A,U p-H p ∂P := by
    rw [integral_sub hU.integrableOn hV.integrableOn,
      integral_sub hU.integrableOn hH.integrableOn,hEq]
  change 0≤(∫ p in A,U p-V p ∂P) ∧ (∫ p in A,U p-V p ∂P)≤E
  rw [hDiff]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hA] with p hp
    exact (hLoss p hp).1
  · calc
      _≤∫ _ in A,E ∂P := by
        apply integral_mono_ae (hU.integrableOn.sub hH.integrableOn) (integrable_const _)
        filter_upwards [ae_restrict_mem hA] with p hp
        exact (hLoss p hp).2
      _=E*(P A).toReal := by simp [integral_const,Measure.real,mul_comm]
      _≤E := mul_le_of_le_one_right hE (by
        have hp : P A≤1 := (measure_mono (subset_univ _)).trans_eq (measure_univ : P univ=1)
        simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠∞) hp)


theorem critical_potentialPath_variable_measurable {n : ℕ} (μ : Measure (SpaceTime n))
    [IsFiniteMeasure μ] (hTail : CriticalHeatTail μ)
    {T : SpatialPath n→ℝ≥0} (hT : Measurable T) :
    Measurable (fun p=>actualPotentialPath μ (T p) p) := by
  let A (p : SpatialPath n) := (physicalPos 0 (T p) p,(T p:ℝ))
  have hA : Measurable A := (physicalPos_variable_measurable _ hT).prodMk
    (NNReal.continuous_coe.measurable.comp hT)
  let F (z : Spatial n×ℝ) := actualPotentialReal μ (paraMake z)
  have hF : Measurable F := (critical_actualPotential_continuous μ hTail).measurable.comp continuous_paraMake.measurable
  change Measurable (F∘A)
  exact hF.comp hA

theorem critical_potentialPath_time_continuous {n : ℕ} (μ : Measure (SpaceTime n))
    [IsFiniteMeasure μ] (hTail : CriticalHeatTail μ) (p : SpatialPath n) :
    Continuous (fun t=>actualPotentialPath μ t p) := by
  let A (t : ℝ≥0) := (physicalPos 0 t p,(t:ℝ))
  have hA : Continuous A := by
    unfold A physicalPos
    exact (continuous_const.add (p.continuous.const_smul (√(2:ℝ)))).prodMk NNReal.continuous_coe
  let F (z : Spatial n×ℝ) := actualPotentialReal μ (paraMake z)
  have hF : Continuous F := (critical_actualPotential_continuous μ hTail).comp continuous_paraMake
  change Continuous (F∘A)
  exact hF.comp hA

/-- Actual optional-stopping identity at every finite horizon and
true first exit from a positive-distance interior. The finite-grid
errors go to zero; continuity and the actual capped-exit convergence
pass to the exact random time. -/
theorem critical_actualPotential_inner_capped_stop {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] (hTail : CriticalHeatTail μ)
    {Ω K : Set (SpaceTime n)} (hΩC : Ωᶜ.Nonempty) (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0)
    {δ : ℝ} (hδ : 0<δ) {T : ℝ≥0} (hT : 0<T) :
    actualPotentialReal μ (originST n)=
      ∫ p : SpatialPath n,actualPotentialPath μ
        (cappedExitTime .forward (innerDistanceDomain Ω δ) (originST n) p T) p ∂P := by
  letI := hP.probability
  let D := innerDistanceDomain Ω δ
  have hD : IsOpen D := innerDistanceDomain_open Ω δ
  let A (N : ℕ) (p : SpatialPath n) := exitGridApprox .forward D (originST n) T N p
  let F (N : ℕ) (p : SpatialPath n) := actualPotentialPath μ (A N p) p
  let S (p : SpatialPath n) := cappedExitTime .forward D (originST n) p T
  let U (p : SpatialPath n) := actualPotentialPath μ (S p) p
  let U₀ := actualPotentialReal μ (originST n)
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  have hBound (p : SpatialPath n) (t : ℝ≥0) : ‖actualPotentialPath μ t p‖≤M := by
    have h := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
    unfold actualPotentialPath
    rw [Real.norm_of_nonneg h.2.1]
    exact h.2.2
  have hInt (L : SpatialPath n→ℝ≥0) (hm : Measurable L) : Integrable (fun p=>actualPotentialPath μ (L p) p) P :=
    Integrable.of_bound (critical_potentialPath_variable_measurable μ hTail hm).aestronglyMeasurable M
      (ae_of_all _ fun p=>hBound p (L p))
  have hConv : Tendsto (fun N=>∫ p,F N p ∂P) atTop (𝓝 (∫ p,U p ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall (fun N=>(critical_potentialPath_variable_measurable μ hTail
        (exitGridApprox_measurable hD (originST n) T N)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun N=>ae_of_all _ (fun p=>hBound p (A N p)))
    · exact integrable_const _
    · exact ae_of_all _ fun p=>(critical_potentialPath_time_continuous μ hTail p).continuousAt.tendsto.comp
        (exitGridApprox_tendsto_capped hT p)
  have h0 : (∫ p : SpatialPath n,actualPotentialPath μ 0 p ∂P)=U₀ := by
    have hAE : (fun p=>actualPotentialPath μ 0 p)=ᵐ[P] (fun _=>U₀) := by
      filter_upwards [wiener_zero_ae hP] with p hp
      simp [actualPotentialPath,physicalPos,hp,U₀,originST]
    rw [integral_congr_ae hAE,integral_const]
    simp
  let J (N j : ℕ) (p : SpatialPath n) :=
    (preExitEvent D (exitGridTime T N j)).indicator
      (fun p=>actualPotentialPath μ (exitGridTime T N j) p-
        actualPotentialPath μ (exitGridTime T N (j+1)) p) p
  have hJInt (N j : ℕ) : Integrable (J N j) P :=
    ((hInt _ measurable_const).sub (hInt _ measurable_const)).indicator
      (preExitEvent_measurable hD _)
  have hTel (N : ℕ) (p : SpatialPath n) :
      (∑ j∈Finset.range (N+1),J N j p)=actualPotentialPath μ 0 p-F N p := by
    let k := exitGridIndex .forward D (originST n) T N p
    have hk := exitGridIndex_le_cap .forward D (originST n) T N p
    have he := grid_telescope (fun j=>-actualPotentialPath μ (exitGridTime T N j) p) (N+1) k hk
    calc
      _=∑ j∈Finset.range (N+1),if j<k then
          -actualPotentialPath μ (exitGridTime T N (j+1)) p+
            actualPotentialPath μ (exitGridTime T N j) p else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≤N := by have hh := Finset.mem_range.mp hj;omega
        have hbefore := exitGrid_before_index (c:=.forward) (Ω:=D) (z:=originST n) hT hj' p
        by_cases h:j<k
        · rw [if_pos h]
          have hm : p∈preExitEvent D (exitGridTime T N j) := hbefore.mp h
          unfold J
          rw [indicator_of_mem hm]
          ring
        · rw [if_neg h]
          have hm : p∉preExitEvent D (exitGridTime T N j) := fun hp=>h (hbefore.mpr hp)
          unfold J
          rw [indicator_of_notMem hm]
      _=actualPotentialPath μ 0 p-F N p := by
        have h' : (∑ j∈Finset.range (N+1),if j<k then
          -actualPotentialPath μ (exitGridTime T N (j+1)) p+
            actualPotentialPath μ (exitGridTime T N j) p else 0)=
            -actualPotentialPath μ (exitGridTime T N k) p-(-actualPotentialPath μ (exitGridTime T N 0) p) := by
          simpa only [sub_neg_eq_add] using he
        rw [h',exitGridTime_zero]
        unfold F A exitGridApprox k
        ring
  have hsum (N : ℕ) : (∑ j∈Finset.range (N+1),∫ p,J N j p ∂P)=U₀-∫ p,F N p ∂P := by
    rw [←integral_finsetSum _ (fun j _=>hJInt N j)]
    simp_rw [hTel]
    rw [integral_sub (hInt _ measurable_const) (hInt _ (exitGridApprox_measurable hD (originST n) T N)),h0]
  let B (N : ℕ) := ((N:ℝ)+1)*((heatTailConstant n*(√(gridStep T N:ℝ))^3/δ^(n+3))*(μ univ).toReal)
  have hsmall : ∀ᶠ N in atTop,√(gridStep T N:ℝ)<δ := by
    have h := (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp (gridStep_tendsto T)
    simpa using h.eventually_lt_const (by simpa using hδ)
  have hbound : ∀ᶠ N in atTop,0≤U₀-∫ p,F N p ∂P ∧ U₀-∫ p,F N p ∂P≤B N := by
    filter_upwards [hsmall] with N hsmallN
    have hh := gridStep_pos hT N
    have hsums (j : ℕ) : 0≤(∫ p,J N j p ∂P) ∧ (∫ p,J N j p ∂P)≤
        (heatTailConstant n*(√(gridStep T N:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
      unfold J
      rw [integral_indicator (preExitEvent_measurable hD _),←gridTime_add_step]
      exact critical_actualPotential_preExit_step hP μ hTail hΩC hK hμK hδ (exitGridTime T N j) hh hsmallN
    rw [←hsum]
    constructor
    · exact Finset.sum_nonneg (fun j _=>(hsums j).1)
    · refine (Finset.sum_le_sum (fun j hj=>(hsums j).2)).trans_eq ?_
      simp [B,nsmul_eq_mul]
  have hB : Tendsto B atTop (𝓝 0) := by
    have hE : B=(fun N : ℕ=>((N:ℝ)+1)*(√(gridStep T N:ℝ))^3*
        (heatTailConstant n/δ^(n+3)*(μ univ).toReal)) := by
      funext N
      unfold B
      ring
    rw [hE]
    simpa using (gridStep_cubic_total_tendsto T).mul_const (heatTailConstant n/δ^(n+3)*(μ univ).toReal)
  have hDiff : Tendsto (fun N=>U₀-∫ p,F N p ∂P) atTop (𝓝 0) :=
    squeeze_zero' (hbound.mono fun _ h=>h.1) (hbound.mono fun _ h=>h.2) hB
  have hh := tendsto_nhds_unique (tendsto_const_nhds.sub hConv) hDiff
  exact sub_eq_zero.mp hh


theorem critical_actualPotential_capped_stop {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] (hTail : CriticalHeatTail μ)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0) {T : ℝ≥0} (hT : 0<T) :
    actualPotentialReal μ (originST n)=
      ∫ p : SpatialPath n,actualPotentialPath μ (cappedExitTime .forward Ω (originST n) p T) p ∂P := by
  letI := hP.probability
  let D (j : ℕ) := innerDistanceDomain Ω (interiorScale j)
  let A (j : ℕ) (p : SpatialPath n) := cappedExitTime .forward (D j) (originST n) p T
  let S (p : SpatialPath n) := cappedExitTime .forward Ω (originST n) p T
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform μ hTail
  have hBound (p : SpatialPath n) (t : ℝ≥0) : ‖actualPotentialPath μ t p‖≤M := by
    have h := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
    unfold actualPotentialPath
    rw [Real.norm_of_nonneg h.2.1]
    exact h.2.2
  let F (j : ℕ) := ∫ p : SpatialPath n,actualPotentialPath μ (A j p) p ∂P
  have hConv : Tendsto F atTop (𝓝 (∫ p,actualPotentialPath μ (S p) p ∂P)) := by
    unfold F
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall (fun j=>(critical_potentialPath_variable_measurable μ hTail
        (cappedExitTime_measurable (innerDistanceDomain_open Ω _) (originST n) T)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun j=>ae_of_all _ fun p=>hBound p (A j p))
    · exact integrable_const _
    · exact ae_of_all _ fun p=>(critical_potentialPath_time_continuous μ hTail p).continuousAt.tendsto.comp
        (cappedExitTime_inner_tendsto hΩ hΩC (originST n) p T)
  have hEq : F=fun _=>actualPotentialReal μ (originST n) := by
    funext j
    exact (critical_actualPotential_inner_capped_stop hP μ hTail hΩC hK hμK (interiorScale_pos j) hT).symm
  rw [hEq] at hConv
  exact tendsto_nhds_unique tendsto_const_nhds hConv


theorem critical_actualPotential_stop_exit {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (ν : Measure (SpaceTime n)) [IsFiniteMeasure ν] (hTail : CriticalHeatTail ν)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hK : K⊆Ωᶜ) (hνK : ν Kᶜ=0) {T : ℝ≥0} (hT : 0<T)
    (hTime : ν {w | (T:ℝ)<timeValue w.2}=0) :
    actualPotentialReal ν (originST n)=
      ∫ w,actualPotentialReal ν w ∂caloricMeasure P .forward Ω (originST n) := by
  letI := hP.probability
  let z := originST n
  let A := finiteExitSet .forward Ω z
  let F (p : SpatialPath n) := actualPotentialPath ν (cappedExitTime .forward Ω z p T) p
  let V (p : SpatialPath n) := actualPotentialReal ν (exitPoint .forward Ω z p)
  have h := critical_actualPotential_capped_stop hP ν hTail hΩ hΩC hK hνK hT
  change actualPotentialReal ν z=∫ p,F p ∂P at h
  rw [h]
  unfold caloricMeasure
  rw [integral_map (exitPoint_measurable hΩ z).aemeasurable
    (critical_actualPotential_continuous ν hTail).measurable.aestronglyMeasurable]
  change (∫ p,F p ∂P)=∫ p in A,V p ∂P
  rw [←integral_indicator (finiteExitSet_measurable hΩ z)]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>by
    by_cases hf:p∈A
    · rw [indicator_of_mem hf]
      by_cases he : exitTime .forward Ω z p≤(T:ℝ≥0∞)
      · have hc : cappedExitTime .forward Ω z p T=(exitTime .forward Ω z p).toNNReal := by
          unfold cappedExitTime
          rw [min_eq_left he]
        unfold F V
        rw [hc]
        unfold exitPoint actualPotentialPath
        exact congrArg (actualPotentialReal ν) (trajectory_origin_forward p _).symm
      · have hc : cappedExitTime .forward Ω z p T=T := by
          unfold cappedExitTime
          rw [min_eq_right (le_of_not_ge he),ENNReal.toNNReal_coe]
        have hτ : (T:ℝ)≤(exitTime .forward Ω z p).toReal := by
          exact (by simpa using ENNReal.toReal_mono hf (le_of_not_ge he))
        have hV : V p=0 := by
          unfold V exitPoint
          rw [trajectory_origin_forward]
          exact actualPotential_zero_after ν hTime _ (by simpa [paraMake,ENNReal.coe_toNNReal_eq_toReal] using hτ)
        unfold F actualPotentialPath
        rw [hc,hV]
        exact actualPotential_zero_after ν hTime _ (by simp [paraMake])
    · rw [indicator_of_notMem hf]
      have htop : exitTime .forward Ω z p=∞ := by
        by_contra! htop
        exact hf htop
      have hc : cappedExitTime .forward Ω z p T=T := by
        unfold cappedExitTime
        rw [htop,min_eq_right le_top,ENNReal.toNNReal_coe]
      unfold F actualPotentialPath
      rw [hc]
      exact actualPotential_zero_after ν hTime _ (by simp [paraMake]))


end Caloric.Actual
