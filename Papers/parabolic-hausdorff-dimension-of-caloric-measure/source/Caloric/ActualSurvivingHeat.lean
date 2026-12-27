import Caloric.ActualStoppedMarkov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Literal free-minus-exited heat density. The actual first-exit
measure is expressed in elapsed coordinates. True strong Markov at
strictly earlier exits yields the measure convolution identity, then
finite-measure subtraction gives the surviving distribution. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

def elapsedExitPoint {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (p : SpatialPath n) : SpaceTime n :=
  (physicalPos (0:Spatial n) (exitTime c Ω z p).toNNReal p,
   timeMake (exitTime c Ω z p).toReal)

theorem elapsedExitPoint_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) :
    Measurable (elapsedExitPoint c Ω z) := by
  unfold elapsedExitPoint
  exact (physicalPos_variable_measurable _ (exitNNReal_measurable hΩ z)).prodMk
    (continuous_timeMake.measurable.comp (ENNReal.measurable_toReal.comp (exitTime_measurable hΩ z)))

def elapsedExitMeasure {n : ℕ} (P : Measure (SpatialPath n)) (c : Clock)
    (Ω : Set (SpaceTime n)) (z : SpaceTime n) : Measure (SpaceTime n) :=
  Measure.map (elapsedExitPoint c Ω z) (P.restrict (finiteExitSet c Ω z))

/-- Translation and clock orientation preserve the true parabolic
metric. This maps the original exit law to the elapsed exit law. -/
def elapsedCoordinate {n : ℕ} (c : Clock) (z w : SpaceTime n) : SpaceTime n :=
  (w.1-z.1,timeMake (match c with
    | .forward=>timeValue w.2-timeValue z.2
    | .backward=>timeValue z.2-timeValue w.2))

theorem elapsedCoordinate_isometry {n : ℕ} (c : Clock) (z : SpaceTime n) :
    Isometry (elapsedCoordinate c z) := by
  apply Isometry.of_dist_eq
  intro w w'
  rw [parabolic_dist,parabolic_dist]
  have hx : w.1-z.1-(w'.1-z.1)=w.1-w'.1 := by abel
  unfold elapsedCoordinate
  simp only [hx,timeValue_make]
  cases c
  · rw [show timeValue z.2-timeValue w.2-(timeValue z.2-timeValue w'.2)=
      -(timeValue w.2-timeValue w'.2) by ring,abs_neg]
  · rw [show timeValue w.2-timeValue z.2-(timeValue w'.2-timeValue z.2)=
      timeValue w.2-timeValue w'.2 by ring]

theorem elapsedExitPoint_eq_coordinate {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) :
    elapsedExitPoint c Ω z p=elapsedCoordinate c z (exitPoint c Ω z p) := by
  unfold elapsedExitPoint elapsedCoordinate exitPoint trajectory physicalPos
  apply Prod.ext
  · simp
  · cases c <;> simp [clockTime,ENNReal.coe_toNNReal_eq_toReal]

theorem elapsedExitMeasure_eq_map {n : ℕ} (P : Measure (SpatialPath n)) (c : Clock)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n) :
    elapsedExitMeasure P c Ω z=Measure.map (elapsedCoordinate c z) (caloricMeasure P c Ω z) := by
  unfold elapsedExitMeasure caloricMeasure
  rw [Measure.map_map (elapsedCoordinate_isometry c z).continuous.measurable (exitPoint_measurable hΩ z)]
  congr 1
  funext p
  exact elapsedExitPoint_eq_coordinate _ _ _ _

def exitBefore {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) : Set (SpatialPath n) := {p | exitTime c Ω z p<(t:ℝ≥0∞)}

theorem exitBefore_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) :
    MeasurableSet (exitBefore c Ω z t) :=
  measurableSet_lt (exitTime_measurable hΩ z) measurable_const

def mixedAfterExit {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) (w : SpatialPath n×SpatialPath n) : Spatial n :=
  let τ := (exitTime c Ω z w.1).toNNReal
  physicalPos (0:Spatial n) τ w.1+√(2:ℝ) • w.2 (t-τ)

theorem mixedAfterExit_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) :
    Measurable (mixedAfterExit c Ω z t) := by
  let T (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
  have hT : Measurable T := exitNNReal_measurable hΩ z
  have hpos : Measurable (fun w : SpatialPath n×SpatialPath n=>physicalPos (0:Spatial n) (T w.1) w.1) :=
    (physicalPos_variable_measurable _ hT).comp measurable_fst
  have heval : Measurable (fun w : SpatialPath n×SpatialPath n=>w.2 (t-T w.1)) :=
    (show Measurable (fun p : SpatialPath n×ℝ≥0=>p.1 p.2) from continuous_eval.measurable).comp
      (measurable_snd.prodMk (measurable_const.sub (hT.comp measurable_fst)))
  exact hpos.add (heval.const_smul (√(2:ℝ)))

/-- Physical position distribution of paths that exit strictly before
t equals the distribution obtained by adjoining an independent
canonical Brownian continuation after the actual random exit. -/
theorem exitedPositionLaw_eq_mix {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    Measure.map (physicalPos (0:Spatial n) t) (P.restrict (exitBefore c Ω z t))=
      Measure.map (mixedAfterExit c Ω z t)
        ((P.restrict (exitBefore c Ω z t)).prod (wienerMeasure n)) := by
  letI := hP.probability
  have hF : Measurable (physicalPos (0:Spatial n) t) :=
    physicalPos_variable_measurable _ measurable_const
  have hG := mixedAfterExit_measurable (c:=c) hΩ z t
  let R := P.restrict (exitBefore c Ω z t)
  let W := wienerMeasure n
  letI : IsFiniteMeasure R := inferInstance
  letI : IsFiniteMeasure W := inferInstance
  change Measure.map (physicalPos (0:Spatial n) t) R=
    Measure.map (mixedAfterExit c Ω z t) (R.prod W)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hF.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    integral_map hG.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hi : Integrable (fun w=>φ (mixedAfterExit c Ω z t w)) (R.prod W) :=
    Integrable.of_bound (φ.continuous.measurable.comp hG).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  rw [integral_prod _ hi]
  exact actual_stopped_markov_strict hP hΩ hC hz 0 ht φ

def exitConvolution {n : ℕ} (μ : Measure (SpaceTime n)) (t : ℝ) (y : Spatial n) : ℝ≥0∞ :=
  ∫⁻ w,ENNReal.ofReal (heatKernel (y-w.1) (t-timeValue w.2)) ∂μ

theorem exitConvolution_joint_measurable {n : ℕ} {μ : Measure (SpaceTime n)}
    [SFinite μ] : Measurable (fun z : Spatial n×ℝ=>exitConvolution μ z.2 z.1) := by
  let F (w : (Spatial n×ℝ)×SpaceTime n) := ENNReal.ofReal
    (heatKernel (w.1.1-w.2.1) (w.1.2-timeValue w.2.2))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    ((measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub (continuous_timeValue.measurable.comp measurable_snd.snd))))
  change Measurable (fun z=>∫⁻ w,F (z,w) ∂μ)
  exact hF.lintegral_prod_right'

theorem exitConvolution_measurable {n : ℕ} {μ : Measure (SpaceTime n)}
    [SFinite μ] (t : ℝ) : Measurable (exitConvolution μ t) := by
  let F (z : Spatial n×ℝ) := exitConvolution μ z.2 z.1
  let G (y : Spatial n) := (y,t)
  have hF : Measurable F := exitConvolution_joint_measurable
  have hG : Measurable G := measurable_id.prodMk measurable_const
  change Measurable (F∘G)
  exact hF.comp hG

theorem heatLag_density_measurable {n : ℕ} (t : ℝ) :
    Measurable (fun y : Spatial n×SpaceTime n=>
      ENNReal.ofReal (heatKernel (y.1-y.2.1) (t-timeValue y.2.2))) :=
  ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    ((measurable_fst.sub measurable_snd.fst).prodMk
      (measurable_const.sub (continuous_timeValue.measurable.comp measurable_snd.snd))))

/-- Exited position measure is the genuine heat density convolution
against the finite elapsed first-exit measure. The kernel vanishes at
zero lag and so does not subtract deterministic exits at time t. -/
theorem exitedPositionLaw_eq_convolution {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    Measure.map (physicalPos (0:Spatial n) t) (P.restrict (exitBefore c Ω z t))=
      (volume : Measure (Spatial n)).withDensity (exitConvolution (elapsedExitMeasure P c Ω z) (t:ℝ)) := by
  letI := hP.probability
  let μ := elapsedExitMeasure P c Ω z
  let R := P.restrict (exitBefore c Ω z t)
  let W := wienerMeasure n
  let T (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
  have hμ : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  letI := hμ
  letI : IsFiniteMeasure R := inferInstance
  letI : IsProbabilityMeasure W := inferInstance
  rw [exitedPositionLaw_eq_mix hP hΩ hC hz ht]
  change Measure.map (mixedAfterExit c Ω z t) (R.prod W)=volume.withDensity (exitConvolution μ (t:ℝ))
  apply Measure.ext_of_lintegral _ 
  intro f hf
  have hMix := mixedAfterExit_measurable (c:=c) hΩ z t
  rw [lintegral_map hf hMix]
  change (∫⁻ a,(f∘mixedAfterExit c Ω z t) a ∂R.prod W)=_
  rw [lintegral_prod _ (hf.comp hMix).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (exitConvolution_measurable _) hf]
  have hlocal : ∀ᵐ p ∂R,(∫⁻ q,f (mixedAfterExit c Ω z t (p,q)) ∂W)=
      ∫⁻ y,ENNReal.ofReal (heatKernel (y-physicalPos (0:Spatial n) (T p) p) (t-T p:ℝ≥0))*f y := by
    filter_upwards [ae_restrict_mem (exitBefore_measurable hΩ z t)] with p hp
    change exitTime c Ω z p<(t:ℝ≥0∞) at hp
    have hf' : exitTime c Ω z p≠∞ := ne_top_of_lt hp
    have hTp : T p<t := by
      rw [←ENNReal.coe_toNNReal hf'] at hp
      exact_mod_cast hp
    have hu : 0<t-T p := tsub_pos_of_lt hTp
    let x := physicalPos (0:Spatial n) (T p) p
    have hm : Measurable (fun q : SpatialPath n=>x+√(2:ℝ) • q (t-T p)) :=
      physicalPos_variable_measurable x measurable_const
    change (∫⁻ q,f (x+√(2:ℝ) • q (t-T p)) ∂W)=_
    rw [←lintegral_map hf hm]
    change (∫⁻ y,f y ∂Measure.map (fun q : SpatialPath n=>x+√(2:ℝ) • q (t-T p)) (wienerMeasure n))=_
    rw [freePosition_heatLaw (wienerLaw_actual n) x hu]
    exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp
      (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))) hf
  change (∫⁻ p,∫⁻ q,f (mixedAfterExit c Ω z t (p,q)) ∂W ∂R)=
    ∫⁻ y,exitConvolution μ (t:ℝ) y*f y
  rw [lintegral_congr_ae hlocal]
  have he : (∫⁻ y,exitConvolution μ (t:ℝ) y*f y)=
      ∫⁻ w,∫⁻ y,ENNReal.ofReal (heatKernel (y-w.1) (t-timeValue w.2))*f y ∂volume ∂μ := by
    have hE (y : Spatial n) : exitConvolution μ (t:ℝ) y*f y=
        ∫⁻ w,ENNReal.ofReal (heatKernel (y-w.1) ((t:ℝ)-timeValue w.2))*f y ∂μ := by
      unfold exitConvolution
      exact (lintegral_mul_const (f y) (ENNReal.measurable_ofReal.comp
          (heatKernel_measurable.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub (continuous_timeValue.measurable.comp measurable_snd)))))).symm
    simp_rw [hE]
    exact lintegral_lintegral_swap
      (((heatLag_density_measurable (n:=n) (t:ℝ)).mul (hf.comp measurable_fst)).aemeasurable)
  rw [he]
  unfold μ elapsedExitMeasure
  have hinner : Measurable (fun w : SpaceTime n=>∫⁻ y : Spatial n,
      ENNReal.ofReal (heatKernel (y-w.1) ((t:ℝ)-timeValue w.2))*f y) :=
    ((heatLag_density_measurable (n:=n) (t:ℝ)).mul (hf.comp measurable_fst)).lintegral_prod_left'
  rw [lintegral_map hinner (elapsedExitPoint_measurable hΩ z)]
  -- Extend the strict preterminal event to all finite exits using
  -- the literal zero kernel on nonpositive time-lag.
  let H (p : SpatialPath n) := ∫⁻ y,ENNReal.ofReal
      (heatKernel (y-physicalPos (0:Spatial n) (T p) p) ((t:ℝ)-(exitTime c Ω z p).toReal))*f y
  have heq : (∫⁻ p,∫⁻ y,ENNReal.ofReal (heatKernel (y-physicalPos (0:Spatial n) (T p) p) (t-T p:ℝ≥0))*f y ∂volume ∂R)
      =∫⁻ p,H p ∂R := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (exitBefore_measurable hΩ z t)] with p hp
    change exitTime c Ω z p<(t:ℝ≥0∞) at hp
    have hf' : exitTime c Ω z p≠∞ := ne_top_of_lt hp
    have hTp : T p≤t := by
      have hh := hp.le
      rw [←ENNReal.coe_toNNReal hf'] at hh
      exact_mod_cast hh
    unfold H
    rw [NNReal.coe_sub hTp,ENNReal.coe_toNNReal_eq_toReal]
  rw [heq]
  change (∫⁻ p in exitBefore c Ω z t,H p ∂P)=
    ∫⁻ p in finiteExitSet c Ω z,H p ∂P
  rw [←lintegral_indicator (exitBefore_measurable hΩ z t),
    ←lintegral_indicator (finiteExitSet_measurable hΩ z)]
  apply lintegral_congr
  intro p
  by_cases hp : p∈exitBefore c Ω z t
  · have hp' : p∈finiteExitSet c Ω z := ne_top_of_lt hp
    simp [hp,hp']
  · by_cases hf' : p∈finiteExitSet c Ω z
    · simp only [indicator_of_notMem hp,indicator_of_mem hf']
      symm
      unfold H
      have hle : (t:ℝ)≤(exitTime c Ω z p).toReal := by
        have hh : (t:ℝ≥0∞)≤exitTime c Ω z p := le_of_not_gt hp
        simpa using ENNReal.toReal_mono hf' hh
      simp [heatKernel,not_lt.mpr (sub_nonpos.mpr hle)]
    · simp [hp,hf']

end Caloric.Actual
