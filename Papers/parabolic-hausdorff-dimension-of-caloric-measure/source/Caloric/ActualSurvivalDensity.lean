import Caloric.ActualSurvivingHeat
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual nonnegative surviving density, with pointwise domination
and upper semicontinuity in positive time obtained from Fatou and the
true measure-law inequality. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def heatWeight {n : ℕ} (x : Spatial n) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel x t)

theorem heatKernel_posTime_continuousAt {n : ℕ} (z : Spatial n×ℝ) (ht : 0<z.2) :
    ContinuousAt (fun w=>heatKernel w.1 w.2) z := by
  let g (w : Spatial n×ℝ) :=
    (4*π*w.2)^(-(n:ℝ)/2)*exp (-‖w.1‖^2/(4*w.2))
  have hbase : ContinuousAt (fun w : Spatial n×ℝ=>4*π*w.2) z :=
    (continuous_const.mul continuous_snd).continuousAt
  have hg1 : ContinuousAt (fun w : Spatial n×ℝ=>(4*π*w.2)^(-(n:ℝ)/2)) z :=
    hbase.rpow_const (Or.inl (by positivity))
  have hnorm : ContinuousAt (fun w : Spatial n×ℝ=>-‖w.1‖^2) z :=
    (continuous_fst.norm.pow 2).neg.continuousAt
  have hden : ContinuousAt (fun w : Spatial n×ℝ=>4*w.2) z :=
    (continuous_const.mul continuous_snd).continuousAt
  have hg2 := (hnorm.div hden (by positivity)).rexp
  have hg : ContinuousAt g z := hg1.mul hg2
  have hEq : (fun w=>heatKernel w.1 w.2)=ᶠ[𝓝 z]g := by
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt ht] with w hw
    simp [heatKernel,g,hw]
  exact hg.congr_of_eventuallyEq hEq

theorem heatWeight_posTime_continuousAt {n : ℕ} (z : Spatial n×ℝ) (ht : 0<z.2) :
    ContinuousAt (fun w=>heatWeight w.1 w.2) z :=
  ENNReal.continuous_ofReal.continuousAt.comp (heatKernel_posTime_continuousAt z ht)

theorem heatWeight_lowerSemicontinuous {n : ℕ} :
    LowerSemicontinuous (fun z : Spatial n×ℝ=>heatWeight z.1 z.2) := by
  intro z
  by_cases ht:0<z.2
  · exact (heatWeight_posTime_continuousAt z ht).lowerSemicontinuousAt
  · intro a ha
    simp [heatWeight,heatKernel,ht] at ha

theorem exitConvolution_lowerSemicontinuous {n : ℕ} (μ : Measure (SpaceTime n)) :
    LowerSemicontinuous (fun z : Spatial n×ℝ=>exitConvolution μ z.2 z.1) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro z
  unfold exitConvolution
  have hw (w : SpaceTime n) :
      heatWeight (z.1-w.1) (z.2-timeValue w.2)≤liminf
        (fun u : Spatial n×ℝ=>heatWeight (u.1-w.1) (u.2-timeValue w.2)) (𝓝 z) := by
    have h : Continuous (fun u : Spatial n×ℝ=>(u.1-w.1,u.2-timeValue w.2)) := by fun_prop
    exact (heatWeight_lowerSemicontinuous.comp h).le_liminf z
  apply (lintegral_mono hw).trans
  apply lintegral_liminf_le
  intro u
  exact ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub (continuous_timeValue.comp continuous_snd).measurable)))

def survivalPositionLaw {n : ℕ} (P : Measure (SpatialPath n)) (c : Clock)
    (Ω : Set (SpaceTime n)) (z : SpaceTime n) (t : ℝ≥0) : Measure (Spatial n) :=
  Measure.map (physicalPos (0:Spatial n) t) (P.restrict (exitBefore c Ω z t)ᶜ)

def survivingHeatWeight {n : ℕ} (μ : Measure (SpaceTime n)) (t : ℝ) (y : Spatial n) :=
  heatWeight y t-exitConvolution μ t y

theorem heatWeight_measurable {n : ℕ} (t : ℝ) : Measurable (fun y : Spatial n=>heatWeight y t) :=
  ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp (measurable_id.prodMk measurable_const))

theorem exitConvolution_ae_le_heatWeight {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    exitConvolution (elapsedExitMeasure P c Ω z) (t:ℝ)≤ᵐ[volume]
      fun y=>heatWeight y (t:ℝ) := by
  letI := hP.probability
  let μ := elapsedExitMeasure P c Ω z
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  have hmeas : Measurable (physicalPos (0:Spatial n) t) :=
    physicalPos_variable_measurable _ measurable_const
  have he := exitedPositionLaw_eq_convolution hP (c:=c) hΩ hC hz ht
  have hw := freePosition_heatLaw hP (0:Spatial n) ht
  have hle := Measure.map_mono (Measure.restrict_le_self : P.restrict (exitBefore c Ω z t)≤P) hmeas
  change Measure.map (physicalPos (0:Spatial n) t) _≤Measure.map (physicalPos (0:Spatial n) t) _ at hle
  rw [he] at hle
  change (volume : Measure (Spatial n)).withDensity (exitConvolution μ (t:ℝ))≤
    Measure.map (fun p : SpatialPath n=>(0:Spatial n)+√(2:ℝ) • p t) P at hle
  rw [hw] at hle
  have hle' : (volume : Measure (Spatial n)).withDensity (exitConvolution μ (t:ℝ))≤
    volume.withDensity (fun y=>heatWeight y (t:ℝ)) := by simpa [heatWeight] using hle
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (exitConvolution_measurable _)
  intro E hE hfin
  exact (by simpa [withDensity_apply _ hE] using hle' E)

theorem survivalPositionLaw_eq_density {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    survivalPositionLaw P c Ω z t=
      (volume : Measure (Spatial n)).withDensity
        (survivingHeatWeight (elapsedExitMeasure P c Ω z) (t:ℝ)) := by
  letI := hP.probability
  let μ := elapsedExitMeasure P c Ω z
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let A := exitBefore c Ω z t
  let U := physicalPos (0:Spatial n) t
  let Q := Measure.map U (P.restrict A)
  let R := Measure.map U (P.restrict Aᶜ)
  have hA : MeasurableSet A := exitBefore_measurable hΩ z t
  have hU : Measurable U := physicalPos_variable_measurable _ measurable_const
  have he : Q=volume.withDensity (exitConvolution μ (t:ℝ)) := exitedPositionLaw_eq_convolution hP hΩ hC hz ht
  have hw : Measure.map U P=(volume : Measure (Spatial n)).withDensity (fun y=>heatWeight y (t:ℝ)) := by
    change Measure.map (fun p : SpatialPath n=>(0:Spatial n)+√(2:ℝ) • p t) P=_
    simpa [heatWeight] using freePosition_heatLaw hP (0:Spatial n) ht
  letI : IsFiniteMeasure Q := inferInstance
  letI : IsFiniteMeasure ((volume : Measure (Spatial n)).withDensity (exitConvolution μ (t:ℝ))) := he ▸ inferInstance
  have hsum : R+Q=Measure.map U P := by
    unfold R Q
    rw [←Measure.map_add _ _ hU,add_comm,Measure.restrict_add_restrict_compl hA]
  have hsub : R=Measure.map U P-Q := by rw [←hsum,Measure.add_sub_cancel]
  change R=volume.withDensity (fun y=>heatWeight y (t:ℝ)-exitConvolution μ (t:ℝ) y)
  rw [hsub,he,hw]
  symm
  exact Measure.withDensity_sub_of_le (exitConvolution_measurable _) (exitConvolution_ae_le_heatWeight hP hΩ hC hz ht)

set_option maxHeartbeats 800000 in
/-- Upgrade the genuine a.e. convolution domination to every spatial
point using continuity of W and lower semicontinuity of the actual
convolution. In particular the latter is finite at every positive
time. This is the manuscript's pointwise convention, not a chosen
version of a density. -/
theorem exitConvolution_le_heatWeight {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) (y : Spatial n) :
    exitConvolution (elapsedExitMeasure P c Ω z) (t:ℝ) y≤heatWeight y (t:ℝ) := by
  let μ := elapsedExitMeasure P c Ω z
  let W (y : Spatial n) := heatWeight y (t:ℝ)
  let C := exitConvolution μ (t:ℝ)
  let A (y : Spatial n) : Spatial n×ℝ := (y,(t:ℝ))
  let B (w : Spatial n×ℝ) := heatWeight w.1 w.2
  have hA : Continuous A := continuous_id.prodMk continuous_const
  have hw : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hB : ContinuousAt B (A y) := heatWeight_posTime_continuousAt (y,(t:ℝ)) (by exact_mod_cast ht)
    change ContinuousAt (B∘A) y
    exact hB.comp hA.continuousAt
  let K (w : Spatial n×ℝ) := exitConvolution μ w.2 w.1
  have hK : LowerSemicontinuous K := exitConvolution_lowerSemicontinuous μ
  have hc : LowerSemicontinuous C := by
    change LowerSemicontinuous (K∘A)
    exact hK.comp hA
  let E : Set (Spatial n) := {y | W y<C y}
  have hE : IsOpen E := isOpen_iff_mem_nhds.mpr (fun x hx=>by
    change W x<C x at hx
    obtain ⟨r,hr₁,hr₂⟩ := exists_between hx
    filter_upwards [hw.continuousAt.eventually_lt_const hr₁,hc x r hr₂] with w h₁ h₂
    exact h₁.trans h₂)
  have hnull : (volume : Measure (Spatial n)) E=0 := by
    have h := exitConvolution_ae_le_heatWeight hP (c:=c) hΩ hC hz ht
    have hAE : ∀ᵐ w ∂(volume : Measure (Spatial n)),w∉E := h.mono (fun w hw=>not_lt_of_ge hw)
    simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp hAE
  by_contra! hn
  exact (hE.measure_pos (volume : Measure (Spatial n)) ⟨y,hn⟩).ne' hnull

def survivingHeatReal {n : ℕ} (μ : Measure (SpaceTime n)) (t : ℝ) (y : Spatial n) : ℝ :=
  heatKernel y t-(exitConvolution μ t y).toReal

theorem survivingHeatReal_bounds {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) (y : Spatial n) :
    0≤survivingHeatReal (elapsedExitMeasure P c Ω z) (t:ℝ) y ∧
      survivingHeatReal (elapsedExitMeasure P c Ω z) (t:ℝ) y≤heatKernel y (t:ℝ) := by
  have h := exitConvolution_le_heatWeight hP (c:=c) hΩ hC hz ht y
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change (exitConvolution (elapsedExitMeasure P c Ω z) (t:ℝ) y).toReal≤
    (ENNReal.ofReal (heatKernel y (t:ℝ))).toReal at h'
  rw [ENNReal.toReal_ofReal (heatKernel_nonneg _ _)] at h'
  exact ⟨sub_nonneg.mpr h',sub_le_self _ ENNReal.toReal_nonneg⟩

/-- Actual upper semicontinuity of the real surviving kernel at every
positive-time point, including deterministic exit times. This is not
an a.e. choice of density. -/
theorem survivingHeatReal_usc {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (w : Spatial n×ℝ) (hw : 0<w.2) :
    UpperSemicontinuousAt (fun u : Spatial n×ℝ=>
      survivingHeatReal (elapsedExitMeasure P c Ω z) u.2 u.1) w := by
  let μ := elapsedExitMeasure P c Ω z
  let C (u : Spatial n×ℝ) := exitConvolution μ u.2 u.1
  let W (u : Spatial n×ℝ) := heatKernel u.1 u.2
  have hFin (u : Spatial n×ℝ) (hu : 0<u.2) : C u≠∞ := by
    let t : ℝ≥0 := ⟨u.2,hu.le⟩
    have ht : 0<t := by exact_mod_cast hu
    have h := exitConvolution_le_heatWeight hP (c:=c) hΩ hC hz ht u.1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  change UpperSemicontinuousAt (fun u=>W u-(C u).toReal) w
  intro a ha
  let δ := (a-(W w-(C w).toReal))/3
  have hδ : 0<δ := by dsimp [δ];linarith
  have hW : ∀ᶠ u in 𝓝 w,W u<W w+δ :=
    (heatKernel_posTime_continuousAt w hw).eventually_lt_const (by linarith)
  have hT : ∀ᶠ u in 𝓝 w,0<u.2 := continuous_snd.continuousAt.eventually_const_lt hw
  have hC' : ∀ᶠ u in 𝓝 w,(C w).toReal-δ < (C u).toReal := by
    by_cases h : 0≤(C w).toReal-δ
    · let q := ENNReal.ofReal ((C w).toReal-δ)
      have hq : q<C w := (ENNReal.ofReal_lt_iff_lt_toReal h (hFin w hw)).2 (by linarith)
      have hL : LowerSemicontinuous C := exitConvolution_lowerSemicontinuous μ
      filter_upwards [hL w q hq,hT] with u hu hut
      exact (ENNReal.ofReal_lt_iff_lt_toReal h (hFin u hut)).1 hu
    · exact Eventually.of_forall (fun u=>(lt_of_not_ge h).trans_le ENNReal.toReal_nonneg)
  filter_upwards [hW,hC'] with u hwu hcu
  change W u-(C u).toReal<a
  dsimp [δ] at hwu hcu
  linarith

end Caloric.Actual
