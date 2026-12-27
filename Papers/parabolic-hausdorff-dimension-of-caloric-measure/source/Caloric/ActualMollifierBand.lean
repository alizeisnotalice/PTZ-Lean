import Caloric.ActualMollifier
import Caloric.ActualSourceFubini
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual smoothed Green function and first-exit source, pointwise
bounds on the ε-neighborhood of the compact contact carrier. Actual
positive source convolution and literal Green convolution. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace Convolution
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def ordinaryGreen {n : ℕ} (μ : Measure (SpaceTime n)) (z : Spatial n×ℝ) :=
  if 0<z.2 then actualG μ (paraMake z) else 0

def actualSmoothGreen {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (z : Spatial n×ℝ) :=
  ∫ y,ordinaryGreen μ y*actualMollifier n ε (z-y)

def actualSmoothV {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (z : Spatial n×ℝ) :=
  actualSmoothGreen μ ε z+ε^4

def actualSmoothF {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (z : Spatial n×ℝ) :=
  ∫ y,actualMollifier n ε (z-paraValue y) ∂μ

theorem ordinaryGreen_measurable {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ] :
    Measurable (ordinaryGreen μ) := by
  have hG := survivingHeatReal_joint_measurable (μ:=μ)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (hG.comp continuous_paraMake.measurable) measurable_const

theorem ordinaryGreen_bounds {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω) (z : Spatial n×ℝ) :
    0≤ordinaryGreen (elapsedExitMeasure P .forward Ω (originST n)) z ∧
      ordinaryGreen (elapsedExitMeasure P .forward Ω (originST n)) z≤heatKernel z.1 z.2 := by
  by_cases ht:0<z.2
  · let t : ℝ≥0 := ⟨z.2,ht.le⟩
    have H := survivingHeatReal_bounds hP (c:=.forward) hΩ hΩC hz (t:=t) ht z.1
    change 0≤survivingHeatReal (elapsedExitMeasure P .forward Ω (originST n)) z.2 z.1 ∧
      survivingHeatReal (elapsedExitMeasure P .forward Ω (originST n)) z.2 z.1≤heatKernel z.1 z.2 at H
    simpa [ordinaryGreen,ht,actualG,paraMake] using H
  · simp [ordinaryGreen,heatKernel,ht]

theorem ordinaryGreen_locallyIntegrable {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω) :
    LocallyIntegrable (ordinaryGreen (elapsedExitMeasure P .forward Ω (originST n))) volume := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hKs := hK.image (continuous_snd : Continuous (fun z : Spatial n×ℝ=>z.2))
  obtain ⟨a,ha⟩ := hKs.bddBelow
  obtain ⟨b,hb⟩ := hKs.bddAbove
  let q (z : Spatial n×ℝ) := (Icc a b).indicator (fun _ : ℝ=>1:ℝ→ℝ) z.2
  have hq : Measurable q := (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  have hB : ∀ z,‖q z‖≤1 := by
    intro z
    by_cases hh:z.2∈Icc a b <;> simp [q,hh]
  have hS : ∀ z,z.2∉Icc a b → q z=0 := fun z hz=>indicator_of_notMem hz _
  have hI := (physical_heat_window_integrable ((0,0):Spatial n×ℝ)
    zero_le_one q hq hB hS).1
  refine Integrable.mono' hI.integrableOn
    ((ordinaryGreen_measurable (μ:=μ)).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
  have ht : z.2∈Prod.snd '' K := ⟨z,hzK,rfl⟩
  have htz : z.2∈Icc a b := ⟨ha ht,hb ht⟩
  have hqz : q z=1 := indicator_of_mem htz _
  have H := ordinaryGreen_bounds hP hΩ hΩC hz z
  simpa [Real.norm_of_nonneg H.1,hqz,shiftedPhysicalHeat] using H.2

theorem actualSmoothV_contDiff {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (μ : Measure (SpaceTime n)) (hG : LocallyIntegrable (ordinaryGreen μ) volume) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (actualSmoothV μ ε) := by
  have h := (actualMollifier_compact hε).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hG (actualMollifier_contDiff n ε)
  change ContDiff ℝ (↑(⊤:ℕ∞)) (fun z=>actualSmoothGreen μ ε z) at h
  exact h.add contDiff_const

theorem actualSmoothGreen_integrand_integrable {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (μ : Measure (SpaceTime n)) (hG : LocallyIntegrable (ordinaryGreen μ) volume)
    (z : Spatial n×ℝ) :
    Integrable (fun y=>ordinaryGreen μ y*actualMollifier n ε (z-y)) :=
  (actualMollifier_compact hε).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hG (actualMollifier_contDiff n ε).continuous z

theorem actualSmoothF_integrable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) (z : Spatial n×ℝ) :
    Integrable (fun y=>actualMollifier n ε (z-paraValue y)) μ := by
  obtain ⟨C,hC,hbound⟩ := actualMollifier_bound n
  have hm : Measurable (fun y=>actualMollifier n ε (z-paraValue y)) :=
    (actualMollifier_contDiff n ε).continuous.measurable.comp
      (measurable_const.sub continuous_paraValue.measurable)
  exact Integrable.mono' (integrable_const (C*(ε^(n+2))⁻¹)) hm.aestronglyMeasurable
    (ae_of_all _ (fun y=>by
      rw [Real.norm_of_nonneg (actualMollifier_nonneg hε _)]
      exact hbound ε hε _))

theorem actualSmoothF_nonneg {n : ℕ} (μ : Measure (SpaceTime n)) {ε : ℝ} (hε : 0<ε)
    (z : Spatial n×ℝ) :
    0≤actualSmoothF μ ε z := integral_nonneg (fun y=>actualMollifier_nonneg hε _)

theorem actualSmoothV_positive {n : ℕ} (μ : Measure (SpaceTime n)) {ε : ℝ} (hε : 0<ε)
    (hG : ∀ z,0≤ordinaryGreen μ z) (z : Spatial n×ℝ) :
    0<actualSmoothV μ ε z := by
  have h : 0≤actualSmoothGreen μ ε z :=
    integral_nonneg (fun y=>mul_nonneg (hG _) (actualMollifier_nonneg hε _))
  exact add_pos_of_nonneg_of_pos h (pow_pos hε 4)

theorem actualMollifier_shift_mass {n : ℕ} {ε : ℝ} (hε : 0<ε) (z : Spatial n×ℝ) :
    (∫ y,actualMollifier n ε (z-y))=1 := by
  letI : (volume : Measure (Spatial n×ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure (Spatial n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  letI : (volume : Measure (Spatial n×ℝ)).IsNegInvariant := ⟨by
    rw [Measure.neg_def]
    simpa [neg_one_smul,abs_inv,abs_neg_one_pow] using Measure.map_addHaar_smul
      (volume : Measure (Spatial n×ℝ)) (r:=(-1:ℝ)) (by norm_num)⟩
  rw [integral_sub_left_eq_self (actualMollifier n ε) (volume : Measure (Spatial n×ℝ)) z,actualMollifier_integral hε]

theorem actualMollifier_reverse_shift_mass {n : ℕ} {ε : ℝ} (hε : 0<ε) (z : Spatial n×ℝ) :
    (∫ y,actualMollifier n ε (y-z))=1 := by
  letI : (volume : Measure (Spatial n×ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure (Spatial n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  letI : (volume : Measure (Spatial n×ℝ)).IsAddRightInvariant := ⟨fun a=>by
    simpa [add_comm] using map_add_left_eq_self (volume : Measure (Spatial n×ℝ)) a⟩
  rw [integral_sub_right_eq_self (μ:=(volume : Measure (Spatial n×ℝ))) (actualMollifier n ε) z,actualMollifier_integral hε]

theorem actualMollifier_source_support {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (z : Spatial n×ℝ) (y : SpaceTime n) :
    actualMollifier n ε (z-paraValue y)≠0 → dist (paraMake z) y<ε := by
  intro h
  have h' := actualMollifier_support_radius hε h
  rw [parabolic_dist]
  exact max_lt_iff.mpr ⟨h'.1,(sqrt_abs_lt_iff hε).2 h'.2⟩

theorem actualSmoothF_global_bound {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε C : ℝ} (hε : 0<ε) (hC : 0<C)
    (hB : ∀ z,actualMollifier n ε z≤C*(ε^(n+2))⁻¹) (z : Spatial n×ℝ) :
    actualSmoothF μ ε z≤(μ univ).toReal*(C*(ε^(n+2))⁻¹) := by
  calc
    _≤∫ _ : SpaceTime n,C*(ε^(n+2))⁻¹ ∂μ :=
      integral_mono (actualSmoothF_integrable μ hε z) (integrable_const _) (fun y=>hB _)
    _=_ := by simp [measureReal_def,smul_eq_mul]

theorem actualSmoothF_contact_band {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s C D ε : ℝ} (hε : 0<ε) (hC : 0<C) (hD : 0<D)
    (hB : ∀ z,actualMollifier n ε z≤C*(ε^(n+2))⁻¹)
    (z₀ : SpaceTime n) (z : Spatial n×ℝ)
    (hd : dist (paraMake z) z₀<ε)
    (hMass : μ (ball z₀ (2*ε))≤ENNReal.ofReal (D*(2*ε)^s)) :
    actualSmoothF μ ε z≤(C*D*(2:ℝ)^s)*ε^(s-((n+2:ℕ):ℝ)) := by
  let A := ball z₀ (2*ε)
  let f (y : SpaceTime n) := actualMollifier n ε (z-paraValue y)
  have hzero : ∀ y∉A,f y=0 := by
    intro y hy
    by_contra hf
    have hdist := actualMollifier_source_support hε z y hf
    have h := dist_triangle y (paraMake z) z₀
    rw [dist_comm y (paraMake z)] at h
    exact hy (by change dist y z₀<2*ε;linarith)
  have he : (∫ y,f y ∂μ)=∫ y in A,f y ∂μ := by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      change f y=A.indicator f y
      by_cases hy:y∈A
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy,hzero y hy])
  have hmass' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  rw [ENNReal.toReal_ofReal (by positivity : 0≤D*(2*ε)^s)] at hmass'
  change (∫ y,f y ∂μ)≤_
  rw [he]
  calc
    _≤∫ _ in A,C*(ε^(n+2))⁻¹ ∂μ :=
      integral_mono (actualSmoothF_integrable μ hε z).integrableOn (integrable_const _) (fun y=>hB _)
    _=(μ A).toReal*(C*(ε^(n+2))⁻¹) := by simp [measureReal_def,smul_eq_mul]
    _≤(D*(2*ε)^s)*(C*(ε^(n+2))⁻¹) := mul_le_mul_of_nonneg_right hmass' (by positivity)
    _=_ := by
      rw [Real.mul_rpow (by norm_num) hε.le,←Real.rpow_natCast ε (n+2),
        ←Real.rpow_neg hε.le]
      calc
        _=(C*D*(2:ℝ)^s)*(ε^s*ε^(-((n+2:ℕ):ℝ))) := by ring
        _=_ := by rw [←Real.rpow_add hε] <;> ring

/-- Actual Green mollification near contact is bounded at exponent
s−n; the epsilon^4 stabilizer is strictly smaller for ε≤1. -/
theorem actualSmoothV_contact_band {n : ℕ} (μ : Measure (SpaceTime n))
    {ε α C : ℝ} (hε : 0<ε) (he1 : ε≤1) (hα : 0<α) (hα4 : α≤4)
    (hC : 0≤C) (hG : LocallyIntegrable (ordinaryGreen μ) volume)
    (z₀ : SpaceTime n) (z : Spatial n×ℝ) (hd : dist (paraMake z) z₀<ε)
    (hGreen : ∀ w∈ball z₀ (2*ε),ordinaryGreen μ (paraValue w)≤C*(2*ε)^α) :
    actualSmoothV μ ε z≤(C*(2:ℝ)^α+1)*ε^α := by
  have hpoint : ∀ y : Spatial n×ℝ,
      ordinaryGreen μ y*actualMollifier n ε (z-y)≤
        (C*(2*ε)^α)*actualMollifier n ε (z-y) := by
    intro y
    by_cases hy:actualMollifier n ε (z-y)=0
    · simp [hy]
    · have hdist := actualMollifier_source_support hε z (paraMake y) (by simpa using hy)
      have h := dist_triangle (paraMake y) (paraMake z) z₀
      rw [dist_comm (paraMake y) (paraMake z)] at h
      have H := hGreen (paraMake y) (by change dist (paraMake y) z₀<2*ε;linarith)
      have H' : ordinaryGreen μ y≤C*(2*ε)^α := by simpa using H
      exact mul_le_mul_of_nonneg_right H' (actualMollifier_nonneg hε _)
  have hi : Integrable (fun y=>actualMollifier n ε (z-y)) := by
    have hc : Continuous (fun y : Spatial n×ℝ=>actualMollifier n ε (z-y)) :=
      (actualMollifier_contDiff n ε).continuous.comp (continuous_const.sub continuous_id)
    have hC' := (actualMollifier_compact hε).comp_homeomorph
      (Homeomorph.subLeft z)
    exact hc.integrable_of_hasCompactSupport hC'
  have hM : actualSmoothGreen μ ε z≤C*(2*ε)^α := by
    calc
      _≤∫ y,(C*(2*ε)^α)*actualMollifier n ε (z-y) := integral_mono
        (actualSmoothGreen_integrand_integrable hε μ hG z) (hi.const_mul _) hpoint
      _=_ := by rw [integral_const_mul,actualMollifier_shift_mass hε,mul_one]
  have he4 : ε^4≤ε^α := by
    calc _=ε^(4:ℝ) := by norm_num
         _≤_ := Real.rpow_le_rpow_of_exponent_ge hε he1 hα4
  unfold actualSmoothV
  rw [add_mul,one_mul]
  exact add_le_add (hM.trans_eq (by rw [Real.mul_rpow (by norm_num) hε.le];ring)) he4

end Caloric.Actual
