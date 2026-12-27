import Caloric.ActualPointReturn
import Caloric.ActualPairRayScalar
import Caloric.ActualAnchorGaussianCost
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! True signed free point-return law and exact Gaussian displacement
moment, independent of any later static pair, renewal clock, or compact
return construction. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral

private theorem free_return_map_restrict_ae_congr {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P:Measure α} {E F:Set α} {f g:α→β} (hE:E=ᵐ[P]F) (hf:f=ᵐ[P]g) :
    Measure.map f (P.restrict E)=Measure.map g (P.restrict F) := by
  rw [Measure.restrict_congr_set hE]
  exact Measure.map_congr (hf.filter_mono ae_restrict_le)


theorem actual_ray_tail_bound {d t:ℝ} (hd:0<d) (ht:0<t) :
    (rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) d).real (Ici t)≤d/(√π*√t) := by
  let μ := rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) d
  have hMass := actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) hd
  letI : IsProbabilityMeasure μ := ⟨hMass⟩
  have hCDF := rayHitTimeLaw_Iio_real (wienerLaw_actual 1) (0:Fin 1) hd ht
  change μ.real (Ici t)≤_
  rw [←compl_Iio,measureReal_compl measurableSet_Iio]
  change (μ univ).toReal-(μ (Iio t)).toReal≤_
  rw [hMass,ENNReal.toReal_one,hCDF]
  unfold rayCDFAnalytic
  let u := rayScale d t
  have hu : 0<u := by unfold u rayScale;positivity
  have hI : IntervalIntegrable (gaussianPDFReal 0 1) volume 0 u :=
    gaussian_unit_pdf_continuous.intervalIntegrable _ _
  have hC : ∀ z∈Icc 0 u,gaussianPDFReal 0 1 z≤(√(2*π))⁻¹ := by
    intro z hz
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one,sub_zero,mul_one]
    have hExp : exp (-z^2/2)≤1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    simpa using mul_le_mul_of_nonneg_left hExp (by positivity : 0≤(√(2*π))⁻¹)
  have hI' := intervalIntegral.integral_mono_on hu.le hI intervalIntegrable_const hC
  rw [intervalIntegral.integral_const] at hI'
  simp only [sub_zero,smul_eq_mul] at hI'
  change 1-(1-2*(∫ z in 0..u,gaussianPDFReal 0 1 z))≤_
  have hEq : 2*(u*(√(2*π))⁻¹)=d/(√π*√t) := by
    unfold u rayScale
    rw [sqrt_mul (by norm_num : (0:ℝ)≤2) t,sqrt_mul (by norm_num : (0:ℝ)≤2) π]
    have h2 : (√(2:ℝ))^2=2 := sq_sqrt (by norm_num)
    field_simp [ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 ht),
      ne_of_gt (sqrt_pos.2 (by norm_num : (0:ℝ)<2))] <;> nlinarith
  linarith

theorem actual_centered_gaussian_abs_mean {h:ℝ≥0} (hh:0<h) :
    (∫ z:ℝ,|z| ∂gaussianReal 0 (2*h))=2*√(h:ℝ)/√π := by
  let μ := gaussianReal 0 (2*h)
  have hV : (2*h:ℝ≥0)≠0 := by positivity
  have hNeg : Measure.map (fun z:ℝ=>-z) μ=μ := by
    simpa [μ] using gaussianReal_map_neg (μ:=0) (v:=2*h)
  let U: Set ℝ := Ioi 0
  let f (z:ℝ) := U.indicator (fun z:ℝ=>z) z
  have hM : MemLp (fun z:ℝ=>z) 1 μ := memLp_id_gaussianReal 1
  have hf : Integrable f μ := hM.integrable le_rfl |>.indicator measurableSet_Ioi
  have hfM : Measurable f := measurable_id.indicator measurableSet_Ioi
  have hnegI : Integrable (fun z=>f (-z)) μ := by
    have h := (integrable_map_measure hfM.aestronglyMeasurable measurable_neg.aemeasurable).1
      (by rw [hNeg];exact hf)
    exact h
  have hEq : (∫ z,f (-z) ∂μ)=∫ z,f z ∂μ := by
    rw [←integral_map measurable_neg.aemeasurable hfM.aestronglyMeasurable,hNeg]
  have hSplit : (fun z:ℝ=>|z|)=(fun z=>f z+f (-z)) := by
    funext z
    rcases lt_trichotomy z 0 with h|h|h
    · simp [f,U,h,h.not_gt,neg_pos.2 h,abs_of_neg h]
    · simp [h,f,U]
    · have h1:z∈U:=h
      have h2:-z∉U:=by change ¬0< -z;linarith
      rw [abs_of_pos h]
      unfold f
      rw [indicator_of_mem h1,indicator_of_notMem h2,add_zero]
  rw [hSplit,integral_add hf hnegI,hEq]
  have hPos : (∫ z,f z ∂μ)=√(h:ℝ)/√π := by
    rw [show (∫ z,f z ∂μ)=∫ z in Ioi 0,z ∂μ by
      exact integral_indicator measurableSet_Ioi]
    unfold μ
    rw [gaussianReal_of_var_ne_zero 0 hV,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _=>gaussianPDF_lt_top) _ measurableSet_Ioi]
    have hA : ∀ z:ℝ,(gaussianPDF 0 (2*h) z).toReal • z=
        (√(4*π*(h:ℝ)))⁻¹*(z*exp (-(1/(4*(h:ℝ)))*z^2)) := by
      intro z
      rw [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul,
        ←releaseGaussian_actual_pdf hh z]
      unfold releaseGaussian
      rw [show -(z^2)/(4*(h:ℝ))=-(1/(4*(h:ℝ)))*z^2 by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>hA z),MeasureTheory.integral_const_mul,
      positive_gaussian_first_moment (a:=1/(4*(h:ℝ))) (by positivity)]
    have hH : (0:ℝ)<h := hh
    have hRoot : √(4*π*(h:ℝ))=2*√π*√(h:ℝ) := by
      rw [sqrt_mul (by positivity : (0:ℝ)≤4*π),sqrt_mul (by norm_num : (0:ℝ)≤4) π]
      norm_num
    rw [hRoot]
    field_simp [ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 hH),hH.ne'] <;>
      nlinarith [sq_sqrt hH.le]
  rw [hPos]
  ring

lemma actual_gaussian_release_mean {h:ℝ≥0} (hh:0<h) (x:Spatial 1) :
    (∫ p,|(physicalPos x h p) 0-x 0| ∂wienerMeasure 1)=2*√(h:ℝ)/√π := by
  rw [actual_displacement_integral,actual_centered_gaussian_abs_mean hh]

lemma geometric_release_scalar {h:ℝ} (hh:0<h) (hh1:h≤1) :
    2*√h/(5*π)<1/7 := by
  have hS : √h≤1 := by simpa using Real.sqrt_le_sqrt hh1
  have hP := Real.pi_gt_three
  apply (div_lt_iff₀ (by positivity)).2
  linarith


def pointTimeLaw (x:Spatial 1) (z:SpaceTime 1) : Measure ℝ :=
  Measure.map (fun p=>(pointReturnTime x z p).toReal)
    ((wienerMeasure 1).restrict {p|pointReturnTime x z p≠⊤})

theorem pointTimeLaw_left {x:Spatial 1} {z:SpaceTime 1} (hz:z.1 0<x 0) :
    pointTimeLaw x z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (x 0-z.1 0) := by
  have h : ∀ᵐ p ∂wienerMeasure 1,pointReturnTime x z p=
      exitTime .forward (rayDomain (0:Fin 1) (x 0-z.1 0)) (rayPole 1) p := by
    exact (wiener_zero_ae (wienerLaw_actual 1)).mono (fun p hp=>ray_to_point_return hp hz)
  unfold pointTimeLaw rayHitTimeLaw
  apply free_return_map_restrict_ae_congr
  · filter_upwards [h] with p hp
    simp [hp,finiteExitSet]
  · exact h.mono (fun p hp=>congrArg ENNReal.toReal hp)

theorem pointTimeLaw_reflect (x:Spatial 1) (z:SpaceTime 1) :
    pointTimeLaw x z=pointTimeLaw (-x) (-z.1,z.2) := by
  let P := wienerMeasure 1
  let F (p:SpatialPath 1) := -p
  let A := {p:SpatialPath 1|pointReturnTime x z p≠⊤}
  let A' := {p:SpatialPath 1|pointReturnTime (-x) (-z.1,z.2) p≠⊤}
  let τ (p:SpatialPath 1) := (pointReturnTime x z p).toReal
  let τ' (p:SpatialPath 1) := (pointReturnTime (-x) (-z.1,z.2) p).toReal
  have hT : Measurable (pointReturnTime (-x) (-z.1,z.2)) :=
    exitTime_measurable (c:=.forward) (pointReturnDomain_open (-x)) (-z.1,z.2)
  have hA' : MeasurableSet A' := (measurableSet_eq_fun hT measurable_const).compl
  have hF : Measurable F := spatialPath_neg_measurable
  have hτ' : Measurable τ' := ENNReal.measurable_toReal.comp hT
  have he : F ⁻¹' A'=A := by ext p;simp [F,A,A',pointReturnTime_reflect]
  have hm : Measure.map F P=P := actual_wiener_neg (wienerLaw_actual 1)
  change Measure.map τ (P.restrict A)=Measure.map τ' (P.restrict A')
  calc
    _=Measure.map (τ' ∘ F) (P.restrict A) := by
      congr 1
      funext p
      exact congrArg ENNReal.toReal (pointReturnTime_reflect x z p).symm
    _=Measure.map τ' (Measure.map F (P.restrict A)) := (Measure.map_map hτ' hF).symm
    _=Measure.map τ' ((Measure.map F P).restrict A') := by rw [Measure.restrict_map hF hA',he]
    _=_ := by rw [hm]

theorem pointTimeLaw_right {x:Spatial 1} {z:SpaceTime 1} (hz:x 0<z.1 0) :
    pointTimeLaw x z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (z.1 0-x 0) := by
  rw [pointTimeLaw_reflect]
  have hz' : (-z.1:Spatial 1) 0<(-x:Spatial 1) 0 := by simpa using neg_lt_neg hz
  rw [pointTimeLaw_left hz']
  congr 1
  simp;ring

theorem pointReturn_tail_as_law (x:Spatial 1) (z:SpaceTime 1) (t:ℝ≥0) :
    (wienerMeasure 1) {p|(t:ℝ≥0∞)≤pointReturnTime x z p}=
      pointTimeLaw x z (Ici (t:ℝ)) := by
  let P := wienerMeasure 1
  let T := pointReturnTime x z
  have hT : Measurable T := exitTime_measurable (c:=.forward) (pointReturnDomain_open x) z
  have ht : Measurable (fun p=>(T p).toReal) := ENNReal.measurable_toReal.comp hT
  change P {p|(t:ℝ≥0∞)≤T p}=Measure.map (fun p=>(T p).toReal)
    (P.restrict {p|T p≠⊤}) (Ici (t:ℝ))
  rw [Measure.map_apply ht measurableSet_Ici,Measure.restrict_apply (ht measurableSet_Ici)]
  apply measure_congr
  filter_upwards [actual_point_return_finite x z] with p hp
  have hEq : (t:ℝ≥0∞)≤T p↔(t:ℝ)≤(T p).toReal := by
    exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hp).symm
  simp [T,hp,hEq]

theorem actual_pointReturn_tail_bound (x:Spatial 1) (z:SpaceTime 1)
    {t:ℝ≥0} (ht:0<t) :
    (wienerMeasure 1) {p|(t:ℝ≥0∞)≤pointReturnTime x z p}≤
      ENNReal.ofReal (|z.1 0-x 0|/(√π*√(t:ℝ))) := by
  rcases lt_trichotomy (z.1 0) (x 0) with h|h|h
  · rw [pointReturn_tail_as_law,pointTimeLaw_left h,abs_of_neg (sub_neg.2 h)]
    let μ := rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (x 0-z.1 0)
    letI:IsProbabilityMeasure μ := ⟨actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 h)⟩
    change μ (Ici (t:ℝ))≤_
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    convert actual_ray_tail_bound (sub_pos.2 h) (show (0:ℝ)<t from ht) using 1 <;> first | rfl | ring
  · have hz : z.1=x := by
      ext i
      have hi : i=0 := Subsingleton.elim _ _
      subst i;exact h
    have he : (wienerMeasure 1) {p|(t:ℝ≥0∞)≤pointReturnTime x z p}=0 := by
      have hE : {p|(t:ℝ≥0∞)≤pointReturnTime x z p} =ᵐ[wienerMeasure 1] (∅:Set (SpatialPath 1)) := by
        filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
        have h0 := pointReturnTime_zero hz hp
        simp [h0,show (t:ℝ≥0∞)≠0 by positivity]
      rw [measure_congr hE,measure_empty]
    rw [he]
    exact zero_le
  · rw [pointReturn_tail_as_law,pointTimeLaw_right h,abs_of_pos (sub_pos.2 h)]
    let μ := rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (z.1 0-x 0)
    letI:IsProbabilityMeasure μ := ⟨actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 h)⟩
    change μ (Ici (t:ℝ))≤_
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (actual_ray_tail_bound (sub_pos.2 h) (show (0:ℝ)<t from ht))


end Caloric.Actual
