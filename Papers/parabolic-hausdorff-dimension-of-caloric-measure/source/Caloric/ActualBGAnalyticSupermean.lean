import Caloric.ActualBGContraction

/-! Analytic hypertemperatures dominate the true local stopped
mean. Approximate the extended-valued lower semicontinuous
function from below by ambient bounded continuous data, use the
actual classical cylinder tests from the preceding theorem, and
take monotone convergence. This supplies precisely the hypothesis
of the independently proved same-path adaptive Fatou theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1800000

theorem bg_analytic_has_local_supermean {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){v:SpaceTime (n+1)→EReal}
    (hv:bgHypertemperature Ω v){L:ℝ}(hL:∀w∈Ω,(L:EReal)≤v w):
    bgLocalSupermean Ω (bgUpperShift Ω L v):=by
  obtain ⟨f,hfL,hfMono,hfLe,hfSup⟩:=bg_ereal_bcf_lower_approx hv.1 hL
  let F (j:ℕ)(w:SpaceTime (n+1)):ℝ≥0∞:=ENNReal.ofReal (f j w-L)
  have hF (j:ℕ):Measurable (F j):=
    ENNReal.measurable_ofReal.comp ((f j).continuous.measurable.sub_const _)
  have hMono:Monotone F:=fun j k hjk w=>ENNReal.ofReal_le_ofReal (sub_le_sub_right (hfMono hjk w) _)
  have he:bgUpperShift Ω L v=Ω.indicator (fun w=>⨆j,F j w):=by
    ext w
    by_cases hw:w∈Ω
    · simp only [bgUpperShift,indicator_of_mem hw]
      exact (hfSup w hw).symm
    · simp [bgUpperShift,indicator_of_notMem hw]
  refine ⟨he ▸ (Measurable.iSup hF).indicator hΩ.measurableSet,?_⟩
  intro z hz
  let μ:=bgLocalKernel Ω z
  have hμ:∀ᵐw∂μ,w∈Ω:=by
    change ∀ᵐw∂bgLocalKernel Ω z,w∈Ω
    rw [bgLocalKernel_measure]
    have hMe:Measurable (bgLocalPoint Ω z):=(bgLocalPoint_joint_measurable Ω).comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hMe.aemeasurable (show MeasurableSet {w:SpaceTime (n+1)|w∈Ω} from hΩ.measurableSet)]
    filter_upwards [wiener_zero_ae (wienerLaw_actual (n+1))] with p hp
    exact bgLocalPoint_inside hΩ hC hz hp
  have hI:∀ᵐw∂μ,bgUpperShift Ω L v w=⨆j,F j w:=hμ.mono fun w hw=>by
    rw [he,indicator_of_mem hw]
  rw [lintegral_congr_ae hI,lintegral_iSup hF hMono,bgUpperShift,indicator_of_mem hz]
  apply iSup_le
  intro j
  have hB:∀e∈actualBallCylinderParabolicBoundary z.1 (bgLocalRadius Ω z)
      (timeValue z.2-(bgLocalRadius Ω z)^2) (timeValue z.2+(bgLocalRadius Ω z)^2),
      (f j e:EReal)≤v e:=by
    intro e he
    apply hfLe j e
    obtain ⟨w,hw,rfl⟩:=he
    apply bgLocalClosedBall_inside hΩ hC hz
    rw [←bgClosedCenteredCylinder_eq_ball z (bgLocalRadius_pos hΩ hC hz)]
    exact ⟨w,bgParabolicCylinderBoundary_subset z.1 _ _ _ (by nlinarith [sq_nonneg (bgLocalRadius Ω z)]) hw,rfl⟩
  have hComp:=bg_hypertemperature_compare_cylinder_exit hΩ hC hz hv (f j) hB
  let P:=wienerMeasure (n+1)
  have hPoint:Measurable (bgLocalPoint Ω z):=(bgLocalPoint_joint_measurable Ω).comp (measurable_const.prodMk measurable_id)
  have hInt:Integrable (fun p:SpatialPath (n+1)=>f j (bgLocalPoint Ω z p)) P:=
    Integrable.of_bound ((f j).continuous.measurable.comp hPoint).aestronglyMeasurable ‖f j‖
      (ae_of_all _ fun _=>(f j).norm_coe_le_norm _)
  have hInt':Integrable (fun p:SpatialPath (n+1)=>f j (bgLocalPoint Ω z p)-L) P:=
    hInt.sub (integrable_const _)
  have hNN:0≤ᵐ[P] (fun p:SpatialPath (n+1)=>f j (bgLocalPoint Ω z p)-L):=
    ae_of_all _ fun p=>sub_nonneg.mpr (hfL j _)
  change (∫⁻w,F j w∂bgLocalKernel Ω z)≤_
  rw [bgLocalKernel_measure,lintegral_map (hF j) hPoint]
  change (∫⁻p,ENNReal.ofReal (f j (bgLocalPoint Ω z p)-L)∂P)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hInt' hNN,integral_sub hInt (integrable_const _),integral_const]
  have hP:P.real univ=1:=by simp [P,Measure.real]
  rw [hP,one_smul]
  have hShift:((bgExitValue (bgLocalBall Ω z) (f j) z-L:ℝ):EReal)≤v z-L:=by
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub hComp le_rfl
  exact EReal.toENNReal_le_toENNReal hShift

theorem bg_upper_member_dominates_exit {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {z:SpaceTime (n+1)}(hz:z∈Ω)(f:SpaceTime (n+1)→ᵇℝ)
    {v:SpaceTime (n+1)→EReal}(hv:bgPerronUpperClass Ω f v):
    (((∫w,f w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal)≤v z:=by
  obtain ⟨L₀,hL₀⟩:=hv.2.1
  let L:=min L₀ (-‖f‖)
  have hL:∀w∈Ω,(L:EReal)≤v w:=fun w hw=>
    (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hL₀ w hw)
  have hLf:∀w,L≤f w:=fun w=>(min_le_right _ _).trans (by
    have hh:=f.norm_coe_le_norm w
    have hl:=neg_abs_le (f w)
    rw [Real.norm_eq_abs] at hh
    linarith)
  exact bg_signed_shift_dominates_exit hΩ hC hab hTime hz f hL hLf
    (bg_analytic_has_local_supermean hΩ hC hv.1 hL) hv.2.2

theorem bg_upper_dominates_exit {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {z:SpaceTime (n+1)}(hz:z∈Ω)(f:SpaceTime (n+1)→ᵇℝ):
    (((∫w,f w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal)≤
      bgPerronUpper Ω f z:=by
  apply le_sInf
  rintro c ⟨v,hv,rfl⟩
  exact bg_upper_member_dominates_exit hΩ hC hab hTime hz f hv

end Caloric.Actual
