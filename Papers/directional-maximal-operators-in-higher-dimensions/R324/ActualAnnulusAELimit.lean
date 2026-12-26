import R324.ActualProbabilityShiftL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- A.e. convergence transfers through actual finite integrable weighted
translation averages for uniformly bounded measurable inputs. The
null set is handled in the joint parameter/spatial measure. -/
theorem actual_shiftConvolution_ae_limit {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤M)(hLim:∀ᵐx:Plane∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>shiftConvolution ν w z (g n) x) atTop (𝓝 (shiftConvolution ν w z f x)):=by
  let E:=fun x:Plane=>Tendsto (fun n=>g n x) atTop (𝓝 (f x))
  have hE:MeasurableSet {x|E x}:=measurableSet_tendsto_fun hmg hmf
  have hP:∀p:P,∀ᵐx:Plane∂volume,E (x-z p):=by
    intro p
    have hMap:Measure.map (fun x:Plane=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z p)
    have hh:∀ᵐx:Plane ∂Measure.map (fun x:Plane=>x-z p) volume,E x:=by simpa only [hMap] using hLim
    exact (ae_map_iff (by fun_prop) hE).mp hh
  have hEM:MeasurableSet {p:Plane×P|E (p.1-z p.2)}:=
    (measurable_fst.sub (hmz.comp measurable_snd)) hE
  have hAP:∀ᵐx:Plane∂volume,∀ᵐp∂ν,E (x-z p):=
    (Measure.ae_ae_comm hEM).mpr (Eventually.of_forall hP)
  filter_upwards [hAP] with x hx
  unfold shiftConvolution
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖w p‖*M)
  · intro n
    exact (hmw.mul ((hmg n).comp (measurable_const.sub hmz))).aestronglyMeasurable
  · exact hw.norm.mul_const M
  · intro n
    exact Eventually.of_forall fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM n _) (norm_nonneg _)
  · exact hx.mono fun p hp=>hp.const_mul (w p)

def physicalAnnulusMeasure (u v:ℝ):Measure (Circle×ℝ):=circleProb.prod (volume.restrict (Set.Ioc u v))
def physicalAnnulusShift (p:Circle×ℝ):Plane:=circularShift p.2 p.1
lemma physicalAnnulusShift_measurable:Measurable physicalAnnulusShift:=
  circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
lemma physicalAnnulusWeight_integrable {K:Circle→ℂ}(hK:Integrable K circleProb){u v:ℝ}(hu:0<u):
    Integrable (annulusWeight K) (physicalAnnulusMeasure u v):=by
  have hI:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Set.Ioc u v)):=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  exact hK.mul_prod hI
lemma actual_physicalAnnulus_eq_shift {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u)(x:Plane):
    euclideanPlaneAnnulus K f u v x=shiftConvolution (physicalAnnulusMeasure u v) (annulusWeight K) physicalAnnulusShift f x:=by
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-physicalAnnulusShift p))
      (physicalAnnulusMeasure u v):=by
    simpa only [mul_comm] using (physicalAnnulusWeight_integrable hK (v:=v) hu).bdd_mul
      (hmf.comp (measurable_const.sub physicalAnnulusShift_measurable)).aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold shiftConvolution physicalAnnulusMeasure
  rw [integral_prod_symm _ hi]
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  unfold annulusWeight physicalAnnulusShift
  ring
theorem actual_inputMollified_annulus_ae_limit {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>euclideanPlaneAnnulus K (inputMollified f n) u v x) atTop
      (𝓝 (euclideanPlaneAnnulus K f u v x)):=by
  let ν:=physicalAnnulusMeasure u v
  haveI:SigmaFinite ν:=by unfold ν physicalAnnulusMeasure;infer_instance
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have h:=actual_shiftConvolution_ae_limit ν (annulusWeight_measurable hmK) (physicalAnnulusWeight_integrable hK hu)
    physicalAnnulusShift_measurable (inputMollified f) f hg hmf hBound (actual_inputMollified_ae_tendsto hmf hM)
  filter_upwards [h] with x hx
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK (hg _) (hBound _) hu x,actual_physicalAnnulus_eq_shift hmK hK hmf hM hu x]
  exact hx
end
end R324
