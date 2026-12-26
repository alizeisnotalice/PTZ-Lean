import R324.ActualGaussianSemigroup
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def heatReal (v:ℝ≥0)(f:Plane→ℝ)(x:Plane):ℝ:=∫z,f (x-z) ∂planeGaussian v
lemma heatReal_measurable (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f):Measurable (heatReal v f):=by
  have h:Measurable (fun p:Plane×Plane=>f (p.1-p.2)):=hmf.comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=planeGaussian v)).measurable
lemma heatReal_integrable (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f):
    Integrable (heatReal v f):=by
  have hm:Measurable (fun p:Plane×Plane=>f (p.2-p.1)):=hmf.comp (measurable_snd.sub measurable_fst)
  have hi:Integrable (fun p:Plane×Plane=>f (p.2-p.1)) ((planeGaussian v).prod volume):=by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun z=>hf.comp_sub_right z),?_⟩
    have he:∀z:Plane,(∫x:Plane,‖f (x-z)‖)=∫x:Plane,‖f x‖:=fun z=>integral_sub_right_eq_self (μ:=volume) (fun x:Plane=>‖f x‖) z
    simp_rw [he]
    exact integrable_const _
  exact hi.integral_prod_right
lemma heatReal_bound (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤M)(x:Plane):
    |heatReal v f x|≤M:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs] using hM (x-z))
  unfold heatReal
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm (integrable_const M) ?_).trans_eq (by simp))
  exact fun z=>by simpa [Real.norm_eq_abs] using hM (x-z)

theorem actual_heatReal_semigroup (u v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤M)(x:Plane):
    heatReal u (heatReal v f) x=heatReal (u+v) f x:=by
  unfold heatReal
  have hB:Integrable (fun z:Plane=>f (x-z)) ((planeGaussian u).conv (planeGaussian v)):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs] using hM (x-z))
  rw [←planeGaussian_conv,integral_conv (f:=fun z:Plane=>f (x-z)) hB]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  rw [sub_sub]

lemma heatReal_zero (f:Plane→ℝ)(x:Plane):heatReal 0 f x=f x:=by
  have hG:planeGaussian 0=Measure.dirac 0:=by
    unfold planeGaussian
    simp [gaussianReal]
    rw [Measure.dirac_prod_dirac,Measure.map_dirac gaussianCoords_measurable]
    congr 1
    unfold gaussianCoords
    ext i
    fin_cases i <;> rfl
  unfold heatReal
  rw [hG,integral_dirac]
  simp

lemma heatReal_ofReal (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤M)(x:Plane):
    ((heatReal v f x:ℝ):ℂ)=heatConvolution v (fun z=>(f z:ℂ)) x:=by
  unfold heatReal heatConvolution
  exact integral_ofReal.symm
end
end R324
