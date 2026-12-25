import R136.BVAffine
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def rescaleDatum {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r a m:ℝ) (hr:r≠0):BVSpace d→ℝ:=
  fun x=>(u (rescaleHomeo c r hr x)-m)/a

lemma rescaleDatum_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0<r) (a m:ℝ):LocallyIntegrable (rescaleDatum u c r a m hr.ne') volume:=by
  have H:= (affine_localIntegrable hu c hr).sub (locallyIntegrable_const m)
  convert H.smul a⁻¹ using 1
  funext x
  simp [rescaleDatum,div_eq_inv_mul,smul_eq_mul]

/-- Actual polar gradient certificate under positive affine change of spatial
variables, subtraction of a constant, and positive scalar normalization. -/
def rescalePolarGradient {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0<r) (ha:0<a) (m:ℝ):
    PolarGradient univ (rescaleDatum u c r a m hr.ne') :=by
  let T:=rescaleHomeo c r hr.ne'
  let b:ℝ:=r/(r^d*a)
  have hb:0<b:=by dsimp [b];positivity
  let ν:=Measure.map T.symm G.mass
  let C:=ENNReal.ofReal b
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hν:ν univ=G.mass univ:=by simp [ν,Measure.map_apply T.symm.continuous.measurable]
  refine { mass:=C • ν
           finite:=by rw [Measure.smul_apply,smul_eq_mul,hν];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite
           supported:=by simp
           polar:=G.polar ∘ T
           polar_measurable:=G.polar_measurable.comp T.continuous.measurable
           polar_unit:=?_
           ibp:=?_ }
  · apply ae_smul_measure
    change ∀ᵐ x ∂Measure.map T.symm G.mass,‖G.polar (T x)‖=1
    have hM:MeasurableSet {x:BVSpace d|‖G.polar (T x)‖=1}:=measurableSet_eq_fun ((G.polar_measurable.comp T.continuous.measurable).norm) measurable_const
    exact (ae_map_iff T.symm.continuous.measurable.aemeasurable hM).mpr (by simpa using G.polar_unit)
  · intro φ hφ hK _ v
    let ψ:=fun y=>φ (T.symm y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=rescale_pull_test c hr φ hφ
    have hψK:HasCompactSupport ψ:=rescale_pull_test_support c hr φ hK
    have hder(y:BVSpace d):fderiv ℝ ψ y v=r⁻¹*fderiv ℝ φ (T.symm y) v:=rescale_pull_test_deriv c y v hr φ hφ
    have hψI:Integrable (fun y=>u y*fderiv ℝ ψ y v) volume:=local_test_product_integrable hu ψ (hψ.of_le (by norm_num)) hψK v
    have hU:LocallyIntegrable (fun x=>u (T x)) volume:=affine_localIntegrable hu c hr
    have hUI:Integrable (fun x=>u (T x)*fderiv ℝ φ x v) volume:=local_test_product_integrable hU φ (hφ.of_le (by norm_num)) hK v
    have hCI:Integrable (fun x=>m*fderiv ℝ φ x v) volume:=local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v
    have hconst:(∫ x,m*fderiv ℝ φ x v)=0:=by rw [integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero]
    have hcomp:(∫ x,u (T x)*fderiv ℝ φ x v) = r*(∫ x,u (T x)*fderiv ℝ ψ (T x) v):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change u (T x)*fderiv ℝ φ x v=r*(u (T x)*fderiv ℝ ψ (T x) v)
      rw [hder,T.symm_apply_apply]
      field_simp [hr.ne']
    have hscale:(∫ x,u (T x)*fderiv ℝ ψ (T x) v)=(r^d)⁻¹*(∫ y,u y*fderiv ℝ ψ y v):=
      affine_integral c hr (fun y=>u y*fderiv ℝ ψ y v)
    have hL: -(∫ x,rescaleDatum u c r a m hr.ne' x*fderiv ℝ φ x v) = b * (-(∫ y,u y*fderiv ℝ ψ y v)) :=by
      simp only [rescaleDatum,div_eq_inv_mul]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      simp_rw [sub_mul]
      rw [integral_sub hUI hCI,hconst,sub_zero,hcomp,hscale]
      unfold b
      ring
    rw [hL,G.ibp ψ hψ hψK (subset_univ _) v,integral_smul_measure]
    change b*(∫ y,φ (T.symm y)*@inner ℝ _ _ (G.polar y) v ∂G.mass)=C.toReal • (∫ x,φ x*@inner ℝ _ _ (G.polar (T x)) v ∂ν)
    rw [ENNReal.toReal_ofReal hb.le,smul_eq_mul]
    congr 1
    have H:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv (fun x=>φ x*@inner ℝ _ _ (G.polar (T x)) v)
    simpa [ν] using H.symm

lemma rescalePolarGradient_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0<r) (ha:0<a) (m:ℝ)
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (rescalePolarGradient hu G c hr ha m).mass S=ENNReal.ofReal (r/(r^d*a))*G.mass ((rescaleHomeo c r hr.ne') '' S) :=by
  change (ENNReal.ofReal (r/(r^d*a)) • Measure.map (rescaleHomeo c r hr.ne').symm G.mass) S=_
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (rescaleHomeo c r hr.ne').symm.continuous.measurable hS]
  have hEq:(rescaleHomeo c r hr.ne').symm ⁻¹' S=(rescaleHomeo c r hr.ne') '' S:=by
    ext x
    constructor
    · intro hx
      exact ⟨(rescaleHomeo c r hr.ne').symm x,hx,(rescaleHomeo c r hr.ne').apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [hEq]

end
end R136
