import R356.ActualZonal
import R248.ActualSphereInverseMoment
namespace R356.Actual
open R248.Actual R248.SphereBetaAlgebra MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2200000

lemma inverse_power_contOn {d:ℕ} {r:ℝ} (hr:1<r) (u:UnitSphere d):
    ContinuousOn (fun y:Space d=>‖r • u.1-y‖^(-(d:ℝ))) (closedBall 0 1):=by
  refine ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const ?_
  intro y hy
  left
  have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
  have h:=norm_add_le (r • u.1-y) y
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr),sphere_unit_norm,mul_one] at h
  exact (by linarith:0<‖r • u.1-y‖).ne'

lemma inverse_power_polar {d:ℕ} {r s:ℝ} (hr:0<r) (hs:0<s) (hsr:s<r) (u v:UnitSphere d):
    ‖r • u.1-s • v.1‖^(-(d:ℝ))=
      r^(-(d:ℝ))*sphereInverseMass d (s/r) ⟪v.1,u.1⟫_ℝ:=by
  have hρ:0<s/r:=div_pos hs hr
  have hρ1:s/r<1:=(div_lt_one hr).mpr hsr
  have he:‖r • u.1-s • v.1‖^2=r^2*D_rho (s/r) ⟪v.1,u.1⟫_ℝ:=by
    rw [norm_sub_sq_real,norm_smul,norm_smul,sphere_unit_norm,sphere_unit_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hs,mul_one,mul_one,real_inner_smul_left,real_inner_smul_right,real_inner_comm u.1 v.1]
    unfold D_rho
    field_simp [hr.ne'];ring
  calc
    _=(‖r • u.1-s • v.1‖^2)^(-(d:ℝ)/2):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
      congr 1;ring
    _=_:=by
      rw [he,Real.mul_rpow (by positivity) (D_rho_pos hρ.le hρ1 (sphereInner_abs_le _ _)).le,
        ←Real.rpow_natCast r 2,←Real.rpow_mul hr.le]
      unfold sphereInverseMass
      push_cast
      rw [show (2:ℝ)*(-(d:ℝ)/2)=-(d:ℝ) by ring,show -(d:ℝ)/2=-((d:ℝ)/2) by ring]

lemma radial_first_integrable {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f):
    IntegrableOn (fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,f (r • u.1) ∂sphereSurface d)) (Ioi 0):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let G:UnitSphere d×Set.Ioi (0:ℝ)→ℝ:=fun p=>f (p.2.1 • p.1.1)
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hSub:Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val):=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG:Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (d-1))):=by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hSub using 1
    funext x
    exact congrArg (fun y:({(0:Space d)}ᶜ:Set (Space d))=>f y.1) (e.left_inv x)
  have h:=hG.integral_prod_right
  unfold Measure.volumeIoiPow at h
  have h':Integrable (fun r:Set.Ioi (0:ℝ)=>(ENNReal.ofReal (r.1^(d-1))).toReal •
    (∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d)) (volume.comap Subtype.val):=
    (integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp h
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  apply h'.congr
  exact Eventually.of_forall (fun r=>by change (ENNReal.ofReal (r.1^(d-1))).toReal • (∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d)=r.1^(d-1)*(∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d);rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _),smul_eq_mul])

/-- The needed subharmonic mean lower bound, derived instead from the exact
actual Poisson mass on spheres and genuine polar integration. -/
theorem inverse_ball_mean_lower {d:ℕ} (hd:3≤d) {r:ℝ} (hr:1<r) (u:UnitSphere d):
    volume.real (closedBall (0:Space d) 1)*r^(-(d:ℝ))≤
      ∫ y in closedBall (0:Space d) 1,‖r • u.1-y‖^(-(d:ℝ)):=by
  let S:=closedBall (0:Space d) 1
  let f:=fun y:Space d=>‖r • u.1-y‖^(-(d:ℝ))
  have hI:IntegrableOn f S:=(inverse_power_contOn hr u).integrableOn_compact (isCompact_closedBall _ _)
  have hI1:Integrable (S.indicator f):=(integrable_indicator_iff measurableSet_closedBall).mpr hI
  have hC:Integrable (S.indicator (fun _=>r^(-(d:ℝ)))):=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have hE:(∫ y:Space d,S.indicator (fun _=>r^(-(d:ℝ))) y)=volume.real S*r^(-(d:ℝ)):=by
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  rw [←hE,←integral_indicator measurableSet_closedBall,sphere_polar_integral_radial_first (by omega) hI1,
    sphere_polar_integral_radial_first (by omega) hC]
  apply setIntegral_mono_on
  · -- radial-first integrability follows from the original integrable functions
    letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
    exact radial_first_integrable (by omega) hC
  · exact radial_first_integrable (by omega) hI1
  · exact measurableSet_Ioi
  · intro s hs
    have hs':0<s:=hs
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs'.le _)
    by_cases hS:s≤1
    · have hm (v:UnitSphere d):s • v.1∈S:=by
        simp [S,mem_closedBall,dist_zero_right,norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hs',hS]
      simp_rw [indicator_of_mem (hm _)]
      unfold f
      simp_rw [inverse_power_polar (zero_lt_one.trans hr) hs' (hS.trans_lt hr) u]
      rw [integral_const,smul_eq_mul,integral_const_mul,sphereSurface_integral_eq (by omega),sphereInverseMass_integral hd (div_pos hs' (zero_lt_one.trans hr)) ((div_lt_one (zero_lt_one.trans hr)).mpr (hS.trans_lt hr))]
      have hA:0≤R248.Actual.sphereArea d:=(R248.Actual.sphereArea_pos (d:=d) (by omega)).le
      have hρ:0<s/r:=div_pos hs' (zero_lt_one.trans hr)
      have hρ1:s/r<1:=(div_lt_one (zero_lt_one.trans hr)).mpr (hS.trans_lt hr)
      have h1:1≤(1-(s/r)^2)⁻¹:=(one_le_inv₀ (by nlinarith)).mpr (by nlinarith)
      change R248.Actual.sphereArea d*r^(-(d:ℝ))≤r^(-(d:ℝ))*(R248.Actual.sphereArea d*(1-(s/r)^2)⁻¹)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤r^(-(d:ℝ))*R248.Actual.sphereArea d by positivity)]
    · have hm (v:UnitSphere d):s • v.1∉S:=by
        simp [S,mem_closedBall,dist_zero_right,norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hs',hS]
      simp_rw [indicator_of_notMem (hm _),integral_zero]
      exact le_rfl

end
end R356.Actual
