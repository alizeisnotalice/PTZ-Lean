import R248.ActualSphereSpectralL2
import R248.ActualSpherePolarIntegrability
import Mathlib.MeasureTheory.Function.Jacobian

/-! Positive polar transport and reciprocal radial clock for actual
arbitrary measurable functions. No integrability shortcut at the pole. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem sphereSurface_lintegral_eq {d:ℕ} (hd:0<d) (f:UnitSphere d→ℝ≥0∞):
    (∫⁻ u,f u ∂sphereSurface d)=ENNReal.ofReal (sphereArea d)*(∫⁻ u,f u ∂sphereProb d):=by
  unfold sphereProb
  rw [lintegral_smul_measure,smul_eq_mul]
  have H:ENNReal.ofReal (sphereArea d)=sphereSurface d univ:=ENNReal.ofReal_toReal (sphereMass_ne_top d)
  rw [H,←mul_assoc,ENNReal.mul_inv_cancel (sphereMass_pos hd).ne' (sphereMass_ne_top d),one_mul]

theorem sphere_polar_lintegral_radial_first {d:ℕ} (hd:0<d) {f:Space d→ℝ≥0∞} (hf:Measurable f):
    (∫⁻ x,f x)=∫⁻ r in Ioi 0,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d):=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let g:=fun p:UnitSphere d×Ioi (0:ℝ)=>f (p.2.1 • p.1.1)
  have hg:Measurable g:=hf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  calc
    _=∫⁻ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val):=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻ p,g p ∂(sphereSurface d).prod (Measure.volumeIoiPow (d-1)):=by
      change _=∫⁻ p,g p ∂μ.toSphere.prod (Measure.volumeIoiPow (d-1))
      rw [←hp.lintegral_comp hg]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _=∫⁻ r:Ioi (0:ℝ),∫⁻ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d ∂Measure.volumeIoiPow (d-1):=
      lintegral_prod_symm' _ hg
    _=_:=by
      unfold Measure.volumeIoiPow
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (show Measurable (fun r:Ioi (0:ℝ)=>∫⁻ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d) from hg.lintegral_prod_left')]
      exact lintegral_subtype_comap (μ:=(volume:Measure ℝ)) measurableSet_Ioi (fun r:ℝ=>ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d))

theorem polar_lintegral_exterior_prob {d:ℕ} (hd:0<d) {f:Space d→ℝ≥0∞} (hf:Measurable f)
    {R:ℝ} (hR:0≤R):
    (∫⁻ x in (closedBall (0:Space d) R)ᶜ,f x)=
      ENNReal.ofReal (sphereArea d)*(∫⁻ r in Ioi R,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereProb d)):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  let T:=(closedBall (0:Space d) R)ᶜ
  rw [←lintegral_indicator measurableSet_closedBall.compl,sphere_polar_lintegral_radial_first hd (hf.indicator measurableSet_closedBall.compl)]
  have hEq:∀ r:ℝ,0<r→ (∫⁻ u:UnitSphere d,T.indicator f (r • u.1) ∂sphereSurface d)=
      (Ioi R).indicator (fun t=>∫⁻ u:UnitSphere d,f (t • u.1) ∂sphereSurface d) r:=by
    intro r hr
    have hn:∀ u:UnitSphere d,‖r • u.1‖=r:=by intro u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one]
    by_cases hh:R<r
    · rw [indicator_of_mem (show r∈Ioi R from hh)]
      apply lintegral_congr
      intro u
      apply indicator_of_mem
      change r • u.1∉closedBall 0 R
      rw [mem_closedBall,dist_zero_right,hn]
      exact not_le_of_gt hh
    · rw [indicator_of_notMem (show r∉Ioi R from hh)]
      rw [show (fun u:UnitSphere d=>T.indicator f (r • u.1))=fun _=>0 by
        funext u;apply indicator_of_notMem;change ¬ (r • u.1∉closedBall 0 R);rw [mem_closedBall,dist_zero_right,hn];exact not_not_intro (le_of_not_gt hh)]
      simp
  change (∫⁻ r in Ioi 0,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,T.indicator f (r • u.1) ∂sphereSurface d))=_
  calc
    _=∫⁻ r in Ioi 0,(Ioi R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*(∫⁻ u:UnitSphere d,f (t • u.1) ∂sphereSurface d)) r:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hEq r hr]
      by_cases hh:R<r <;> simp [indicator_of_mem,indicator_of_notMem,hh]
    _=∫⁻ r in Ioi R,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d):=by
      rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hR)]
    _=_:=by
      simp_rw [sphereSurface_lintegral_eq hd,mul_left_comm (ENNReal.ofReal (_^_))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem reciprocal_radial_clock {s R:ℝ} (hs:0<s) (hR:0<R) (F:ℝ→ℝ≥0∞):
    (∫⁻ r in Ioi R,ENNReal.ofReal (1/r)*F (s/r))=
      ∫⁻ t in Ioo 0 (s/R),ENNReal.ofReal (1/t)*F t:=by
  let f:=fun x:ℝ=>s/x
  let I:=Ioi R
  have hPos:∀ x∈I,0<x:=fun x hx=>hR.trans hx
  have hInj:InjOn f I:=by
    intro x hx y hy h
    change s/x=s/y at h
    field_simp [(hPos x hx).ne',(hPos y hy).ne'] at h
    exact (h.resolve_right hs.ne').symm
  have hImage:f '' I=Ioo 0 (s/R):=by
    ext t;constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨div_pos hs (hPos x hx),div_lt_div_of_pos_left hs hR hx⟩
    · intro ht
      refine ⟨s/t,?_,?_⟩
      · exact (lt_div_iff₀ ht.1).mpr (by linarith [(lt_div_iff₀ hR).mp ht.2])
      · unfold f;field_simp [hs.ne',ht.1.ne']
  let df:=fun x:ℝ=>(-(s/x^2)) • (1:ℝ→L[ℝ]ℝ)
  have hDer:∀ x∈I,HasFDerivWithinAt f (df x) I x:=by
    intro x hx
    have H:=((hasDerivAt_inv (hPos x hx).ne').const_mul s)
    change HasDerivAt (fun y:ℝ=>s*y⁻¹) (s*(-(x^2)⁻¹)) x at H
    have he:f=(fun y:ℝ=>s*y⁻¹):=by funext y;unfold f;rw [div_eq_mul_inv]
    have he':s*(-(x^2)⁻¹)=-(s/x^2):=by ring
    rw [←he,he'] at H
    have HF:=H.hasFDerivAt.hasFDerivWithinAt (s:=I)
    convert HF using 1
    ext y
    simp [df]
  have hDet:∀ x∈I,|(df x).det|=s/x^2:=by
    intro x hx
    change |LinearMap.det ((-(s/x^2)) • (1:ℝ→ₗ[ℝ]ℝ))|=_
    rw [show (1:ℝ→ₗ[ℝ]ℝ)=LinearMap.id from rfl,LinearMap.det_smul,LinearMap.det_id,Module.finrank_self,pow_one,mul_one,abs_neg,abs_of_pos (div_pos hs (sq_pos_of_pos (hPos x hx)))]
  have H:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure ℝ) measurableSet_Ioi hDer hInj (fun t=>ENNReal.ofReal (1/t)*F t)
  rw [hImage] at H
  refine (lintegral_congr_ae ?_).trans H.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [hDet x hx,←mul_assoc,←ENNReal.ofReal_mul (div_nonneg hs.le (sq_nonneg _))]
  change ENNReal.ofReal (1/x)*F (s/x)=ENNReal.ofReal (s/x^2*(1/(s/x)))*F (s/x)
  congr 2
  field_simp [hs.ne',(hPos x hx).ne'] <;> ring

end
end R248.Actual
