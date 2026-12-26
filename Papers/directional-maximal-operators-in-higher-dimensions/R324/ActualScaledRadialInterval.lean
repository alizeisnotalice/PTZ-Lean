import R324.ActualShortRadialVariation
import R324.ActualFramePath
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators Interval
noncomputable section
set_option maxHeartbeats 1700000

/-- Real dilation of the actual signed complex radial Haar integral. -/
theorem weightedRadialIntegral_scale (a:ℝ→ℂ){R u v:ℝ}(hR:0<R)(huv:u≤v):
    weightedRadialIntegral (fun t=>a (R*t)) u v=weightedRadialIntegral a (R*u) (R*v):=by
  let b:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*a r
  have hB:=intervalIntegral.smul_integral_comp_mul_left b R (a:=u) (b:=v)
  rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left huv hR.le)] at hB
  unfold weightedRadialIntegral
  change (∫t in Ioc u v,(t:ℂ)⁻¹*a (R*t))=∫r in Ioc (R*u) (R*v),b r
  rw [←hB,←integral_smul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro t
  unfold b
  rw [Complex.real_smul,Complex.ofReal_mul,mul_inv_rev]
  have hr:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  symm
  calc
    _=((R:ℂ)*(R:ℂ)⁻¹)*((t:ℂ)⁻¹*a (R*t)):=by ring
    _=_:=by rw [mul_inv_cancel₀ hr,one_mul]

lemma euclideanCircle_to_pi (z:Circle):(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)=circleVec 0 z:=by
  unfold euclideanCircle circleVec e0 e1
  ext i
  fin_cases i <;> simp [Pi.single_apply]

def euclideanPlaneAnnulus (K:Circle→ℂ)(f:Plane→ℂ)(u v:ℝ)(x:Plane):ℂ:=
  weightedRadialIntegral (fun r=>circularConvolution K r f x) u v

/-- Exact source planar annulus, with raw-coordinate versus Euclidean
WithLp representation identified. The radial order of integration is
proved by genuine Bochner Fubini. -/
theorem actual_euclideanPlaneAnnulus_eq {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f)
    {M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u)(huv:u≤v)(x:Plane):
    euclideanPlaneAnnulus K f u v x=planeAnnulus K (fun y=>f ((WithLp.equiv 2 (Fin 2→ℝ)).symm y))
      u v ((WithLp.equiv 2 (Fin 2→ℝ)) x):=by
  let η:Measure ℝ:=volume.restrict (Ioc u v)
  let F:Circle×ℝ→ℂ:=fun p=>K p.1*((p.2:ℂ)⁻¹*f (x-circularShift p.2 p.1))
  have hmF:Measurable F:=(hmK.comp measurable_fst).mul
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv.mul
      (hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))))
  have hInv:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) η:=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  have hI:Integrable F (circleProb.prod η):=by
    have hP:Integrable (fun p:Circle×ℝ=>K p.1*(p.2:ℂ)⁻¹) (circleProb.prod η):=hK.mul_prod hInv
    have hB:Measurable (fun p:Circle×ℝ=>f (x-circularShift p.2 p.1)):=
      hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact (hP.bdd_mul hB.aestronglyMeasurable ⟨M,fun p=>hM _⟩).congr (Eventually.of_forall fun p=>by simp [F,mul_assoc,mul_comm,mul_left_comm])
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution planeAnnulus radialResponse
  have hL:(∫r in Ioc u v,(r:ℂ)⁻¹*(∫z,K z*f (x-circularShift r z) ∂circleProb))=∫p,F p ∂circleProb.prod η:=by
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae (Eventually.of_forall _)
    intro r
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    unfold F
    ring
  rw [hL,integral_prod _ hI]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  have hE:((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=x-circularShift r z:=by
    apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
    change (WithLp.equiv 2 (Fin 2→ℝ)) ((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=
      (WithLp.equiv 2 (Fin 2→ℝ)) (x-r•euclideanCircle z)
    rw [Equiv.apply_symm_apply]
    change (WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z=
      (WithLp.equiv 2 (Fin 2→ℝ)) x-r•(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)
    rw [euclideanCircle_to_pi]
  change F (z,r)=K z*(r⁻¹•f ((WithLp.equiv 2 (Fin 2→ℝ)).symm ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z)))
  rw [hE]
  unfold F
  rw [Complex.real_smul,Complex.ofReal_inv]
end
end R324
