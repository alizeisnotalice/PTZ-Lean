import R17.ActualBallSingularSobolev
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace R17
open MeasureTheory Set Metric Real Filter R136 ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

/-- The true differential of a ball average written as its center
gradient p and its fixed-center radial derivative q. -/
def avgDifferential (p:X d)(q:ℝ):(X d×ℝ)→L[ℝ]ℝ:=
  ((InnerProductSpace.toDual ℝ (X d)) p).comp (ContinuousLinearMap.fst ℝ (X d) ℝ)+
    q • ContinuousLinearMap.snd ℝ (X d) ℝ
lemma avgDifferential_apply (p:X d)(q:ℝ)(v:X d×ℝ):
    avgDifferential p q v=@inner ℝ _ _ p v.1+q*v.2:=by
  simp [avgDifferential,InnerProductSpace.toDual_apply]

/-- Maximizing a true positive-radius average with respect to center
and radius implies radial gain alpha*||p||. This is a calculus receiver:
the actual joint derivative of the specific average is separate. -/
theorem optimal_aperture_radial_relation (A:X d×ℝ→ℝ)
    (x z p:X d){α r q:ℝ}(hα:0<α)(hr:0<r)(hz:‖z‖≤1)
    (hOpt:∀s:ℝ,0<s→∀w:X d,‖w‖≤1→A (x+(α*s) • w,s)≤A (x+(α*r) • z,r))
    (hDiff:HasFDerivAt A (avgDifferential p q) (x+(α*r) • z,r)):
    q+α*‖p‖=0:=by
  let c:=x+(α*r) • z
  have hRad:HasDerivAt (fun s:ℝ=>A (x+(α*s) • z,s)) (α*@inner ℝ _ _ p z+q) r:=by
    have h1:HasDerivAt (fun s:ℝ=>x+(α*s) • z) (α • z) r:=by
      simpa using ((hasDerivAt_id r).const_mul α |>.smul_const z).const_add x
    have h2:HasDerivAt (fun s:ℝ=>(x+(α*s) • z,s)) (α • z,1) r:=h1.prodMk (hasDerivAt_id r)
    have hh:HasFDerivAt A (avgDifferential p q) ((fun s:ℝ=>(x+(α*s) • z,s)) r):=hDiff
    have H:=hh.comp_hasDerivAt (f:=fun s:ℝ=>(x+(α*s) • z,s)) r h2
    rw [avgDifferential_apply,real_inner_smul_right,mul_one] at H
    exact H
  have hLoc:IsLocalMax (fun s:ℝ=>A (x+(α*s) • z,s)) r:=by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hOpt s hs z hz
  have hRadZero:=hLoc.hasDerivAt_eq_zero hRad
  by_cases hp:p=0
  · simpa [hp] using hRadZero
  · let b:=‖p‖⁻¹ • p
    have hp0:0<‖p‖:=norm_pos_iff.mpr hp
    have hb:‖b‖=1:=by unfold b;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp0),inv_mul_cancel₀ hp0.ne']
    have hZ: z∈closedBall (0:X d) 1:=by simpa using hz
    have hB: b∈closedBall (0:X d) 1:=by simpa [hb]
    let L:X d→L[ℝ](X d×ℝ):=
      ((α*r) • ContinuousLinearMap.id ℝ (X d)).prod (0:X d→L[ℝ]ℝ)
    have hAff:HasFDerivAt (fun w:X d=>(x+(α*r) • w,r)) L z:=by
      have H:HasFDerivAt (fun w:X d=>x+(α*r) • w) ((α*r) • ContinuousLinearMap.id ℝ (X d)) z:=
        ((hasFDerivAt_id z).const_smul (α*r)).const_add x
      exact H.prodMk (hasFDerivAt_const r z)
    have hD:HasFDerivAt (fun w:X d=>A (x+(α*r) • w,r)) ((avgDifferential p q).comp L) z:=
      hDiff.comp z hAff
    have hMax:IsLocalMaxOn (fun w:X d=>A (x+(α*r) • w,r)) (closedBall (0:X d) 1) z:=
      (show IsMaxOn (fun w:X d=>A (x+(α*r) • w,r)) (closedBall (0:X d) 1) z from
        fun w hw=>hOpt r hr w (by simpa using hw)).localize
    have hCone:b-z∈posTangentConeAt (closedBall (0:X d) 1) z:=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall _ _).segment_subset hZ hB)
    have H:=hMax.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt hCone
    change avgDifferential p q ((α*r) • (b-z),0)≤0 at H
    rw [avgDifferential_apply,real_inner_smul_right,inner_sub_right,mul_zero,add_zero] at H
    have hInner:@inner ℝ _ _ p b=‖p‖:=by
      unfold b
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
      <;> ring
    have h1:@inner ℝ _ _ p b≤@inner ℝ _ _ p z:=by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H (mul_pos hα hr))
    have h2:@inner ℝ _ _ p z≤‖p‖:= (le_abs_self _).trans
      ((abs_real_inner_le_norm p z).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_one _)))
    rw [hInner] at h1
    have he:=le_antisymm h2 h1
    rw [he] at hRadZero
    linarith

/-- The actual unnormalized integral of a nonnegative ball datum is
monotone in radius at each fixed center. -/
lemma actual_ballAvg_mass_monotone {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤g x)(c:X d):
    MonotoneOn (fun r:ℝ=>r^d*ballAvg g c r) (Ioi 0):=by
  intro r hr s hs hrs
  have hr':0<r:=hr
  have hs':0<s:=hs
  have hω:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have he(t:ℝ)(ht:0<t):t^d*ballAvg g c t=(∫y in ball c t,g y)/(volume (ball (0:X d) 1)).toReal:=by
    unfold ballAvg
    rw [volume_ball_scale c ht,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    field_simp [hω.ne',ht.ne']
    <;> ring
  change r^d*ballAvg g c r≤s^d*ballAvg g c s
  rw [he r hr',he s hs']
  exact div_le_div_of_nonneg_right (setIntegral_mono_set hg.integrableOn (Eventually.of_forall hN) (Eventually.of_forall (ball_subset_ball hrs))) hω.le

/-- Exact source pointwise tail bound at every actual maximizing
positive-radius pair whose average has the true joint differential.
No stationary radius or direction assumption is made: both follow
from maximization, nonnegativity and monotone ball mass. -/
theorem actual_optimal_radius_gradient_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤g x)
    (x z p:X d){α r q:ℝ}(hα:0<α)(hr:0<r)(hz:‖z‖≤1)
    (hOpt:∀s:ℝ,0<s→∀w:X d,‖w‖≤1→ballAvg g (x+(α*s) • w) s≤ballAvg g (x+(α*r) • z) r)
    (hDiff:HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (avgDifferential p q) (x+(α*r) • z,r)):
    ‖p‖≤(d:ℝ)/(α*r)*ballAvg g (x+(α*r) • z) r:=by
  let c:=x+(α*r) • z
  have hR:=optimal_aperture_radial_relation (fun v:X d×ℝ=>ballAvg g v.1 v.2) x z p hα hr hz hOpt hDiff
  have hD:HasDerivAt (fun s:ℝ=>ballAvg g c s) q r:=by
    have hh:HasDerivAt (fun s:ℝ=>(c,s)) (0,1) r:=(hasDerivAt_const r c).prodMk (hasDerivAt_id r)
    have H:=hDiff.comp_hasDerivAt r hh
    simpa [avgDifferential_apply,c] using H
  have hPow:HasDerivAt (fun s:ℝ=>s^d*ballAvg g c s)
      ((d:ℝ)*r^(d-1)*ballAvg g c r+r^d*q) r:=by
    convert ((hasDerivAt_id r).pow d).mul hD using 1 <;> simp only [id_eq] <;> ring
  have hMin:IsLocalMinOn (fun s:ℝ=>s^d*ballAvg g c s) (Ici r) r:=
    (show IsMinOn (fun s:ℝ=>s^d*ballAvg g c s) (Ici r) r from fun s hs=>
      actual_ballAvg_mass_monotone hg hN c hr (hr.trans_le hs) hs).localize
  have hCone:(1:ℝ)∈posTangentConeAt (Ici r) r:=by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Ici r).segment_subset (show r∈Ici r by simp) (by simp)
  have H:=hMin.hasFDerivWithinAt_nonneg hPow.hasFDerivAt.hasFDerivWithinAt hCone
  have HH:0≤(d:ℝ)*r^(d-1)*ballAvg g c r+r^d*q:=by simpa using H
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have he:r^d=r^(d-1)*r:=by conv_lhs=>rw [show d=(d-1)+1 by omega,pow_succ]
  rw [he] at HH
  have Hfact:0≤r^(d-1)*((d:ℝ)*ballAvg g c r+r*q):=by linarith
  have Hsign:=nonneg_of_mul_nonneg_right Hfact (pow_pos hr _)
  have Hmul:‖p‖*(α*r)≤(d:ℝ)*ballAvg g c r:=by
    nlinarith [hR,Hsign]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hα hr)).mpr Hmul

end
end R17
