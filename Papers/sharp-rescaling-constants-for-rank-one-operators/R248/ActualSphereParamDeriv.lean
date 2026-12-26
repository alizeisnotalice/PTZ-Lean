import R248.ActualSpherePoissonMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Compact-parameter derivative receiver on the true probability sphere.
Both pointwise derivative and joint continuity are proved by callers. -/
lemma sphereParam_hasDeriv {d:ℕ} (hd:0<d) {x a b:ℝ} (ha:a<x) (hb:x<b)
    {F G:ℝ→UnitSphere d→ℝ}
    (hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hD:∀ r∈Icc a b,∀ u,HasDerivAt (fun y=>F y u) (G r u) r):
    HasDerivAt (fun r=>∫ u,F r u ∂sphereProb d) (∫ u,G x u ∂sphereProb d) x := by
  letI:=sphereProb_probability hd
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ε:=min (x-a) (b-x)
  have hε:0<ε:=lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hsub:ball x ε⊆Icc a b:=by
    intro r hr
    rw [mem_ball,Real.dist_eq,abs_lt] at hr
    exact ⟨by linarith [min_le_left (x-a) (b-x)],by linarith [min_le_right (x-a) (b-x)]⟩
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hG
  have hFc (r:ℝ) (hr:r∈Icc a b):Continuous (F r):=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u _=>⟨hr,mem_univ _⟩)).congr
      (fun u _=>rfl) |> continuous_iff_continuousOn_univ.mpr
  have hGc : Continuous (G x):=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun u _=>⟨⟨ha.le,hb.le⟩,mem_univ _⟩)).congr
      (fun u _=>rfl) |> continuous_iff_continuousOn_univ.mpr
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=sphereProb d) (F:=F) (F':=G)
    (x₀:=x) (bound:=fun _=>M) hε
    (by filter_upwards [ball_mem_nhds x hε] with r hr;exact (hFc r (hsub hr)).aestronglyMeasurable)
    (sphereProb_integrable_cont hd (hFc x ⟨ha.le,hb.le⟩)) hGc.aestronglyMeasurable
    (Eventually.of_forall (fun u r hr=>hM (r,u) ⟨hsub hr,mem_univ _⟩))
    (integrable_const _) (Eventually.of_forall (fun u r hr=>hD r (hsub hr) u))
  exact h.2

def spherePotentialDr (d:ℕ) (ρ t:ℝ):ℝ:=
  ((d:ℝ)-1)*(t-ρ)*(D_rho ρ t)^(-((d:ℝ)+1)/2)
def sphereInverseMass (d:ℕ) (ρ t:ℝ):ℝ:=
  (D_rho ρ t)^(-((d:ℝ)/2))
def sphereInverseMassDr (d:ℕ) (ρ t:ℝ):ℝ:=
  (d:ℝ)*(t-ρ)*(D_rho ρ t)^(-((d:ℝ)/2)-1)

lemma sphereD_hasDeriv (ρ t:ℝ):
    HasDerivAt (fun r=>D_rho r t) (2*(ρ-t)) ρ := by
  unfold D_rho
  convert ((hasDerivAt_const ρ (1:ℝ)).sub (((hasDerivAt_id ρ).const_mul 2).mul_const t)).add
    (hasDerivAt_pow 2 ρ) using 1 <;> simp <;> ring

lemma spherePotential_hasDeriv (d:ℕ) {ρ t:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    HasDerivAt (fun r=>spherePotentialScalar d r t) (spherePotentialDr d ρ t) ρ := by
  unfold spherePotentialScalar spherePotentialDr
  have h:= (sphereD_hasDeriv ρ t).rpow_const (p:=-((d:ℝ)-1)/2)
    (Or.inl (D_rho_pos hρ hρ1 ht).ne')
  rw [show -((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2 by ring] at h
  convert h using 1 <;> ring

lemma sphereInverseMass_hasDeriv (d:ℕ) {ρ t:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    HasDerivAt (fun r=>sphereInverseMass d r t) (sphereInverseMassDr d ρ t) ρ := by
  unfold sphereInverseMass sphereInverseMassDr
  have h:= (sphereD_hasDeriv ρ t).rpow_const (p:=-((d:ℝ)/2))
    (Or.inl (D_rho_pos hρ hρ1 ht).ne')
  convert h using 1 <;> ring

lemma sphereZonalPower_contOn {d:ℕ} {a b:ℝ} (ha:0≤a) (hb:b<1) (p:ℝ) (v:UnitSphere d):
    ContinuousOn (fun z:ℝ×UnitSphere d=>(D_rho z.1 ⟪z.2.1,v.1⟫_ℝ)^p) (Icc a b ×ˢ univ) := by
  have hD:Continuous (fun z:ℝ×UnitSphere d=>D_rho z.1 ⟪z.2.1,v.1⟫_ℝ):=by unfold D_rho;fun_prop
  exact hD.continuousOn.rpow_const (fun z hz=>Or.inl (D_rho_pos (ha.trans hz.1.1)
    (hz.1.2.trans_lt hb) (sphereInner_abs_le _ _)).ne')

lemma spherePotentialIntegral_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    HasDerivAt (fun r=>∫ u:UnitSphere d,f u*spherePotentialScalar d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)
    (∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) ρ := by
  have ha:ρ/2<ρ:=by linarith
  have hb:ρ<(1+ρ)/2:=by linarith
  apply sphereParam_hasDeriv hd ha hb
  · exact (hf.comp continuous_snd).continuousOn.mul (sphereZonalPower_contOn (by linarith) (by linarith) _ v)
  · unfold spherePotentialDr
    exact (hf.comp continuous_snd).continuousOn.mul
      ((continuous_const.mul (((continuous_subtype_val.comp continuous_snd).inner continuous_const).sub continuous_fst)).continuousOn.mul
        (sphereZonalPower_contOn (by linarith) (by linarith) _ v))
  · intro r hr u
    exact (spherePotential_hasDeriv d (by linarith [hr.1]) (by linarith [hr.2])
      (sphereInner_abs_le u v)).const_mul (f u)

lemma sphereInverseMassIntegral_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    HasDerivAt (fun r=>∫ u:UnitSphere d,sphereInverseMass d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)
    (∫ u:UnitSphere d,sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) ρ := by
  have ha:ρ/2<ρ:=by linarith
  have hb:ρ<(1+ρ)/2:=by linarith
  apply sphereParam_hasDeriv hd ha hb
  · exact sphereZonalPower_contOn (by linarith) (by linarith) _ v
  · unfold sphereInverseMassDr
    exact (continuous_const.mul (((continuous_subtype_val.comp continuous_snd).inner continuous_const).sub continuous_fst)).continuousOn.mul
      (sphereZonalPower_contOn (by linarith) (by linarith) _ v)
  · intro r hr u
    exact sphereInverseMass_hasDeriv d (by linarith [hr.1]) (by linarith [hr.2]) (sphereInner_abs_le u v)

#print axioms spherePotentialIntegral_hasDeriv
#print axioms sphereInverseMassIntegral_hasDeriv
end
end R248.Actual
