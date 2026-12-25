import R248.ActualSphereTauBounds
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma betaParam_hasDeriv {d:ℕ} (hd:2≤d) {x a b:ℝ} (ha:a<x) (hb:x<b)
    {F G:ℝ→ℝ→ℝ}
    (hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 1))
    (hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 1))
    (hFm:∀ r,Measurable (F r)) (hGm:Measurable (G x))
    (hD:∀ r∈Icc a b,∀ v∈Icc 0 1,HasDerivAt (fun y=>F y v) (G r v) r):
    HasDerivAt (fun r=>∫ v,F r v ∂sphereBetaProb d) (∫ v,G x v ∂sphereBetaProb d) x :=by
  let ε:=min (x-a) (b-x)
  have hε:0<ε:=lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hsub:ball x ε⊆Icc a b:=by
    intro r hr
    rw [mem_ball,Real.dist_eq,abs_lt] at hr
    exact ⟨by linarith [min_le_left (x-a) (b-x)],by linarith [min_le_right (x-a) (b-x)]⟩
  have hFc:ContinuousOn (F x) (Icc 0 1):=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨⟨ha.le,hb.le⟩,hv⟩)
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  letI:=sphereBetaProb_probability hd
  have hmF : ∀ᶠ r in 𝓝 x,AEStronglyMeasurable (F r) (sphereBetaProb d):=
    Eventually.of_forall (fun r=>(hFm r).aestronglyMeasurable)
  have hiF:Integrable (F x) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd hFc (hFm x)
  have hmG:AEStronglyMeasurable (G x) (sphereBetaProb d):=hGm.aestronglyMeasurable
  have hB:∀ᵐ v ∂sphereBetaProb d,∀ r∈ball x ε,‖G r v‖≤M :=by
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    intro r hr
    exact hM (r,v) ⟨hsub hr,⟨hv.1.le,hv.2.le⟩⟩
  have hDiff:∀ᵐ v ∂sphereBetaProb d,∀ r∈ball x ε,HasDerivAt (fun r=>F r v) (G r v) r :=by
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    intro r hr
    exact hD r (hsub hr) v ⟨hv.1.le,hv.2.le⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε hmF hiF hmG hB (integrable_const M) hDiff).2

lemma sphereTau_hasDeriv {d:ℕ} (hd:2≤d) (l:ℕ) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1):
    HasDerivAt (sphereTau d l) (sphereTauDr d l ρ) ρ :=by
  let a:=ρ/2
  let b:=(1+ρ)/2
  have ha:0≤a:=by unfold a;positivity
  have hb:b<1:=by unfold b;linarith
  have hax:a<ρ:=by unfold a;linarith
  have hbx:ρ<b:=by unfold b;linarith
  let F (r v:ℝ):ℝ:=sphereBetaWeight r v*(r*v)^l
  let G (r v:ℝ):ℝ:=(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v
  have hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 1):=sphereTau_integrand_contOn l ha hb
  have hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 1):=sphereTau_integrandDr_contOn l ha hb
  have hmF (r:ℝ):Measurable (F r):=by unfold F sphereBetaWeight;fun_prop
  have hmG:Measurable (G ρ):=by unfold G sphereBetaWeight sphereBetaWeightDr;fun_prop
  have hDiff:∀ r∈Icc a b,∀ v∈Icc 0 1,HasDerivAt (fun y=>F y v) (G r v) r:=
    fun r hr v hv=>sphereTau_integrand_hasDeriv l (ha.trans hr.1) (hr.2.trans_lt hb) hv
  have h:=betaParam_hasDeriv hd hax hbx hF hG hmF hmG hDiff
  have he:(fun r=>∫ v,F r v ∂sphereBetaProb d)=sphereTau d l:=funext (fun r=>(sphereTau_beta_prob hd l r).symm)
  rw [he] at h
  exact h

#print axioms sphereTau_hasDeriv
end
end R248.Actual
