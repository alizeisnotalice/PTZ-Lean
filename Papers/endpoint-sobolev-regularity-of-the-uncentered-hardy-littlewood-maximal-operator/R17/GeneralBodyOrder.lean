import R17.GeneralAverages
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

lemma generalBody_support_boundary (L:GeneralBody d ρ δ) {p b:X d}
    (hp:p≠0) (hb:b∈L.body) (hs:∀z∈L.body,0 ≤ @inner ℝ _ _ p (z-b)):
    b∈frontier L.body:=by
  rw [frontier, L.compact_body.isClosed.closure_eq]
  refine ⟨hb,?_⟩
  intro hi
  have hN:L.body∈𝓝 b:=mem_interior_iff_mem_nhds.mp hi
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hN
  have hn:0<‖p‖:=norm_pos_iff.mpr hp
  let z:=b-(ε/(2*‖p‖)) • p
  have hzdist:dist z b=ε/2:=by
    rw [dist_eq_norm,show z-b= -(ε/(2*‖p‖)) • p by dsimp [z];module,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0≤ε/(2*‖p‖))]
    field_simp [hn.ne'] <;> ring
  have hz:L.body z:=hball (by rw [mem_ball,hzdist];linarith)
  have h:=hs z hz
  rw [show z-b= -(ε/(2*‖p‖)) • p by dsimp [z];module,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  have hneg:0<ε/(2*‖p‖)*‖p‖^2:=by positivity
  linarith

/-- Exact inward normal is obtained from the maximizing receiver body;
the source segment condition is subsequently applied at its original eta. -/
theorem generalFiniteBand_back_order (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {r0:ℝ} (hr0:0<r0) (hJr:∀r∈J,r0≤r) (hδ:0≤δ)
    {x p w:X d} (hd:HasGradientAt (generalFiniteBand F g J) p x)
    (hp:p≠0) (hw:‖w‖=1)
    (hdir:@inner ℝ _ _ p w≤ -generalEta d*‖p‖)
    {t:ℝ} (ht:0≤t) (ht':t≤r0*δ):
    generalFiniteBand F g J x≤generalFiniteBand F g J (x-t • w):=by
  obtain ⟨i,⟨r,b⟩,hparam,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hrJ:r∈J:=hparam.1
  have hb:b∈(F i).L.body:=hparam.2
  have hr:0<r:=hr0.trans_le (hJr r hrJ)
  let L:=(F i).L
  let c:=x-r • b
  let T:Set (X d):=(fun z:X d=>c+r • z) '' L.body
  have hconv:Convex ℝ T:=by
    intro y hy z hz a q ha hq heq
    obtain ⟨Y,hY,rfl⟩:=hy
    obtain ⟨Z,hZ,rfl⟩:=hz
    refine ⟨a • Y+q • Z,L.convex_body hY hZ ha hq heq,?_⟩
    change c+r • (a • Y+q • Z)=a • (c+r • Y)+q • (c+r • Z)
    have hq':q=1-a:=by linarith
    rw [hq']
    module
  have hx:x∈T:=⟨b,hb,by dsimp [c];abel⟩
  have hmin:∀y∈T,generalFiniteBand F g J x≤generalFiniteBand F g J y:=by
    rintro y ⟨z,hz,rfl⟩
    rw [he]
    have H:=generalFiniteBand_ge_value F hg hJ i (c+r • z) (p:=(r,z)) ⟨hrJ,hz⟩
    simpa [pairValue,c] using H
  have hsup:∀z∈L.body,0 ≤ @inner ℝ _ _ p (z-b):=by
    intro z hz
    have H:=gradient_body_support hx (show c+r • z∈T from ⟨z,hz,rfl⟩) hconv hmin hd
    rw [show c+r • z-x=r • (z-b) by dsimp [c];module,real_inner_smul_right] at H
    exact nonneg_of_mul_nonneg_right H hr
  have hfront:=generalBody_support_boundary L hp hb hsup
  have hpN:0<‖p‖:=norm_pos_iff.mpr hp
  have hunit:‖‖p‖⁻¹ • p‖=1:=by simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpN.le),hpN.ne']
  have hnormal:=L.normal_unique b hfront (‖p‖⁻¹ • p) hunit (fun z hz=>by
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hpN.le) (hsup z hz))
  have hneg:@inner ℝ _ _ (L.normal b) w≤ -generalEta d:=by
    rw [←hnormal,real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_iff₀ hpN).mpr hdir
  have htdiv:t/r∈Set.Icc 0 δ:=⟨div_nonneg ht hr.le,(div_le_iff₀ hr).mpr (ht'.trans (by
    rw [mul_comm δ r]
    exact mul_le_mul_of_nonneg_right (hJr r hrJ) hδ))⟩
  have hz:=L.segment b hfront w hw hneg (t/r) htdiv
  rw [he]
  have H:=generalFiniteBand_ge_value F hg hJ i (x-t • w) (p:=(r,b-(t/r) • w)) ⟨hrJ,hz⟩
  have H':(x-t • w)-r • (b-(t/r) • w)=x-r • b:=by
    rw [smul_sub,smul_smul,show r*(t/r)=t by field_simp [hr.ne'] <;> ring]
    abel
  simpa only [pairValue,H'] using H

end
end R17
