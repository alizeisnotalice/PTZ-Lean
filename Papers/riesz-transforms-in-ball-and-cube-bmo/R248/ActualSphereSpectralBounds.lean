import R248.ActualSphereBoundedKernel
import R248.ActualSphereTauUpper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000

lemma sphereParseval {d:ℕ} [Fact (0<d)] (x:SphereL2 d):
    HasSum (fun k:SphereHarmonicIndex d=>⟪x,sphereHilbertBasis d k⟫_ℝ^2) (‖x‖^2):=by
  have h:=(sphereHilbertBasis d).hasSum_inner_mul_inner x x
  simpa only [real_inner_comm (sphereHilbertBasis d _) x,←pow_two,real_inner_self_eq_norm_sq] using h

lemma sphereParseval_pos {d:ℕ} [Fact (0<d)] (x:SphereL2 d)
    (h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0):
    HasSum (fun j:SpherePosIndex d=>⟪x,sphereHilbertBasis d j.1⟫_ℝ^2) (‖x‖^2):=by
  let S:Set (SphereHarmonicIndex d):={k|0<k.1}
  have hs:=(sphereParseval x).summable
  have hsub:=hs.subtype S
  have hEq:=hs.tsum_subtype_add_tsum_subtype_compl S
  have hz:(∑' k:↑(Sᶜ),⟪x,sphereHilbertBasis d k.1⟫_ℝ^2)=0:=by
    have he:∀ k:↑(Sᶜ),⟪x,sphereHilbertBasis d k.1⟫_ℝ^2=0:=by
      intro k
      rw [h0 k.1 (by have H:k.1∉S:=k.2;change ¬0<k.1.1 at H;omega),zero_pow (by norm_num)]
    simp_rw [he]
    exact tsum_zero
  rw [hz,add_zero,(sphereParseval x).tsum_eq] at hEq
  exact hEq ▸ hsub.hasSum

lemma sphereRadial_receiver {d:ℕ} [Fact (0<d)] (x:SphereL2 d) (q:SphereVectorL2 d)
    {M:ℝ} (hM:0≤M) (h:∀ k,|⟪x,sphereHilbertBasis d k⟫_ℝ|≤M*|⟪q,sphereBasisRadial d k⟫_ℝ|):
    ‖x‖≤M*‖q‖:=by
  have hg:=sphereBasisRadial_ortho d
  have hS:Summable (fun k=>⟪q,sphereBasisRadial d k⟫_ℝ^2):=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.inner_products_summable q
  have hB:(∑' k,⟪q,sphereBasisRadial d k⟫_ℝ^2)≤‖q‖^2:=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.tsum_inner_products_le q
  have hBnd:∀ k,⟪x,sphereHilbertBasis d k⟫_ℝ^2≤M^2*⟪q,sphereBasisRadial d k⟫_ℝ^2:=by
    intro k
    have H:=pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    simpa [mul_pow,sq_abs] using H
  have H:‖x‖^2≤M^2*‖q‖^2:=by
    rw [←(sphereParseval x).tsum_eq]
    calc
      _≤∑' k,M^2*⟪q,sphereBasisRadial d k⟫_ℝ^2:=Summable.tsum_le_tsum hBnd (sphereParseval x).summable (hS.mul_left _)
      _≤_:=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  simpa [mul_pow] using H

lemma sphereTangent_receiver {d:ℕ} [Fact (0<d)] (hd:2≤d) (x:SphereL2 d) (q:SphereVectorL2 d)
    {M:ℝ} (hM:0≤M) (h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0)
    (h:∀ j:SpherePosIndex d,|⟪x,sphereHilbertBasis d j.1⟫_ℝ|≤M*|⟪q,sphereBasisGrad d j⟫_ℝ|):
    ‖x‖≤M*‖q‖:=by
  have hg:=sphereBasisGrad_ortho hd
  have hS:Summable (fun k=>⟪q,sphereBasisGrad d k⟫_ℝ^2):=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.inner_products_summable q
  have hB:(∑' k,⟪q,sphereBasisGrad d k⟫_ℝ^2)≤‖q‖^2:=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.tsum_inner_products_le q
  have hBnd:∀ k:SpherePosIndex d,⟪x,sphereHilbertBasis d k.1⟫_ℝ^2≤M^2*⟪q,sphereBasisGrad d k⟫_ℝ^2:=by
    intro k
    have H:=pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    simpa [mul_pow,sq_abs] using H
  have H:‖x‖^2≤M^2*‖q‖^2:=by
    rw [←(sphereParseval_pos x h0).tsum_eq]
    calc
      _≤∑' k,M^2*⟪q,sphereBasisGrad d k⟫_ℝ^2:=Summable.tsum_le_tsum hBnd (sphereParseval_pos x h0).summable (hS.mul_left _)
      _≤_:=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  simpa [mul_pow] using H

lemma sphereTangent_pos_smul {d:ℕ} [Fact (0<d)] (hd:2≤d) (j:SpherePosIndex d):
    sphereBasisTangent d j.1=Real.sqrt (tangentialLambda d j.1.1) • sphereBasisGrad d j:=by
  unfold sphereBasisGrad
  rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (sphereLambda_pos hd j.2)).ne',one_smul]

lemma sphereBoundedRInner {d:ℕ} [Fact (0<d)] (hd:3≤d) {r:ℝ} (hr:0<r) (hR:r≤sphereRhoEnd d)
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereRBoundedMap d r) q,sphereHilbertBasis d k⟫_ℝ =
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ :=by
  have h:=sphereRhoClamp_eq hr.le hR
  unfold sphereRBoundedMap
  rw [sphereKernel_radial_inner hd _ (by rwa [h]),h]
lemma sphereBoundedTInner {d:ℕ} [Fact (0<d)] (hd:3≤d) {r:ℝ} (hr:0<r) (hR:r≤sphereRhoEnd d)
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d k⟫_ℝ =
      (sphereTau d k.1 r/r)*⟪q,sphereBasisTangent d k⟫_ℝ :=by
  have h:=sphereRhoClamp_eq hr.le hR
  unfold sphereTBoundedMap
  rw [sphereKernel_tangent_inner hd _ (by rwa [h]),h]
lemma sphereBoundedTInner_pos {d:ℕ} [Fact (0<d)] (hd:3≤d) {r:ℝ} (hr:0<r) (hR:r≤sphereRhoEnd d)
    (q:SphereVectorL2 d) (j:SpherePosIndex d):
    ⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d j.1⟫_ℝ =
      (sphereTau d j.1.1 r/r)*Real.sqrt (tangentialLambda d j.1.1)*⟪q,sphereBasisGrad d j⟫_ℝ:=by
  rw [sphereBoundedTInner hd hr hR,sphereTangent_pos_smul (by omega) j,real_inner_smul_right]
  ring

lemma sphereRBounded_large {d:ℕ} [Fact (0<d)] (hd:3≤d) {r:ℝ} (hr:0<r) (hR:r≤sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereRBoundedMap d r) q‖≤2*(1-r)^(-(3/2:ℝ))*‖q‖:=by
  have hr1:=hR.trans_lt (sphereRhoEnd_lt_one d)
  apply sphereRadial_receiver _ q (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _))
  intro k
  rw [sphereBoundedRInner hd hr hR,abs_mul,abs_of_nonneg (sphereTauDr_large (by omega) k.1 hr hr1).1]
  exact mul_le_mul_of_nonneg_right (sphereTauDr_large (by omega) k.1 hr hr1).2 (abs_nonneg _)

lemma sphereRBounded_diff_small {d:ℕ} [Fact (0<d)] (hd:3≤d) {r s:ℝ} (hr:0<r) (hrs:r≤1/2)
    (hs:0<s) (hss:s≤1/2) (hR:r≤sphereRhoEnd d) (hS:s≤sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereRBoundedMap d r) q-sphereKernelLp (sphereRBoundedMap d s) q‖≤16*(r+s)*‖q‖:=by
  apply sphereRadial_receiver _ q (by positivity)
  intro k
  rw [inner_sub_left,sphereBoundedRInner hd hr hR,sphereBoundedRInner hd hs hS,←sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h1:=sphereTauDr_small (d:=d) (by omega) k.1 hr hrs
  have h2:=sphereTauDr_small (d:=d) (by omega) k.1 hs hss
  let a:=if k.1=1 then 1-1/(d:ℝ) else 0
  calc
    _=|(sphereTauDr d k.1 r-a)-(sphereTauDr d k.1 s-a)|:=by congr 1;ring
    _≤|sphereTauDr d k.1 r-a|+|sphereTauDr d k.1 s-a|:=abs_sub _ _
    _≤16*(r+s):=by unfold a;linarith [h1,h2]

lemma sphereTBounded_diff_small {d:ℕ} [Fact (0<d)] (hd:3≤d) {r s:ℝ} (hr:0<r) (hrs:r≤1/2)
    (hs:0<s) (hss:s≤1/2) (hR:r≤sphereRhoEnd d) (hS:s≤sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereTBoundedMap d r) q-sphereKernelLp (sphereTBoundedMap d s) q‖≤8*Real.sqrt (d:ℝ)*(r+s)*‖q‖:=by
  apply sphereTangent_receiver (by omega) _ q (by positivity)
  · intro k hk
    rw [inner_sub_left,sphereBoundedTInner hd hr hR,sphereBoundedTInner hd hs hS,sphereTangent_zero k hk,inner_zero_right,mul_zero,mul_zero,sub_zero]
  · intro j
    rw [inner_sub_left,sphereBoundedTInner_pos hd hr hR,sphereBoundedTInner_pos hd hs hS,←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    let a:=if j.1.1=1 then 1-1/(d:ℝ) else 0
    have h1:=sphereTau_div_small (d:=d) (by omega) j.1.1 hr hrs j.2
    have h2:=sphereTau_div_small (d:=d) (by omega) j.1.1 hs hss j.2
    have he:|sphereTau d j.1.1 r/r-sphereTau d j.1.1 s/s|≤
      |sphereTau d j.1.1 r/r-a|+|sphereTau d j.1.1 s/s-a|:=by
      rw [show sphereTau d j.1.1 r/r-sphereTau d j.1.1 s/s=
        (sphereTau d j.1.1 r/r-a)-(sphereTau d j.1.1 s/s-a) by ring]
      exact abs_sub _ _
    have H:=mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (tangentialLambda d j.1.1))
    rw [add_mul] at H
    have h1':|sphereTau d j.1.1 r/r-a| * Real.sqrt (tangentialLambda d j.1.1)≤8*Real.sqrt (d:ℝ)*r:=by unfold a;rw [mul_comm];exact h1
    have h2':|sphereTau d j.1.1 s/s-a| * Real.sqrt (tangentialLambda d j.1.1)≤8*Real.sqrt (d:ℝ)*s:=by unfold a;rw [mul_comm];exact h2
    linarith

lemma sphereKernel_decompose {d:ℕ} [Fact (0<d)] (r:ℝ) (q:SphereVectorL2 d):
    sphereKernelLp (sphereDBoundedMap d r) q=sphereKernelLp (sphereRBoundedMap d r) q+
      sphereKernelLp (sphereTBoundedMap d r) q:=by
  unfold sphereDBoundedMap sphereRBoundedMap sphereTBoundedMap sphereTangentMap
  rw [sphereKernelLp_sub]
  abel

lemma sphereRhoEnd_half {d:ℕ} (hd:1≤d):1/2≤sphereRhoEnd d:=by
  unfold sphereRhoEnd
  have h:(1:ℝ)≤d:=by exact_mod_cast hd
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

lemma sphereDBounded_diff_zero {d:ℕ} [Fact (0<d)] (hd:3≤d) {r:ℝ} (hr:0<r) (hr1:r≤1/2)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖≤48*Real.sqrt (d:ℝ)*r*‖q‖:=by
  have hR:=sphereRhoEnd_half (d:=d) (by omega)
  have hD:1≤Real.sqrt (d:ℝ):=by exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 1≤d by omega))
  let B:=48*Real.sqrt (d:ℝ)*r*‖q‖
  let F:=fun s:ℝ=>‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d s) q‖
  have hFc:Continuous F:=(continuous_const.sub (sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q)).norm
  have hF:∀ s∈Ioc (0:ℝ) r,F s≤B:=by
    intro s hs
    have h1:=sphereRBounded_diff_small hd hr hr1 hs.1 (hs.2.trans hr1) (hr1.trans hR) (hs.2.trans (hr1.trans hR)) q
    have h2:=sphereTBounded_diff_small hd hr hr1 hs.1 (hs.2.trans hr1) (hr1.trans hR) (hs.2.trans (hr1.trans hR)) q
    unfold F
    rw [sphereKernel_decompose r q,sphereKernel_decompose s q,show ∀ a b c e:SphereL2 d,a+b-(c+e)=(a-c)+(b-e) from fun _ _ _ _=>by abel]
    refine (norm_add_le _ _).trans ?_
    unfold B
    have H:(16+8*Real.sqrt (d:ℝ))*(r+s)≤48*Real.sqrt (d:ℝ)*r:=by
      have H1:(16:ℝ)+8*Real.sqrt (d:ℝ)≤24*Real.sqrt (d:ℝ):=by linarith
      have H2:r+s≤2*r:=by linarith [hs.2]
      nlinarith [mul_le_mul H1 H2 (add_nonneg hr.le hs.1.le) (by positivity:0≤24*Real.sqrt (d:ℝ))]
    exact (add_le_add h1 h2).trans (by nlinarith [mul_le_mul_of_nonneg_right H (norm_nonneg q)])
  have hClosed:IsClosed {s|F s≤B}:=isClosed_le hFc continuous_const
  have hIncl:closure (Ioc (0:ℝ) r)⊆{s|F s≤B}:=closure_minimal hF hClosed
  exact hIncl (by rw [closure_Ioc hr.ne];exact ⟨le_rfl,hr.le⟩)

#print axioms sphereDBounded_diff_zero
#print axioms sphereRBounded_large
end
end R248.Actual
