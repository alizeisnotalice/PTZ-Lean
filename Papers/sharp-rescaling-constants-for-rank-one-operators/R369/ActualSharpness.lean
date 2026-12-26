import R369.ActualFiniteUpper
import R369.ActualQuadrature
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]

def basisAxis (d:ℕ) (i:Fin d):Euc 𝕜 d:=EuclideanSpace.single i 1
lemma basisAxis_norm {d:ℕ} (i:Fin d):‖basisAxis (𝕜:=𝕜) d i‖=1:=by simp [basisAxis]
lemma basisAxis_inner {d:ℕ} (i:Fin d) (x:Euc 𝕜 d):
    inner 𝕜 x (basisAxis (𝕜:=𝕜) d i)=star (x i):=by
  classical
  rw [PiLp.inner_apply]
  simp only [basisAxis,EuclideanSpace.single_apply,Pi.single_apply]
  rw [sum_eq_single i]
  · rw [RCLike.inner_apply,starRingEnd_apply];simp only [if_true,mul_one,one_mul]
  · intro j _ hj;simp [hj]
  · simp

lemma identity_moment_mem {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d) (hf:∀ i,‖f i‖=1):
    (fun _:ι=>1/(d:ℝ))∈momentHull (𝕜:=𝕜) f:=by
  apply subset_closure
  apply mem_convexHull_of_exists_fintype (fun _:Fin d=>1/(d:ℝ))
    (fun j=>momentVector (𝕜:=𝕜) f (basisAxis (𝕜:=𝕜) d j))
  · intro i;positivity
  · simp [sum_const,nsmul_eq_mul,Fintype.card_fin,show (d:ℝ)≠0 by positivity]
  · intro j
    exact ⟨basisAxis (𝕜:=𝕜) d j,by rw [mem_closedBall,dist_zero_right,basisAxis_norm],rfl⟩
  · funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,momentVector,basisAxis_inner,norm_star,←mul_sum]
    rw [show ∑ j:Fin d,‖f i j‖^2=‖f i‖^2 by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))],hf i,one_pow,mul_one]

/-- One actual finite family approximates the optimal dimensional constant
arbitrarily closely. All weights are genuine probability masses, products
are precisely the finite rank-one family in the manuscript. -/
theorem sharp_family {p q:ℕ} (hp:0<p) (hq:0<q) (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q)
    {δ:ℝ} (hδ:0<δ):
    ∃ n l:ℕ,∃ m:Fin l×Fin n→𝕜,∃ ψ:Fin l×Fin n→Euc 𝕜 p,∃ φ:Fin l×Fin n→Euc 𝕜 q,
      1/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ))≤rescalingCost m ψ φ ∧
      uncondNorm m ψ φ≤(A.μ+δ)*(B.μ+δ):=by
  obtain ⟨n,x,b,hx,hb,hbS,hbU⟩:=actual_sphere_quadrature A hδ
  obtain ⟨l,y,a,hy,ha,haS,haU⟩:=actual_sphere_quadrature B hδ
  let m:=fun z:Fin l×Fin n=>(a z.1*b z.2:𝕜)
  let ψ:=fun z:Fin l×Fin n=>x z.2
  let φ:=fun z:Fin l×Fin n=>y z.1
  refine ⟨n,l,m,ψ,φ,?_,?_⟩
  · have hU:=identity_moment_mem hq φ (fun i=>hy _)
    have hV:=identity_moment_mem hp ψ (fun i=>hx _)
    have H:=dual_le_cost m ψ φ hU hV
    unfold dualMass geoMass at H
    have hM (z:Fin l×Fin n):‖m z‖=a z.1*b z.2:=by
      simp [m,RCLike.norm_ofReal,abs_of_nonneg (ha z.1),abs_of_nonneg (hb z.2)]
    simp only [hM] at H
    rw [Fintype.sum_prod_type] at H
    have he: (∑ i:Fin l,∑ j:Fin n,a i*b j*Real.sqrt (1/(q:ℝ))*Real.sqrt (1/(p:ℝ)))=
        Real.sqrt (1/(q:ℝ))*Real.sqrt (1/(p:ℝ)):=by
      simp_rw [show ∀ i j,a i*b j*Real.sqrt (1/(q:ℝ))*Real.sqrt (1/(p:ℝ))=
        (a i*(Real.sqrt (1/(q:ℝ))*Real.sqrt (1/(p:ℝ))))*b j from fun i j=>by ring,
        ←mul_sum,hbS,mul_one,←sum_mul,haS,one_mul]
    rw [he,Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_div (by norm_num:0≤(1:ℝ))] at H
    convert H using 1
    ring
  · apply uncondNorm_le
    intro u v hu hv
    unfold uncondSum
    have hM (z:Fin l×Fin n):‖m z‖=a z.1*b z.2:=by simp [m,RCLike.norm_ofReal,abs_of_nonneg (ha z.1),abs_of_nonneg (hb z.2)]
    simp only [hM,ψ,φ,norm_inner_symm]
    rw [Fintype.sum_prod_type]
    have he:(∑ i:Fin l,∑ j:Fin n,a i*b j*‖inner 𝕜 u (x j)‖*‖inner 𝕜 v (y i)‖)=
        (∑ j:Fin n,b j*‖inner 𝕜 u (x j)‖)*(∑ i:Fin l,a i*‖inner 𝕜 v (y i)‖):=by
      rw [sum_mul_sum,sum_comm]
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
    rw [he]
    have hu':(∑ j:Fin n,b j*‖inner 𝕜 u (x j)‖)≤A.μ+δ:=(hbU u).trans (by
      simpa using mul_le_mul_of_nonneg_left hu (show 0≤A.μ+δ by linarith [A.μ_pos]))
    have hv':(∑ i:Fin l,a i*‖inner 𝕜 v (y i)‖)≤B.μ+δ:=(haU v).trans (by
      simpa using mul_le_mul_of_nonneg_left hv (show 0≤B.μ+δ by linarith [B.μ_pos]))
    exact mul_le_mul hu' hv' (sum_nonneg (fun i _=>mul_nonneg (ha i) (norm_nonneg _))) (by linarith [A.μ_pos])

def sharpConstant {p q:ℕ} (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q):ℝ:=
  1/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)*A.μ*B.μ)

theorem sharpConstant_le {p q:ℕ} (hp:0<p) (hq:0<q) (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q) {K:ℝ}
    (hK:0≤K) (h:∀ (n l:ℕ) (m:Fin l×Fin n→𝕜) (ψ:Fin l×Fin n→Euc 𝕜 p) (φ:Fin l×Fin n→Euc 𝕜 q),
      rescalingCost m ψ φ≤K*uncondNorm m ψ φ):
    sharpConstant A B≤K:=by
  have hP:0<Real.sqrt (p:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have hQ:0<Real.sqrt (q:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have hB (δ:ℝ) (hδ:0<δ):1/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ))≤K*((A.μ+δ)*(B.μ+δ)):=by
    obtain ⟨n,l,m,ψ,φ,hL,hU⟩:=sharp_family hp hq A B hδ
    exact (hL.trans (h n l m ψ φ)).trans (mul_le_mul_of_nonneg_left hU hK)
  have hlim:Tendsto (fun δ:ℝ=>K*((A.μ+δ)*(B.μ+δ))) (𝓝[>] 0) (𝓝 (K*(A.μ*B.μ))):=by
    have hc:Continuous (fun δ:ℝ=>K*((A.μ+δ)*(B.μ+δ))):=by fun_prop
    have hC:ContinuousWithinAt (fun δ:ℝ=>K*((A.μ+δ)*(B.μ+δ))) (Ioi 0) 0:=hc.continuousAt.continuousWithinAt
    exact (show Tendsto _ (𝓝[>] 0) (𝓝 (K*(A.μ*B.μ))) from by simpa only [add_zero] using hC.tendsto)
  have hLimit:1/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ))≤K*(A.μ*B.μ):=
    ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ;exact hB δ hδ)
  unfold sharpConstant
  apply (div_le_iff₀ (mul_pos (mul_pos (mul_pos hP hQ) A.μ_pos) B.μ_pos)).mpr
  have H:1≤K*(A.μ*B.μ)*(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)):=(div_le_iff₀ (mul_pos hP hQ)).mp hLimit
  nlinarith

end
end R369.Actual
