import R157.HardyScalarDistance
import R157.LpChannelPack
import Mathlib.Analysis.Normed.Group.Tannery
namespace R157
open Set Filter Metric Complex Finset
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1300000

def hardyShrinkFun (a:ScalarHardy)(r:ℝ)(j:ℕ):ℂ:=(r:ℂ)^j*a j
lemma hardyShrink_mem (a:ScalarHardy){r:ℝ}(hr:0 ≤ r)(hr1:r ≤ 1):Memℓp (hardyShrinkFun a r) 2:=by
  apply memℓp_gen
  change Summable (fun n=>‖hardyShrinkFun a r n‖^(2:ℝ))
  rw [show (fun n=>‖hardyShrinkFun a r n‖^(2:ℝ))=(fun n=>‖hardyShrinkFun a r n‖^(2:ℕ)) by funext n;exact Real.rpow_natCast _ 2]
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun n=>?_ ) (lp_scalar_square_summable a)
  rw [hardyShrinkFun,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact pow_le_one₀ (pow_nonneg hr _) (pow_le_one₀ hr hr1)
def hardyShrink (a:ScalarHardy)(r:ℝ)(hr:0 ≤ r)(hr1:r ≤ 1):ScalarHardy:=
  ⟨hardyShrinkFun a r,hardyShrink_mem a hr hr1⟩
lemma hardyShrink_apply (a:ScalarHardy)(r:ℝ)(hr:0 ≤ r)(hr1:r ≤ 1)(j:ℕ):
    hardyShrink a r hr hr1 j=(r:ℂ)^j*a j:=rfl

lemma hardyShrink_fun (a:ScalarHardy){r:ℝ}(hr:0 ≤ r)(hr1:r<1){z:ℂ}(hz:‖z‖ ≤ 1):
    hardyScalarFun (hardyShrink a r hr hr1.le) z=hardyScalarFun a ((r:ℂ)*z):=by
  rw [hardyScalar_tsum,hardyScalar_tsum]
  apply tsum_congr
  intro n
  rw [hardyShrink_apply,mul_pow]
  ring

/-- Strong convergence of the honest radial coefficient contractions,
by dominated convergence in the true ℓ² norm. -/
theorem hardyShrink_tendsto (a:ScalarHardy):
    Tendsto (fun n=>hardyShrink a (hardyNearOne n) (hardyNearOne_pos n).le (hardyNearOne_lt n).le)
      atTop (𝓝 a):=by
  let F:=fun n=>hardyShrink a (hardyNearOne n) (hardyNearOne_pos n).le (hardyNearOne_lt n).le
  let g:=fun n j=>‖(F n-a) j‖^2
  have hD:Summable (fun j=>4*‖a j‖^2):=Summable.mul_left 4 (lp_scalar_square_summable a)
  have hPt:∀j:ℕ,Tendsto (fun n=>g n j) atTop (𝓝 (0:ℝ)):=by
    intro j
    have hC:Continuous (fun r:ℝ=>‖(r:ℂ)^j*a j-a j‖^2):=by fun_prop
    simpa [Function.comp_def,g,F,hardyShrink_apply,lp.coeFn_sub,Pi.sub_apply] using
      hC.continuousAt.tendsto.comp hardyNearOne_tendsto
  have hBound:∀ᶠn in atTop,∀j:ℕ,‖g n j‖ ≤ 4*‖a j‖^2:=by
    filter_upwards [] with n j
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖((hardyNearOne n:ℝ):ℂ)^j*a j-a j‖^2 ≤ _
    have hN:‖((hardyNearOne n:ℝ):ℂ)^j*a j‖ ≤ ‖a j‖:=by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hardyNearOne_pos n).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hardyNearOne_pos n).le (hardyNearOne_lt n).le)
    have H:‖((hardyNearOne n:ℝ):ℂ)^j*a j-a j‖ ≤ 2*‖a j‖:=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (((hardyNearOne n:ℝ):ℂ)^j*a j-a j)]
  have hL:=tendsto_tsum_of_dominated_convergence hD hPt hBound
  simp only [tsum_zero] at hL
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hL.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [dist_eq_norm]
  have H:‖F n-a‖^2=∑'j,g n j:=lp_square_norm _
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (H ▸ hn)

def hardyTrunc (a:ScalarHardy)(N:ℕ):ScalarHardy:=∑j∈Finset.range N,lp.single 2 j (a j)
lemma hardyTrunc_apply (a:ScalarHardy)(N j:ℕ):
    hardyTrunc a N j=if j<N then a j else 0:=by
  classical
  unfold hardyTrunc
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  by_cases hj:j<N
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro k hk hne;simp [hne.symm]
    · exact fun h=>False.elim (h (Finset.mem_range.mpr hj))
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    simp [show j ≠ k by intro he;subst k;exact hj (Finset.mem_range.mp hk)]
lemma hardyTrunc_tendsto (a:ScalarHardy):
    Tendsto (hardyTrunc a) atTop (𝓝 a):=(lp.hasSum_single (by simp:(2:ℝ≥0∞) ≠ ⊤) a).tendsto_sum_nat
lemma hardyTrunc_fun (a:ScalarHardy)(N:ℕ)(z:ℂ):
    hardyScalarFun (hardyTrunc a N) z=hardyPolynomial a N z:=by
  rw [hardyScalar_tsum]
  rw [tsum_eq_sum (s:=Finset.range N)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hardyTrunc_apply,if_pos (Finset.mem_range.mp hj)]
  · intro j hj
    rw [hardyTrunc_apply,if_neg (by simpa [Finset.mem_range] using hj),zero_mul]

lemma hardyShrink_abs_unit (a:ScalarHardy){r:ℝ}(hr:0 ≤ r)(hr1:r<1):
    Summable (fun j=>‖hardyShrink a r hr hr1.le j‖):=by
  simpa [hardyShrink_apply,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm]
    using hardyScalar_summable_norm a hr hr1

def HardyPolynomialClosedZeroFree (a:ScalarHardy):Prop:=
  (∃N:ℕ,∀j ≥ N,a j=0) ∧ ∀z∈closedBall (0:ℂ) 1,hardyScalarFun a z ≠ 0

/-- Every genuine zero-free Hardy coefficient vector is approximated
in its full norm by polynomials with no zeros even on the closed disk.
This is the scalar sufficiency portion of the source closure theorem. -/
theorem actual_scalar_zero_free_polynomial_dense (a:ScalarHardy)(ha:HardyZeroFree a)
    {ε:ℝ}(hε:0<ε):∃p:ScalarHardy,HardyPolynomialClosedZeroFree p ∧ ‖p-a‖<ε:=by
  have hT:=hardyShrink_tendsto a
  obtain ⟨n,hn⟩:∃n:ℕ,‖hardyShrink a (hardyNearOne n) (hardyNearOne_pos n).le
      (hardyNearOne_lt n).le-a‖<ε/2:=by
    have H:∀ᶠn in atTop,dist (hardyShrink a (hardyNearOne n) (hardyNearOne_pos n).le
        (hardyNearOne_lt n).le) a<ε/2:=(Metric.tendsto_nhds.mp hT) _ (half_pos hε)
    simpa [dist_eq_norm] using H.exists
  let r:=hardyNearOne n
  let b:=hardyShrink a r (hardyNearOne_pos n).le (hardyNearOne_lt n).le
  have hr:0 ≤ r:=(hardyNearOne_pos n).le
  have hr1:r<1:=hardyNearOne_lt n
  have hBz:∀z∈closedBall (0:ℂ) 1,hardyScalarFun b z ≠ 0:=by
    intro z hz
    have hN:‖z‖ ≤ 1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    rw [show b=hardyShrink a r hr hr1.le by rfl,hardyShrink_fun a hr hr1 hN]
    apply ha
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hN).trans_lt hr1
  have hAbs:=hardyShrink_abs_unit a hr hr1
  have hU:TendstoUniformlyOn (fun N=>hardyPolynomial b N) (hardyScalarFun b) atTop (closedBall 0 1):=by
    rw [show hardyScalarFun b=(fun z=>∑'n:ℕ,b n*z^n) by funext z;exact hardyScalar_tsum b z]
    apply tendstoUniformlyOn_tsum_nat hAbs
    intro j z hz
    have hN:‖z‖ ≤ 1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hN)
  have hC:ContinuousOn (hardyScalarFun b) (closedBall 0 1):=
    hU.continuousOn (Frequently.of_forall (fun N=>(hardyPolynomial_continuous b N).continuousOn))
  obtain ⟨z0,hz0,hMin⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hC.norm
  let c:=‖hardyScalarFun b z0‖/2
  have hc:0<c:=half_pos (norm_pos_iff.mpr (hBz z0 hz0))
  have hUF:= (Metric.tendstoUniformlyOn_iff.mp hU) c hc
  have hNF:= (Metric.tendsto_nhds.mp (hardyTrunc_tendsto b)) (ε/2) (half_pos hε)
  obtain ⟨N,hUN,hNN⟩:=(hUF.and hNF).exists
  let p:=hardyTrunc b N
  refine ⟨p,⟨⟨N,fun j hj=>by rw [hardyTrunc_apply,if_neg (not_lt.mpr hj)]⟩,?_⟩,?_⟩
  · intro z hz hZero
    rw [hardyTrunc_fun] at hZero
    have hD:=hUN z hz
    rw [dist_eq_norm,hZero,sub_zero] at hD
    have hM:‖hardyScalarFun b z0‖≤‖hardyScalarFun b z‖:=hMin hz
    unfold c at hD
    linarith [norm_nonneg (hardyScalarFun b z0)]
  · have hN:‖p-b‖<ε/2:=by simpa [p,dist_eq_norm] using hNN
    have hT:‖p-a‖ ≤ ‖p-b‖+‖b-a‖:=by
      rw [show p-a=(p-b)+(b-a) by abel]
      exact norm_add_le _ _
    linarith [hn,hN,hT]

/-- Exact scalar distance unchanged when restricting to zero-free
polynomials on the closed disk, the actual admissible polynomial
class for inversion. -/
theorem actual_scalar_polynomial_distance (j:ℕ)(hj:0<j):
    infDist (hardyMonomial j) {a:ScalarHardy|HardyPolynomialClosedZeroFree a}=
      Real.sqrt (1-hardyCoeffSup j^2):=by
  rw [←actual_zeroFree_Hardy_distance j hj]
  let S:Set ScalarHardy:={a|HardyPolynomialClosedZeroFree a}
  let T:Set ScalarHardy:={a|HardyZeroFree a}
  have hST:S⊆T:=fun a ha z hz=>ha.2 z (ball_subset_closedBall hz)
  have hS:S.Nonempty:=⟨hardyMonomial 0,by
    refine ⟨⟨1,?_⟩,?_⟩
    · intro j hj;simp [hardyMonomial,lp.single_apply,show j ≠ 0 by omega]
    · intro z hz;simp [hardyMonomial_fun]⟩
  apply le_antisymm _ (infDist_le_infDist_of_subset hST hS)
  -- use closure inclusion directly, not an attained minimizer
  have hClosure:T⊆closure S:=by
    intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p,hp,he⟩:=actual_scalar_zero_free_polynomial_dense a ha hε
    exact ⟨p,hp,by simpa [dist_eq_norm,norm_sub_rev] using he⟩
  rw [←infDist_closure]
  exact infDist_le_infDist_of_subset hClosure ⟨hardyMonomial 0,fun z hz=>by simp [hardyMonomial_fun]⟩
end
end R157
