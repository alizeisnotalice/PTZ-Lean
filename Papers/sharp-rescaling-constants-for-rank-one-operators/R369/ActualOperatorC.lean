import R369.ActualSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma unitInner_norm_le (z:F) {M:ℝ} (hM:0≤M)
    (h:∀ y:F,‖y‖≤1→‖inner 𝕜 y z‖≤M):‖z‖≤M:=by
  by_cases hz:z=0
  · simpa [hz] using hM
  let y:=(‖z‖:𝕜)⁻¹ • z
  have hy:‖y‖=1:=by unfold y;rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have H:=h y hy.le
  unfold y at H
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)] at H
  have ht:‖z‖⁻¹*‖z‖^2=‖z‖:=by field_simp [norm_ne_zero_iff.mpr hz];ring
  rwa [ht] at H

lemma unimodular_alignment (z:𝕜):∃ a:𝕜,‖a‖=1 ∧ a*z=(‖z‖:𝕜):=by
  by_cases hz:z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  let a:=star z/(‖z‖:𝕜)
  refine ⟨a,?_,?_⟩
  · unfold a;rw [norm_div,norm_star,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  · unfold a
    rw [mul_comm,←mul_div_assoc]
    change z*(starRingEnd 𝕜) z/(‖z‖:𝕜)=_
    rw [RCLike.mul_conj]
    field_simp [show (‖z‖:𝕜)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hz]
    ring

def signedOperator (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ) (ε:ℕ→𝕜):E→L[𝕜]F:=
  ∑ i∈s,ε i • rankOne (m i) (ψ i) (φ i)

lemma signedPair (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ) (ε:ℕ→𝕜) (x:E) (y:F):
    inner 𝕜 y (signedOperator m ψ φ s ε x)=
      ∑ i∈s,ε i*(m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i)):=by
  unfold signedOperator
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,inner_smul_right,rankOne_apply]

lemma finiteUncond_eq_pairSum (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ) (x:E) (y:F):
    uncondSum (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x y=
      ∑ i∈s,‖m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i)‖:=by
  unfold uncondSum
  simp only [norm_mul,norm_inner_symm y]
  exact (sum_attach s (fun i=>‖m i‖*‖inner 𝕜 (ψ i) x‖*‖inner 𝕜 (φ i) y‖))

lemma signedOperator_norm_le (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ) (ε:ℕ→𝕜)
    (hε:∀ i,‖ε i‖≤1):
    ‖signedOperator m ψ φ s ε‖≤uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1):=by
  let C:=uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)
  have hC:0≤C:=uncondNorm_nonneg _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply unitInner_norm_le (𝕜:=𝕜) _ (mul_nonneg hC (norm_nonneg x))
  intro y hy
  rw [signedPair]
  apply (norm_sum_le _ _).trans
  have H:(∑ i∈s,‖ε i*(m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i))‖)≤
      ∑ i∈s,‖m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i)‖:=by
    apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε i)
  apply H.trans
  rw [←finiteUncond_eq_pairSum]
  exact (uncondSum_le_scaled (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x y).trans
    (mul_le_of_le_one_right (mul_nonneg hC (norm_nonneg x)) hy)

lemma uncondNorm_le_signedBound (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ)
    {M:ℝ} (hM:0≤M) (h:∀ ε:ℕ→𝕜,(∀ i,‖ε i‖=1)→‖signedOperator m ψ φ s ε‖≤M):
    uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)≤M:=by
  apply uncondNorm_le
  intro x y hx hy
  choose ε hε he using (fun i:ℕ=>unimodular_alignment (m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i)))
  have hEq:‖inner 𝕜 y (signedOperator m ψ φ s ε x)‖=
      uncondSum (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x y:=by
    rw [signedPair]
    simp_rw [he]
    rw [←RCLike.ofReal_sum,RCLike.norm_ofReal,abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _)),finiteUncond_eq_pairSum]
  rw [←hEq]
  calc
    _≤‖y‖*‖signedOperator m ψ φ s ε x‖:=norm_inner_le_norm _ _
    _≤‖signedOperator m ψ φ s ε x‖:=mul_le_of_le_one_left (norm_nonneg _) hy
    _≤‖signedOperator m ψ φ s ε‖*‖x‖:=(signedOperator m ψ φ s ε).le_opNorm x
    _≤‖signedOperator m ψ φ s ε‖:=mul_le_of_le_one_right (norm_nonneg _) hx
    _≤M:=h ε hε

def signedC (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ s:Finset ℕ,⨆ ε:{ε:ℕ→𝕜//∀ i,‖ε i‖=1},ENNReal.ofReal ‖signedOperator m ψ φ s ε.1‖

theorem seriesC_eq_signedC (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):
    seriesC m ψ φ=signedC m ψ φ:=by
  apply le_antisymm
  · by_cases hTop:signedC m ψ φ=⊤
    · rw [hTop];exact le_top
    let M:ℝ:=(signedC m ψ φ).toReal
    have hM:0≤M:=ENNReal.toReal_nonneg
    have hEq:ENNReal.ofReal M=signedC m ψ φ:=ENNReal.ofReal_toReal hTop
    unfold seriesC
    apply iSup_le
    intro s
    rw [←hEq]
    apply ENNReal.ofReal_le_ofReal
    apply uncondNorm_le_signedBound m ψ φ s hM
    intro ε hε
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [hEq]
    exact (le_iSup (fun e:{e:ℕ→𝕜//∀ i,‖e i‖=1}=>ENNReal.ofReal ‖signedOperator m ψ φ s e.1‖) ⟨ε,hε⟩).trans
       (le_iSup (fun s:Finset ℕ=>⨆ e:{e:ℕ→𝕜//∀ i,‖e i‖=1},ENNReal.ofReal ‖signedOperator m ψ φ s e.1‖) s)
  · apply iSup_le;intro s;apply iSup_le;intro ε
    exact (ENNReal.ofReal_le_ofReal (signedOperator_norm_le m ψ φ s ε.1 (fun i=>(ε.2 i).le))).trans (series_finiteC_le m ψ φ s)

/-- Actual vector unconditional convergence gives finite C by two uniform
boundedness arguments, with genuine scalar absolute convergence. -/
theorem unconditional_seriesC_finite [CompleteSpace E] [CompleteSpace F]
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (h:∀ x:E,Summable (fun i=>rankOne (m i) (ψ i) (φ i) x)):
    seriesC m ψ φ<⊤:=by
  let I:=(Finset ℕ)×{ε:ℕ→𝕜//∀ i,‖ε i‖=1}
  let S:=fun j:I=>signedOperator m ψ φ j.1 j.2.1
  have hScalar (x:E) (y:F):Summable (fun i=>‖inner 𝕜 y (rankOne (m i) (ψ i) (φ i) x)‖):=
    (((innerSL 𝕜 y).hasSum (h x).hasSum).summable).norm
  have hPoint (x:E):∃ M:ℝ,∀ j:I,‖S j x‖≤M:=by
    let L:=fun j:I=>innerSL 𝕜 (S j x)
    have hL (y:F):∃ M:ℝ,∀ j:I,‖L j y‖≤M:=by
      refine ⟨∑' i,‖inner 𝕜 y (rankOne (m i) (ψ i) (φ i) x)‖,?_⟩
      intro j
      change ‖inner 𝕜 (S j x) y‖≤_
      rw [norm_inner_symm]
      unfold S
      rw [signedPair]
      apply (norm_sum_le _ _).trans
      have H:∀ i,‖j.2.1 i*(m i*inner 𝕜 (ψ i) x*inner 𝕜 y (φ i))‖=
        ‖inner 𝕜 y (rankOne (m i) (ψ i) (φ i) x)‖:=by
        intro i
        rw [norm_mul,j.2.2,one_mul,rankOne_apply,inner_smul_right]
      simp_rw [H]
      exact (hScalar x y).sum_le_tsum j.1 (fun _ _=>norm_nonneg _)
    obtain ⟨M,hM⟩:=banach_steinhaus (g:=L) hL
    exact ⟨M,fun j=>by simpa only [L,innerSL_apply_norm] using hM j⟩
  obtain ⟨M,hM⟩:=banach_steinhaus (g:=S) hPoint
  rw [seriesC_eq_signedC]
  apply lt_of_le_of_lt (b:=ENNReal.ofReal M) _ ENNReal.ofReal_lt_top
  apply iSup_le;intro s;apply iSup_le;intro ε
  exact ENNReal.ofReal_le_ofReal (hM (s,ε))

end
end R369.Actual
