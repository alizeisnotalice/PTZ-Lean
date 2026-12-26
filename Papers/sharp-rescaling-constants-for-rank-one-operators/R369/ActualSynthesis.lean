import R369.ActualOperatorC
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma finite_bessel_scaled (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (s:Finset ℕ) (x:E):
    ∑ i∈s,‖inner 𝕜 (f i) x‖^2≤L*‖x‖^2:=by
  by_cases hx:x=0
  · simp [hx]
  let y:=(‖x‖:𝕜)⁻¹ • x
  have hy:‖y‖=1:=by unfold y;rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hxy:(‖x‖:𝕜) • y=x:=by
    unfold y;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]
  have H:=seriesBessel_finite_bound f hL h s y hy.le
  conv_lhs => rw [←hxy]
  simp_rw [inner_smul_right,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),mul_pow,←mul_sum]
  exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (mul_comm _ _)

lemma bessel_square_summable (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (x:E):
    Summable (fun i=>‖inner 𝕜 (f i) x‖^2):=
  summable_of_sum_le (fun i=>sq_nonneg _) (fun s=>finite_bessel_scaled f hL h s x)

lemma bessel_square_tsum (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (x:E):
    (∑' i,‖inner 𝕜 (f i) x‖^2)≤L*‖x‖^2:=by
  exact le_of_tendsto' (bessel_square_summable f hL h x).hasSum (fun s=>finite_bessel_scaled f hL h s x)

lemma finite_synthesis_bound (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (s:Finset ℕ) (c:ℕ→𝕜):
    ‖∑ i∈s,c i • f i‖≤Real.sqrt L*Real.sqrt (∑ i∈s,‖c i‖^2):=by
  let z:=∑ i∈s,c i • f i
  apply unitInner_norm_le (𝕜:=𝕜) z (by positivity)
  intro y hy
  unfold z
  rw [inner_sum]
  simp_rw [inner_smul_right]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul,norm_inner_symm y]
  have hCS:=sum_mul_sq_le_sq_mul_sq s (fun i=>‖c i‖) (fun i=>‖inner 𝕜 (f i) y‖)
  have hF:=seriesBessel_finite_bound f hL h s y hy
  have hC:0≤∑ i∈s,‖c i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hS:0≤∑ i∈s,‖c i‖*‖inner 𝕜 (f i) y‖:=sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply (sq_le_sq₀ hS (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hL,Real.sq_sqrt hC]
  exact hCS.trans ((mul_le_mul_of_nonneg_left hF hC).trans_eq (mul_comm _ _))

theorem synthesis_summable [CompleteSpace E] (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (c:ℕ→𝕜)
    (hc:Summable (fun i=>‖c i‖^2)):Summable (fun i=>c i • f i):=by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  let δ:ℝ:=(ε/(Real.sqrt L+1))^2
  have hδ:0<δ:=pow_pos (div_pos hε (by positivity)) _
  obtain ⟨s,hs⟩:=summable_iff_vanishing_norm.mp hc δ hδ
  refine ⟨s,fun t ht=>?_⟩
  have hT:=hs t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))] at hT
  apply (finite_synthesis_bound f hL h t c).trans_lt
  have hQ:Real.sqrt (∑ i∈t,‖c i‖^2)<ε/(Real.sqrt L+1):=by
    have H:=Real.sqrt_lt_sqrt (sum_nonneg (fun _ _=>sq_nonneg _)) hT
    rwa [show Real.sqrt δ=ε/(Real.sqrt L+1) from Real.sqrt_sq (div_nonneg hε.le (by positivity))] at H
  have H:=mul_lt_mul_of_pos_left hQ (show 0<Real.sqrt L+1 by positivity)
  have H':(Real.sqrt L+1)*(ε/(Real.sqrt L+1))=ε:=by field_simp
  rw [H'] at H
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans_lt H

theorem synthesis_tsum_bound [CompleteSpace E] (f:ℕ→E) {L:ℝ} (hL:0≤L)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal L) (c:ℕ→𝕜)
    (hc:Summable (fun i=>‖c i‖^2)):
    ‖∑' i,c i • f i‖≤Real.sqrt L*Real.sqrt (∑' i,‖c i‖^2):=by
  have hs:=synthesis_summable f hL h c hc
  apply le_of_tendsto' hs.hasSum.norm
  intro s
  exact (finite_synthesis_bound f hL h s c).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc.sum_le_tsum s (fun _ _=>sq_nonneg _))) (Real.sqrt_nonneg _))

/-- Actual Bessel analysis and synthesis give norm-convergent vector
series for every bounded coefficient sequence, including every sign
sequence, with no assumption that the operator series converges. -/
theorem factored_multiplier_summable [CompleteSpace F]
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (α β:ℕ→𝕜) (hab:∀ i,α i*star (β i)=m i)
    {L:ℝ} (hL:0≤L)
    (ha:seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)≤ENNReal.ofReal L)
    (hb:seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)≤ENNReal.ofReal L)
    (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1) (x:E):
    Summable (fun i=>z i • rankOne (m i) (ψ i) (φ i) x):=by
  let a:=fun i=>α i • φ i
  let b:=fun i=>β i • ψ i
  let c:=fun i=>z i*inner 𝕜 (b i) x
  have hC:Summable (fun i=>‖c i‖^2):=by
    apply summable_of_sum_le (fun i=>sq_nonneg _)
    intro s
    apply le_trans _ (finite_bessel_scaled b hL hb s x)
    apply sum_le_sum
    intro i _
    unfold c
    rw [norm_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz i))
  have H:=synthesis_summable a hL ha c hC
  have he (i:ℕ):c i • a i=z i • rankOne (m i) (ψ i) (φ i) x:=by
    rw [←rankOne_factorization (m i) (α i) (β i) (hab i),rankOne_apply,one_mul]
    change (z i*inner 𝕜 (b i) x) • a i=z i • (inner 𝕜 (b i) x • a i)
    exact (smul_smul (z i) (inner 𝕜 (b i) x) (a i)).symm
  simpa only [he] using H

theorem factor_multiplier_norm_bound [CompleteSpace F]
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (α β:ℕ→𝕜) (hab:∀ i,α i*star (β i)=m i)
    {L:ℝ} (hL:0≤L)
    (ha:seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)≤ENNReal.ofReal L)
    (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1) (x:E)
    (hb:seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)≤ENNReal.ofReal L):
    ‖∑' i,z i • rankOne (m i) (ψ i) (φ i) x‖≤
      Real.sqrt L*Real.sqrt (∑' i,‖inner 𝕜 (β i • ψ i) x‖^2):=by
  let a:=fun i=>α i • φ i
  let b:=fun i=>β i • ψ i
  let c:=fun i=>z i*inner 𝕜 (b i) x
  have hPoint (i:ℕ):‖c i‖^2≤‖inner 𝕜 (b i) x‖^2:=by
    unfold c;rw [norm_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz i))
  have hB:=bessel_square_summable b hL hb x
  have hC:Summable (fun i=>‖c i‖^2):=by
    apply summable_of_sum_le (fun i=>sq_nonneg _)
    intro s
    exact (sum_le_sum (fun i _=>hPoint i)).trans (finite_bessel_scaled b hL hb s x)
  have he (i:ℕ):c i • a i=z i • rankOne (m i) (ψ i) (φ i) x:=by
    rw [←rankOne_factorization (m i) (α i) (β i) (hab i),rankOne_apply,one_mul]
    change (z i*inner 𝕜 (b i) x) • a i=z i • (inner 𝕜 (b i) x • a i)
    exact (smul_smul (z i) (inner 𝕜 (b i) x) (a i)).symm
  have H:=synthesis_tsum_bound a hL ha c hC
  have HH:Real.sqrt (∑' i,‖c i‖^2)≤Real.sqrt (∑' i,‖inner 𝕜 (b i) x‖^2):=
    Real.sqrt_le_sqrt (hC.tsum_le_tsum hPoint hB)
  exact (by simpa only [he] using H : ‖∑' i,z i • rankOne (m i) (ψ i) (φ i) x‖≤_).trans
    (mul_le_mul_of_nonneg_left HH (Real.sqrt_nonneg _))

end
end R369.Actual
