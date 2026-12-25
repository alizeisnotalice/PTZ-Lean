import R210.ActualMultiplier
import R210.DyadicMax
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma variation_segment (m:ℕ→ℂ) (a B:ℕ):‖m (a+B) - m a‖≤∑ k∈range B,‖m (a+k+1) - m (a+k)‖:=by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ]
    have h:=norm_add_le (m (a+B+1) - m (a+B)) (m (a+B) - m a)
    have he:m (a+B+1) - m a=(m (a+B+1) - m (a+B))+(m (a+B) - m a):=by ring
    rw [←Nat.add_assoc,he]
    linarith

lemma variation_blocks (m:ℕ→ℂ) (B K:ℕ):
    ∑ k∈range K,‖m ((k+1)*B) - m (k*B)‖ ≤ ∑ j∈range (K*B),‖m (j+1) - m j‖:=by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ,Nat.succ_mul,sum_range_add]
    have h:=variation_segment m (K*B) B
    exact add_le_add ih h

lemma pow_mul_sub (L ℓ:ℕ) (h:ℓ≤L):2^(L-ℓ)*2^ℓ=2 ^ L:=by rw [←pow_add,Nat.sub_add_cancel h]

lemma logDepth_le (M:ℕ) : ((Nat.log 2 M+2:ℕ):ℝ)≤3*(Real.log (2+(M:ℝ)))/Real.log 2:=by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hpow:=Nat.pow_log_le_add_one 2 M
  have H: (2:ℝ)^Nat.log 2 M ≤ (M:ℝ)+1 :=by exact_mod_cast hpow
  have hlog' := Real.strictMonoOn_log.monotoneOn (show (2:ℝ)^Nat.log 2 M ∈ Set.Ioi 0 by simp)
    (show (M:ℝ)+1 ∈ Set.Ioi 0 by change 0<(M:ℝ)+1; positivity) H
  rw [Real.log_pow] at hlog'
  have hL:Real.log 2≤Real.log (2+(M:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hL':Real.log ((M:ℝ)+1)≤Real.log (2+(M:ℝ)):=Real.log_le_log (by positivity) (by linarith)
  rw [le_div_iff₀ hlog]
  push_cast
  nlinarith

/-- Actual finite L² energy of the chosen dyadic increments on each scale. -/
theorem actual_dyadic_energy (m:ℕ→Symbol) (f:L2) (L:ℕ) {TV:ℝ}
    (hTV:∀ ξ, ∑ k∈range (2 ^ L),‖m (k+1) ξ - m k ξ‖≤TV)
    (ℓ:ℕ) (hℓ:ℓ<L):
    ∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f‖^2≤TV^2*‖f‖^2:=by
  simp_rw [←T_subsymbol]
  rw [←Fin.sum_univ_eq_sum_range]
  apply frequency_energy_bound
  intro ξ
  change (∑ i:Fin (2^(L-ℓ)),‖m ((i.val+1)*2^ℓ) ξ - m (i.val*2^ℓ) ξ‖^2)≤_
  rw [Fin.sum_univ_eq_sum_range (fun i=>‖m ((i+1)*2^ℓ) ξ - m (i*2^ℓ) ξ‖^2)]
  apply R210.dyadic_block_l2_le_tv_sq (fun j=>m j ξ) ℓ _ TV
  unfold R210.blockInc
  exact (variation_blocks (fun j=>m j ξ) (2^ℓ) (2^(L-ℓ))).trans (by rw [pow_mul_sub L ℓ hℓ.le];exact hTV ξ)

def blockSq (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ) (x:Plane):ℝ:=
  ∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f x-T (m (k*2^ℓ)) f x‖^2

lemma blockSq_integrable (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ):Integrable (blockSq m f L ℓ):=by
  unfold blockSq
  apply integrable_finset_sum
  intro k hk
  apply (l2_energy_integrable (T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f)).congr
  filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
  rw [hx,Pi.sub_apply]

lemma blockSq_integral (m:ℕ→Symbol) (f:L2) (L ℓ:ℕ):
    ∫ x,blockSq m f L ℓ x=∑ k∈range (2^(L-ℓ)),‖T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f‖^2:=by
  unfold blockSq
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro k hk
    rw [l2_energy]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
    rw [hx,Pi.sub_apply]
  · intro k hk
    apply (l2_energy_integrable (T (m ((k+1)*2^ℓ)) f-T (m (k*2^ℓ)) f)).congr
    filter_upwards [Lp.coeFn_sub (T (m ((k+1)*2^ℓ)) f) (T (m (k*2^ℓ)) f)] with x hx
    rw [hx,Pi.sub_apply]

lemma square_sum_with_first (b:ℝ) (a:ℕ→ℝ) (L:ℕ):
    (b+∑ ℓ∈range L,a ℓ)^2 ≤ ((L:ℝ)+1)*(b^2+∑ ℓ∈range L,a ℓ^2):=by
  let S:Fin (L+1)→ℝ:=Fin.cases b (fun i:Fin L=>a i)
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin (L+1))) S (fun _=> (1:ℝ))
  simp [S,Fin.sum_univ_succ,Fin.sum_univ_eq_sum_range] at H
  rw [Fin.sum_univ_eq_sum_range (fun i=>a i^2)] at H
  simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using H

theorem dyadic_energy_pointwise (m:ℕ→Symbol) (f:L2) (L j:ℕ) (hj:j<2 ^ L) (x:Plane):
    ‖T (m j) f x‖^2≤((L:ℝ)+1)*(‖T (m 0) f x‖^2+∑ ℓ∈range L,blockSq m f L ℓ x):=by
  have h:=R210.dyadic_max_pointwise (fun i=>T (m i) f x) L j hj
  change ‖T (m j) f x‖≤‖T (m 0) f x‖+∑ ℓ∈range L,Real.sqrt (blockSq m f L ℓ x) at h
  have H:=square_sum_with_first ‖T (m 0) f x‖ (fun ℓ=>Real.sqrt (blockSq m f L ℓ x)) L
  have hnn:∀ ℓ,0≤blockSq m f L ℓ x:=fun ℓ=>sum_nonneg (fun _ _=>sq_nonneg _)
  simp_rw [Real.sq_sqrt (hnn _)] at H
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans H

/-- A measurable choice of any index has actual L² maximal energy.
No Mihklin/variation-to-norm hypothesis. This is a generic Fourier
PTZ receiver for true symbols on the plane. -/
theorem actual_dyadic_max_energy (m:ℕ→Symbol) (f:L2) (L:ℕ) {V:ℝ}
    (hV:0≤V) (h0:∀ ξ,‖m 0 ξ‖≤V)
    (hTV:∀ ξ,∑ k∈range (2 ^ L),‖m (k+1) ξ - m k ξ‖≤V)
    (g:Plane→ℝ) (hg:AEStronglyMeasurable g volume)
    (hchoose:∀ᵐ x ∂(volume:Measure Plane),∃ j<2 ^ L,g x=‖T (m j) f x‖):
    Integrable (fun x=>g x^2) ∧ (∫ x,g x^2)≤(((L:ℝ)+1)*V*‖f‖)^2:=by
  let Q:Plane→ℝ:=fun x=>((L:ℝ)+1)*(‖T (m 0) f x‖^2+∑ ℓ∈range L,blockSq m f L ℓ x)
  have hQ:Integrable Q:=((l2_energy_integrable (T (m 0) f)).add (integrable_finset_sum _ (fun ℓ _=>blockSq_integrable m f L ℓ))).const_mul _
  have hbound:∀ᵐ x ∂(volume:Measure Plane),g x^2≤Q x:=by
    filter_upwards [hchoose] with x hx
    obtain ⟨j,hj,hj'⟩:=hx
    rw [hj']
    exact dyadic_energy_pointwise m f L j hj x
  have hi:Integrable (fun x=>g x^2):=hQ.mono' (hg.pow 2) (hbound.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hx)
  refine ⟨hi,(integral_mono_ae hi hQ hbound).trans ?_⟩
  unfold Q
  rw [integral_const_mul,integral_add (l2_energy_integrable _) (integrable_finset_sum _ (fun ℓ _=>blockSq_integrable m f L ℓ)),
    ←l2_energy,integral_finset_sum _ (fun ℓ _=>blockSq_integrable m f L ℓ)]
  have h0' : ‖T (m 0) f‖^2≤V^2*‖f‖^2:=by rw [←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (T_norm_le _ h0 _) 2
  have hS:∑ ℓ∈range L,(∫ x,blockSq m f L ℓ x)≤(L:ℝ)*(V^2*‖f‖^2):=by
    calc
      _ ≤ ∑ ℓ∈range L,V^2*‖f‖^2:=sum_le_sum (fun ℓ hℓ=>by rw [blockSq_integral];exact actual_dyadic_energy m f L hTV ℓ (mem_range.mp hℓ))
      _ = _:=by simp
  calc
    _ ≤ ((L:ℝ)+1)*(V^2*‖f‖^2+(L:ℝ)*(V^2*‖f‖^2)):=mul_le_mul_of_nonneg_left (add_le_add h0' hS) (by positivity)
    _ = _:=by ring

end
end R210.Actual
