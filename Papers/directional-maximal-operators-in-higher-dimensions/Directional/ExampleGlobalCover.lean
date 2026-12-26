import Directional.ExampleBlockCover
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def J (n:ℕ) (c d:ℝ):ℝ:=amplitude n*max (|c| *sigma n) |d|
def nearBlock (A B c d:ℝ) (n:ℕ):Prop:=J n c d/4 ≤ |c*B-d*A| ∧ |c*B-d*A| ≤ 4*J n c d

lemma J_pos (n:ℕ) {c d:ℝ} (hcd:c≠0∨d≠0):0 < J n c d:=by
  unfold J
  apply mul_pos (amplitude_pos _)
  rcases hcd with hc|hd
  · exact (mul_pos (abs_pos.mpr hc) (sigma_pos n)).trans_le (le_max_left _ _)
  · exact (abs_pos.mpr hd).trans_le (le_max_right _ _)

lemma J_step {n:ℕ} (hn:2 ≤ n) (c d:ℝ):J (n+1) c d ≤ J n c d*q^2:=by
  have hs:sigma (n+1) ≤ sigma n:=by
    unfold sigma
    exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
  have hm:max (|c| *sigma (n+1)) |d| ≤ max (|c| *sigma n) |d|:=
    max_le_max (mul_le_mul_of_nonneg_left hs (abs_nonneg c)) le_rfl
  unfold J
  calc
    _ ≤ (amplitude n*q^2)*max (|c| *sigma n) |d|:=
      mul_le_mul (amplitude_step_le hn) hm ((abs_nonneg d).trans (le_max_right _ _))
        (mul_nonneg (amplitude_pos _).le (sq_nonneg _))
    _=_:=by ring

lemma J_antitone (c d:ℝ):Antitone (fun n=>J (n+2) c d):=
  antitone_nat_of_succ_le (fun n=>by
    rw [show n+1+2=n+2+1 by omega]
    exact (J_step (by omega) c d).trans (by
      have h:0 ≤ J (n+2) c d:=mul_nonneg (amplitude_pos _).le ((abs_nonneg d).trans (le_max_right _ _))
      simpa using mul_le_mul_of_nonneg_left q2_lt_one.le h))

lemma J_sep {j k:ℕ} (hj:2 ≤ j) (hjk:j<k) (c d:ℝ):J k c d ≤ J j c d*q^2:=by
  have hk:j+1 ≤ k:=by omega
  have H:=J_antitone c d (show j+1-2 ≤ k-2 by omega)
  have h1:j+1-2+2=j+1:=by omega
  have h2:k-2+2=k:=by omega
  dsimp at H
  rw [h1,h2] at H
  exact H.trans (J_step hj c d)

lemma near_unique {A B c d:ℝ} (hcd:c≠0∨d≠0)
    {j k:ℕ} (hj:2 ≤ j) (hk:2 ≤ k)
    (h1:nearBlock A B c d j) (h2:nearBlock A B c d k):j=k:=by
  by_contra! Hne
  rcases lt_or_gt_of_ne Hne with H|H
  · have HJ:=J_sep hj H c d
    have hpos:=J_pos j hcd
    have HH:=mul_le_mul_of_nonneg_left (show 4*q^2<1/4 by norm_num [q]).le hpos.le
    have HH':4*J k c d<J j c d/4:=by
      have H': (J j c d)*(4*q^2)<J j c d*(1/4):=
        mul_lt_mul_of_pos_left (by norm_num [q]) hpos
      linarith
    unfold nearBlock at h1 h2
    linarith
  · have HJ:=J_sep hk H c d
    have hpos:=J_pos k hcd
    have HH':4*J j c d<J k c d/4:=by
      have H': (J k c d)*(4*q^2)<J k c d*(1/4):=
        mul_lt_mul_of_pos_left (by norm_num [q]) hpos
      linarith
    unfold nearBlock at h1 h2
    linarith

lemma ordinary_block_det {n:ℕ} (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    J n c d/2 ≤ |c*(B+amplitude n*sigma n)-d*(A+amplitude n)|:=by
  let w:=c*B-d*A
  let a:=amplitude n*(c*sigma n-d)
  have hpos:=J_pos n hcd
  have H:=ordinary_difference (sigma_pos n) h1
  have hlow:(9/10)*J n c d ≤ |a|:=by
    rw [show a=amplitude n*(c*sigma n-d) from rfl,abs_mul,abs_of_pos (amplitude_pos _)]
    unfold J
    have hh:=mul_le_mul_of_nonneg_left H.1 (amplitude_pos n).le
    linarith
  have hupp:|a| ≤ (11/10)*J n c d:=by
    rw [show a=amplitude n*(c*sigma n-d) from rfl,abs_mul,abs_of_pos (amplitude_pos _)]
    unfold J
    have hh:=mul_le_mul_of_nonneg_left H.2 (amplitude_pos n).le
    linarith
  have hf:c*(B+amplitude n*sigma n)-d*(A+amplitude n)=w+a:=by dsimp [w,a];ring
  rw [hf]
  have H1:=abs_sub_abs_le_abs_sub w (-a)
  have H2:=abs_sub_abs_le_abs_sub a (-w)
  rw [abs_neg,sub_neg_eq_add] at H1 H2
  rw [add_comm a w] at H2
  unfold nearBlock at h2
  push_neg at h2
  by_cases ht:J n c d/4 ≤ |w|
  · have H:=h2 ht
    linarith
  · have H:=lt_of_not_ge ht
    linarith

lemma ordinary_block_tail {n:ℕ} (hn:2 ≤ n) (s:word n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    |tail s 0 n| *max |c| (|d| *t s) ≤ 
      |c*(B+amplitude n*sigma n)-d*(A+amplitude n)| *t s/4:=by
  rw [abs_of_nonneg (tail_nonneg _ _ _)]
  have hb:=ordinary_block_det A B c d hcd h1 h2
  have ht:tail s 0 n ≤ 3*amplitude n*sigma n*tau n*q^2:=by
    have H:=tail_bound s 0 n
    rw [delta_zero] at H
    linarith
  have hτ:=tau_le_t hn s
  have hgate:sigma n*tau n*max |c| (|d| *t s) ≤ t s*max (|c| *sigma n) |d|:=by
    rw [mul_max_of_nonneg _ _ (mul_nonneg (sigma_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · have H:sigma n*tau n*|c| ≤ t s*(|c| *sigma n):=by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (sigma_pos n).le (abs_nonneg c))
        nlinarith
      exact H.trans (le_max_left _ _)
    · have H:sigma n*tau n*(|d| *t s) ≤ t s*|d|:=by
        have H:=mul_le_one₀ (sigma_le_one n) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith
      exact H.trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right ht (le_trans (abs_nonneg c) (le_max_left |c| (|d| *t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*amplitude n*q^2 by
    exact mul_nonneg (mul_nonneg (by norm_num) (amplitude_pos _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hb (t_pos s).le
  have hq:3*q^2 ≤ 1/8:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (J_pos n hcd).le (t_pos s).le)
  unfold J at H3 H4
  nlinarith

theorem actual_ordinary_block_first {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    SimpleCover 3 (range (fun s:word n=>quotient s A B c d)):=by
  have hW: c*(B+amplitude n*sigma n)-d*(A+amplitude n)≠0:=
    abs_pos.mp ((half_pos (J_pos n hcd)).trans_le (ordinary_block_det A B c d hcd h1 h2))
  have H:=actual_first_order_cover (fun s:word n=>t s) (fun s=>tail s 0 n) (fun s=>t_pos s)
    (t_separated n) (A+amplitude n) (B+amplitude n*sigma n) c d hW
    (fun s=>ordinary_block_tail hn s A B c d hcd h1 h2)
  have hf:(fun s:word n=>(A+amplitude n+(B+amplitude n*sigma n)*t s+tail s 0 n)/(c+d*t s))=
    fun s:word n=>quotient s A B c d:=by
    funext s
    unfold quotient z
    congr 1
    ring
  rwa [hf] at H

def globalQ (A B c d:ℝ) (s:GlobalLeaf):ℝ:=quotient s.2 A B c d
def ordinaryLeaves (A B c d:ℝ):Set GlobalLeaf:=
  {s|¬exception c d (sigma s.1.val) ∧ ¬nearBlock A B c d s.1.val}
def exceptionalLeaves1 (c d:ℝ):Set GlobalLeaf:=
  {s|exception c d (sigma s.1.val)}
def exceptionalLeaves2 (A B c d:ℝ):Set GlobalLeaf:=
  {s|nearBlock A B c d s.1.val}

lemma leaf_block_image_subset (A B c d:ℝ) (n:ℕ) (U:Set GlobalLeaf)
    (hU:∀ s∈U,s.1.val=n):
    globalQ A B c d '' U⊆range (fun s:word n=>quotient s A B c d):=by
  rintro x ⟨⟨⟨m,hm⟩,s⟩,hu,rfl⟩
  have he:m=n:=hU _ hu
  subst m
  exact ⟨s,rfl⟩

theorem actual_ordinary_leaves_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 11 3 (globalQ A B c d '' ordinaryLeaves A B c d):=by
  let U:=ordinaryLeaves A B c d
  let F:=globalQ A B c d
  let T:=fun s:U=>timeOf s.val
  let E:=fun s:U=>heightOf s.val
  let g:=fun s:U=>s.val.1.val-2
  have hId:∀ s:U,g s+2=s.val.1.val:=fun s=>by dsimp [g];have H:=s.val.1.property;omega
  have he:∀ s:U,amplitude (g s+2)/2 ≤ |E s| ∧ |E s| ≤ 2*amplitude (g s+2):=by
    intro s
    rw [hId]
    change amplitude s.val.1.val/2 ≤ |z s.val.2| ∧ |z s.val.2| ≤ 2*amplitude s.val.1.val
    rw [abs_of_nonneg ((amplitude_pos _).le.trans (z_lower s.val.2))]
    exact ⟨(show amplitude s.val.1.val/2 ≤ amplitude s.val.1.val by linarith [amplitude_pos s.val.1.val]).trans (z_lower _),z_upper s.val.1.property _⟩
  have hGroup:∀ j:ℕ,SimpleCover 3 ((fun s:U=>F s.val) '' {s:U|g s=j}):=by
    intro j
    let V:Set U:={s|g s=j}
    by_cases h:V.Nonempty
    · obtain ⟨s,hs⟩:=h
      have hs':g s=j:=hs
      have he:s.val.1.val=j+2:=(hId s).symm.trans (by rw [hs'])
      have hE1:¬exception c d (sigma (j+2)):=by rw [←he];exact s.property.1
      have hE2:¬nearBlock A B c d (j+2):=by rw [←he];exact s.property.2
      apply simpleCover_mono (actual_ordinary_block_first (n:=j+2) (by omega) A B c d hcd hE1 hE2)
      rintro x ⟨u,hu,rfl⟩
      have hu':g u=j:=hu
      have H:u.val.1.val=j+2:=(hId u).symm.trans (by rw [hu'])
      exact leaf_block_image_subset A B c d (j+2) {u.val} (fun t ht=>by have hEq:t=u.val:=ht;rw [hEq];exact H) ⟨u.val,rfl,rfl⟩
    · change SimpleCover 3 ((fun s:U=>F s.val) '' V)
      rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simpleCover_empty 3
  have H:=actual_combine_groups T E g (fun j=>amplitude (j+2)) (fun j=>tau (j+2))
    A B c d hcd 3 (by norm_num)
    (fun i=>t_pos i.val.2) (fun i=>t_le_one i.val.2)
    (separated_subtype timeOf_separated U)
    (fun j=>amplitude_pos _) (fun j=>⟨tau_pos _,tau_le_one _⟩)
    actual_amplitude_sep (fun s=>by change tau (g s+2) ≤ t s.val.2;rw [hId];exact tau_le_t s.val.1.property s.val.2) he hGroup
  change SecondCover 11 3 (range (fun s:U=>F s.val)) at H
  rwa [range_subtype_image] at H

theorem actual_exceptional_leaves_one (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves1 c d):=by
  by_cases h:(exceptionalLeaves1 c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact exceptional_unique sigma_pos (fun _ _=>sigma_scales_sep) hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _

theorem actual_exceptional_leaves_two (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves2 A B c d):=by
  by_cases h:(exceptionalLeaves2 A B c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact near_unique hcd s.1.property i.1.property hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _

/-- Full global 59-piece exact uniform order-two estimate before
undoing row operations, with three simple pieces in every annulus. -/
theorem actual_normalized_global_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 59 3 (range (globalQ A B c d)):=by
  apply secondCover_mono (secondCover_union (secondCover_union (actual_ordinary_leaves_cover A B c d hcd)
    (actual_exceptional_leaves_one A B c d hcd)) (actual_exceptional_leaves_two A B c d hcd))
  rintro x ⟨s,rfl⟩
  by_cases h:exception c d (sigma s.1.val)
  · exact Or.inl (Or.inr ⟨s,h,rfl⟩)
  by_cases h':nearBlock A B c d s.1.val
  · exact Or.inr ⟨s,h',rfl⟩
  exact Or.inl (Or.inl ⟨s,⟨h,h'⟩,rfl⟩)

end Example
end
end Directional
