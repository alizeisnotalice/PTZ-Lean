import R210.ActualFinePacketIdentity
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual L² frequency overlap at a fixed refinement scale within an
annulus. Every physical fine packet has one group, and width ≤2h in x. -/
theorem actual_fine_frequency_one (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) {j:ℕ} (m:ScaleLabel j) (ξ:Plane):
    (∑ k:CoarseLabel j,∑ i:FineLabel j,‖finePacket Q hQ m k i ξ‖^2)≤5:=by
  let U:=univ.filter (fun i:FineLabel j=>activeFine m i∧|ξ 0-fineCenter m i|≤2*fineH m)
  have hU:(U.card:ℝ)≤5:=by
    have H:=separated_window_card U (fineCenter m) (fineH_pos m)
      (mul_nonneg (by norm_num:0≤(2:ℝ)) (fineH_pos m).le)
      (fun i hi k hk hne=>fineCenter_separated m (mem_filter.mp hi).2.1.1 (mem_filter.mp hk).2.1.1 hne)
      (fun i hi=>by rw [abs_sub_comm];exact (mem_filter.mp hi).2.2)
    apply (mul_le_mul_right (fineH_pos m)).mp
    linarith
  have H1:∀ i:FineLabel j,∑ k:CoarseLabel j,‖finePacket Q hQ m k i ξ‖^2=
      ‖finePacket Q hQ m (blockIndex m i) i ξ‖^2:=by
    intro i
    apply sum_eq_single (blockIndex m i)
    · intro k hk hne
      rw [finePacket_fn,if_neg (show i∉groupActive m k from fun H=>hne H.2.symm),norm_zero,zero_pow (by norm_num)]
    · simp
  rw [sum_comm]
  simp_rw [H1]
  have H2:∀ i:FineLabel j,‖finePacket Q hQ m (blockIndex m i) i ξ‖^2 ≤ if i∈U then 1 else 0:=by
    intro i
    by_cases H:i∈U
    · rw [if_pos H]
      have HH:=pow_le_pow_left₀ (norm_nonneg _) (finePacket_bound Q hQ hQb m (blockIndex m i) i ξ) 2
      simpa using HH
    · rw [if_neg H]
      have HH:finePacket Q hQ m (blockIndex m i) i ξ=0:=by
        by_contra hn
        obtain ⟨h1,h2,h3⟩:=finePacket_nonzero Q hQ m (blockIndex m i) i ξ hn
        apply H
        exact mem_filter.mpr ⟨mem_univ _,⟨h1.1,h3⟩⟩
      simp [HH]
  refine (sum_le_sum (fun i _=>H2 i)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he:univ.filter (fun i=>i∈U)=U:=by ext i;simp
  rwa [he]

lemma fine_frequency_zero (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {j:ℕ} (m:ScaleLabel j) (ξ:Plane) (h:bandFn j ξ=0):
    (∑ k:CoarseLabel j,∑ i:FineLabel j,‖finePacket Q hQ m k i ξ‖^2)=0:=by
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro i hi
  rw [finePacket_fn]
  split_ifs <;> simp [h]

/-- At fixed refinement scale, all dyadic annuli together have true
frequency energy overlap at most 25, since only five annular depths can
contribute at a given frequency. -/
theorem actual_fine_frequency_all (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (J:Finset ℕ) (m:(j:{j//j∈J})→ScaleLabel j.val) (ξ:Plane):
    (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,∑ i:FineLabel j.val,
      ‖finePacket Q hQ (m j) k i ξ‖^2)≤25:=by
  let U:=univ.filter (fun j:{j//j∈J}=>bandFn j.val ξ≠0)
  have hU:(U.card:ℝ)≤5:=by
    by_cases H:U.Nonempty
    · obtain ⟨j0,hj0⟩:=H
      have Hc:U.card≤(range 5).card:=by
        apply card_le_card_of_injOn (fun j:{j//j∈J}=>j.val+2-j0.val)
        · intro j hj;apply Finset.mem_range.mpr
          have H:=band_scale_overlap (mem_filter.mp hj).2 (mem_filter.mp hj0).2
          omega
        · intro j hj k hk he
          apply Subtype.ext
          have H:=band_scale_overlap (mem_filter.mp hj).2 (mem_filter.mp hj0).2
          have H':=band_scale_overlap (mem_filter.mp hk).2 (mem_filter.mp hj0).2
          change j.val+2-j0.val=k.val+2-j0.val at he
          omega
      rw [card_range] at Hc
      exact_mod_cast Hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty,Nat.cast_zero];norm_num
  have H:∀ j:{j//j∈J},(∑ k:CoarseLabel j.val,∑ i:FineLabel j.val,‖finePacket Q hQ (m j) k i ξ‖^2) ≤ if j∈U then 5 else 0:=by
    intro j
    by_cases Hj:j∈U
    · rw [if_pos Hj];exact actual_fine_frequency_one Q hQ hQb (m j) ξ
    · rw [if_neg Hj,fine_frequency_zero Q hQ (m j) ξ (by simpa [U] using Hj)]
  refine (sum_le_sum (fun j _=>H j)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have he:univ.filter (fun j=>j∈U)=U:=by ext j;simp
  rw [he]
  linarith

end
end R210.Actual
