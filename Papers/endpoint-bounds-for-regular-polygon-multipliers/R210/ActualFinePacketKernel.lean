import R210.ActualFinePackets
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

lemma fineBase_tsupport_active (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (z:Plane)
    (hz:z∈tsupport (⇑(fineBase Q hQ m k i))):i∈groupActive m k:=by
  by_contra H
  unfold fineBase at hz
  rw [if_neg H] at hz
  change z∈closure (Function.support (fun _ :Plane=>(0:ℂ))) at hz
  simp at hz

lemma normalized_center_first {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    groupShear m k (packetCenter m i) 0=fineCenter m i/fineH m:=by
  unfold groupShear
  rw [shearEquiv_apply]
  rfl

/-- The concrete fine packet family on a common slope block satisfies the
uniform L∞ combination estimate. Constants are independent of annular depth,
refinement parameter, and number of packets. -/
theorem actual_fine_group_kernel (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q):
    ∃ C:ℝ,0<C∧∀ (j:ℕ) (m:ScaleLabel j) (k:CoarseLabel j) (c:FineLabel j→ℂ),
      (∑ i,‖c i‖^2)≤1→
      Integrable (fun z=>∑ i,c i*(finePacket Q hQ m k i).inverse z)∧
      (∫ z,‖∑ i,c i*(finePacket Q hQ m k i).inverse z‖)≤C:=by
  obtain ⟨B,hB,HB⟩:=normalizedPacket_uniform_energy bandProfile Q bandProfile_smooth hQ fineBump verticalBump 10000
  let C:=1+Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*5*B)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro j m k c hc
  let s:=fineBase Q hQ m k
  let A:=groupShear m k
  let center:=fun i:FineLabel j=>A (packetCenter m i)
  have hO:∀ ξ,((univ.filter fun i=>ξ-center i∈tsupport (⇑(s i))).card:ℝ)≤5:=by
    intro ξ
    let U:=univ.filter fun i=>ξ-center i∈tsupport (⇑(s i))
    let r:=fun i=>fineCenter m i/fineH m
    have hAct:∀ i∈U,i∈groupActive m k:=fun i hi=>fineBase_tsupport_active Q hQ m k i _ (mem_filter.mp hi).2
    have hWin:∀ i∈U,|r i-ξ 0|≤2:=by
      intro i hi
      have H:=fineBase_support Q hQ m k i (mem_filter.mp hi).2
      change |(ξ-center i) 0|≤2∧|(ξ-center i) 1|≤_ at H
      rw [PiLp.sub_apply,show center i 0=r i from normalized_center_first m k i,abs_sub_comm] at H
      exact H.1
    have hSep:∀ i∈U,∀ k'∈U,i≠k'→1≤|r i-r k'|:=by
      intro i hi k' hk' hne
      have H:=fineCenter_separated m (hAct i hi).1.1 (hAct k' hk').1.1 hne
      unfold r
      rw [←sub_div,abs_div,abs_of_pos (fineH_pos m)]
      exact (le_div_iff₀ (fineH_pos m)).mpr (by simpa using H)
    have H:=separated_window_card U r (show 0<(1:ℝ) by norm_num) (show 0≤(2:ℝ) by norm_num) hSep hWin
    change (U.card:ℝ)≤5
    linarith
  have hE:∀ i,∀ a:Fin 2,∀ n l:ℕ,n≤6→1≤ l→l≤2→(∫ ξ,‖partialIter a n (s i) ξ‖^l)≤B:=by
    intro i a n l hn hl hl'
    unfold s fineBase
    split_ifs with hi
    · exact HB _ (fine_active_param_bound m k i hi) a n l hn hl hl'
    · have hh:partialIter a n (0:𝓢(Plane,ℂ))=0:=by induction n with
        | zero=>rfl
        | succ n ih=>simp [partialIter,ih (by omega),specPartial]
      rw [hh]
      have H:l≠0:=by omega
      simp [H,hB]
  have H:=translated_packet_bessel s (fineBase_compact Q hQ m k) center hB hO (fun i=>hE i 0 0 2 (by norm_num) (by norm_num) (by norm_num))
    (fun a i=>hE i a 2 2 (by norm_num) (by norm_num) (by norm_num)) A c hc
  change Integrable (fun z=>∑ i,c i*(finePacket Q hQ m k i).inverse z)∧_ at H
  exact ⟨H.1,H.2.trans (by unfold C;linarith)⟩

end
end R210.Actual
