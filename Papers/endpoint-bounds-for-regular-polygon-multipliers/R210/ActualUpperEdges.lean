import R210.ActualPolygonEdges
import R210.ActualSmoothDiskProfiles
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def upperEdges (N:ℕ) (α:ℝ):Finset ℤ:=
  Finset.Icc ⌈((1/16:ℝ)-α)/angleStep N⌉ ⌊(Real.pi-1/16-α)/angleStep N⌋

lemma upperEdges_iff {N:ℕ} (hN:0 < N) (α:ℝ) (j:ℤ):
    j∈upperEdges N α↔1/16≤normalAngle N α j∧normalAngle N α j≤Real.pi-1/16:=by
  unfold upperEdges
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ (angleStep_pos hN),le_div_iff₀ (angleStep_pos hN)]
  unfold normalAngle
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma halfAngle_small {N:ℕ} (hN:128 ≤ N):Real.pi/(N:ℝ)<1/32:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
  rw [div_lt_iff₀ hn]
  have H:128≤(N:ℝ):=by exact_mod_cast hN
  linarith [Real.pi_lt_four]

lemma upperEdge_angles {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0<normalAngle N α j-Real.pi/(N:ℝ)∧normalAngle N α j+Real.pi/(N:ℝ)<Real.pi:=by
  have H:=(upperEdges_iff (by omega:0 < N) α j).mp hj
  have hA:=halfAngle_small hN
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

lemma upperEdges_nonempty {N:ℕ} (hN:128 ≤ N) (α:ℝ):(upperEdges N α).Nonempty:=by
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0 < N) α (Real.pi/2)
  have H:=abs_le.mp hj
  have hA:=halfAngle_small hN
  refine ⟨j,(upperEdges_iff (by omega:0 < N) α j).mpr ⟨?_,?_⟩⟩ <;> linarith [H.1,H.2,Real.pi_gt_three]

lemma upperEdges_card {N:ℕ} (hN:0 < N) (α:ℝ):(upperEdges N α).card≤N:=by
  by_cases H:(upperEdges N α).Nonempty
  · let lo:=⌈((1/16:ℝ)-α)/angleStep N⌉
    let hi:=⌊(Real.pi-1/16-α)/angleStep N⌋
    have hLo:lo∈upperEdges N α:=Finset.mem_Icc.mpr ⟨le_rfl,by obtain ⟨x,hx⟩:=H;exact (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2⟩
    have hHi:hi∈upperEdges N α:=Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hLo).2,le_rfl⟩
    have H1:=(upperEdges_iff hN α lo).mp hLo
    have H2:=(upperEdges_iff hN α hi).mp hHi
    have hStep:0<angleStep N:=angleStep_pos hN
    have H3:((hi:ℝ)-(lo:ℝ))*angleStep N≤Real.pi-1/8:=by unfold normalAngle at H1 H2;linarith [H1.1,H2.2]
    have H4:(hi-lo:ℤ)<(N:ℤ):=by
      by_contra! hn
      have h5:((N:ℕ):ℝ)≤(hi:ℝ)-(lo:ℝ):=by exact_mod_cast hn
      have h6:=mul_le_mul_of_nonneg_right h5 hStep.le
      have HE:(N:ℝ)*angleStep N=2*Real.pi:=by unfold angleStep;field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
      rw [HE] at h6
      linarith [Real.pi_pos]
    unfold upperEdges
    rw [Int.card_Icc]
    exact Int.toNat_le.mpr (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty];omega

lemma upperEdge_sin_lower {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    Real.sin (1/16)≤Real.sin (normalAngle N α j):=by
  have H:=(upperEdges_iff (by omega:0 < N) α j).mp hj
  rcases le_total (normalAngle N α j) (Real.pi/2) with h|h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h H.1
  · rw [←Real.sin_pi_sub (normalAngle N α j)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [H.2])

lemma upperEdge_sin_pos {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0<Real.sin (normalAngle N α j):=
  (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).trans_le (upperEdge_sin_lower hN hj)

lemma upperEdge_disjoint {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j k:ℤ}
    (hj:j∈upperEdges N α) (hk:k∈upperEdges N α) (hjk:j<k):
    edgeRight N α k≤edgeLeft N α j:=by
  have H1:=upperEdge_angles hN hj
  have H2:=upperEdge_angles hN hk
  have H:normalAngle N α j+Real.pi/(N:ℝ)≤normalAngle N α k-Real.pi/(N:ℝ):=by
    have hJK:(j:ℝ)+1 ≤ k:=by exact_mod_cast (by omega:j+1 ≤ k)
    unfold normalAngle angleStep
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
    apply (le_of_sub_nonneg _)
    ring_nf
    have H : 0 ≤ Real.pi * ((k:ℝ) - (j:ℝ) - 1) / N := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hn.le
    convert mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) H using 1 <;> ring
  have hp:0≤Real.pi/(N:ℝ):=by positivity
  have HC:=Real.strictAntiOn_cos.antitoneOn
    (show normalAngle N α j+Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨by linarith [H1.1,hp],H1.2.le⟩)
    (show normalAngle N α k-Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨H2.1.le,by linarith [H2.2,hp]⟩) H
  unfold edgeRight edgeLeft
  rw [vertex_previous]
  exact HC

lemma upperEdge_coverage {N:ℕ} (hN:128 ≤ N) (α:ℝ) {x:ℝ} (hx:|x|≤98/100):
    ∃ j∈upperEdges N α,x∈Set.Icc (edgeLeft N α j) (edgeRight N α j):=by
  let t:=Real.arccos x
  have hT:0≤t∧t≤Real.pi:=⟨Real.arccos_nonneg x,Real.arccos_le_pi x⟩
  have hcos:Real.cos t=x:=Real.cos_arccos (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  have ht:1/8≤t∧t≤Real.pi-1/8:=by
    have HC:98/100<Real.cos (1/8):=by linarith [Real.one_sub_sq_div_two_le_cos (x:=1/8)]
    constructor
    · by_contra! hn
      have H:=Real.strictAntiOn_cos.antitoneOn ⟨hT.1,hT.2⟩ ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ hn.le
      rw [hcos] at H
      linarith [(abs_le.mp hx).2]
    · by_contra! hn
      have H:=Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_gt_three],by linarith⟩ ⟨hT.1,hT.2⟩ hn.le
      rw [Real.cos_pi_sub,hcos] at H
      linarith [(abs_le.mp hx).1]
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0 < N) α t
  have hA:=halfAngle_small hN
  have H:=abs_le.mp hj
  have hj':j∈upperEdges N α:=(upperEdges_iff (by omega:0 < N) α j).mpr ⟨by linarith [H.2,ht.1],by linarith [H.1,ht.2]⟩
  refine ⟨j,hj',?_⟩
  have Hangle:=upperEdge_angles hN hj'
  unfold edgeLeft edgeRight
  rw [vertex_previous]
  change Real.cos (normalAngle N α j+Real.pi/(N:ℝ))≤x∧x≤Real.cos (normalAngle N α j-Real.pi/(N:ℝ))
  rw [←hcos]
  exact ⟨Real.strictAntiOn_cos.antitoneOn ⟨hT.1,hT.2⟩ ⟨by linarith [Hangle.1,Real.pi_pos],Hangle.2.le⟩ (by linarith [H.2]),
    Real.strictAntiOn_cos.antitoneOn ⟨Hangle.1.le,by linarith [Hangle.2,Real.pi_pos]⟩ ⟨hT.1,hT.2⟩ (by linarith [H.1])⟩

end
end R210.Actual
