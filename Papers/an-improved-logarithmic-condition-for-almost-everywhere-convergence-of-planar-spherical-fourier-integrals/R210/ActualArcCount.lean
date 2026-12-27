import R210.ActualArcOverlap
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual set of Minkowski-sum frequency pairs which can overlap at z. -/
def ArcCells.pairs {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C) (z:Plane):Finset (Fin M×Fin M):=
  univ.filter (fun ij=>z ∈ E.cell ij.1 + E.cell ij.2)

theorem ArcCells.pair_count {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0 < δ) (hb:0 < b) (hB:0≤B) (hC:0≤C) (z:Plane):
    ((E.pairs z).card:ℝ)≤2*(1+2*(B+Real.sqrt (4*C))/b)^2:=by
  let W:ℝ:=(B+Real.sqrt (4*C))*δ
  let Δ:=b*δ
  let D:=1+2*(B+Real.sqrt (4*C))/b
  have hW:0≤W:=by dsimp [W];positivity
  have hΔ:0<Δ:=mul_pos hb hδ
  have hD:0≤D:=by dsimp [D];positivity
  by_cases hEmpty:(E.pairs z).Nonempty
  · obtain ⟨ij,hij⟩:=hEmpty
    have hz:z ∈ E.cell ij.1 + E.cell ij.2:=(mem_filter.mp hij).2
    obtain ⟨x,hx,y,hy,hxy⟩:=hz
    let U:Finset (Fin M):=univ.filter (fun i=>|E.center i-x 0|≤W)
    let V:Finset (Fin M):=univ.filter (fun i=>|E.center i-y 0|≤W)
    have hU:(U.card:ℝ)≤D:=by
      have H:=separated_window_card U E.center hΔ hW
        (fun i hi j hj hh=>E.center_distance i j hh hΔ.le) (fun i hi=>(mem_filter.mp hi).2)
      have H':(U.card:ℝ)≤(2*W+Δ)/Δ:=(le_div_iff₀ hΔ).mpr H
      convert H' using 1
      dsimp [D,W,Δ];field_simp [hb.ne',hδ.ne'];ring
    have hV:(V.card:ℝ)≤D:=by
      have H:=separated_window_card V E.center hΔ hW
        (fun i hi j hj hh=>E.center_distance i j hh hΔ.le) (fun i hi=>(mem_filter.mp hi).2)
      have H':(V.card:ℝ)≤(2*W+Δ)/Δ:=(le_div_iff₀ hΔ).mpr H
      convert H' using 1
      dsimp [D,W,Δ];field_simp [hb.ne',hδ.ne'];ring
    have hSub:E.pairs z⊆U×ˢV∪V×ˢU:=by
      intro kl hkl
      have hz':z ∈ E.cell kl.1 + E.cell kl.2:=(mem_filter.mp hkl).2
      obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
      have H:=E.pair_positions hδ.le hC hx hy hx' hy' hxy hxy'
      have Hc (i:Fin M) {p:Plane} (hp:p∈E.cell i) {a:ℝ}
          (h:|p 0-a|≤Real.sqrt (4*C)*δ):|E.center i-a|≤W:=by
        calc
          _ ≤ |E.center i-p 0|+|p 0-a|:=abs_sub_le _ _ _
          _ ≤ B*δ/2+Real.sqrt (4*C)*δ:=add_le_add (E.center_close hp) h
          _ ≤ W:=by dsimp [W];nlinarith
      rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
      · apply mem_union.mpr;left
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,Hc _ hx' (by rw [abs_sub_comm];exact h1)⟩,
          mem_filter.mpr ⟨mem_univ _,Hc _ hy' (by rw [abs_sub_comm];exact h2)⟩⟩
      · apply mem_union.mpr;right
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,Hc _ hx' (by rw [abs_sub_comm];exact h2)⟩,
          mem_filter.mpr ⟨mem_univ _,Hc _ hy' (by rw [abs_sub_comm];exact h1)⟩⟩
    have hCard: (E.pairs z).card≤(U×ˢV).card+(V×ˢU).card:=(Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [card_product,card_product] at hCard
    have hR:((E.pairs z).card:ℝ)≤(U.card:ℝ)*(V.card:ℝ)+(V.card:ℝ)*(U.card:ℝ):=by exact_mod_cast hCard
    have h1:=mul_le_mul hU hV (Nat.cast_nonneg _) hD
    change ((E.pairs z).card:ℝ)≤2*D^2
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R210.Actual
