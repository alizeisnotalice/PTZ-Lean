import R210.ActualRawArcPairs
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 3000000

def dyadicD (m:ℕ):ℝ:=2^m
def dyadicH (δ:ℝ) (m:ℕ):ℝ:=δ/dyadicD m
lemma dyadicD_pos (m:ℕ):0<dyadicD m:=pow_pos (by norm_num) _
lemma dyadicD_one (m:ℕ):1≤dyadicD m:=one_le_pow₀ (show (1:ℝ)≤2 by norm_num)
lemma dyadicH_pos {δ:ℝ} (hδ:0<δ) (m:ℕ):0<dyadicH δ m:=div_pos hδ (dyadicD_pos m)

/-- One genuine scale of fine separated arc packets, counted without a
width/thickness loss. Inactive padded cells may have arbitrary centers. -/
theorem multiscale_single_count {I:Type*} [Fintype I] {δ C:ℝ} (hδ:0<δ) (hC:0≤C)
    (m:ℕ) (cell:I → Set Plane) (r:I → ℝ) (good:I → I → Prop)
    (hCell:∀ i x,x∈cell i → (x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*δ^2∧|r i-x 0|≤dyadicH δ m)
    (hSep:∀ i j,i≠j → (cell i).Nonempty → (cell j).Nonempty → dyadicH δ m≤|r i-r j|)
    (hGood:∀ i j x y,good i j → x∈cell i → y∈cell j → (2 ≤ m) → dyadicD m*δ/2≤|x 0-y 0|)
    (z:Plane):
    ((univ.filter fun ij:I×I=>good ij.1 ij.2∧z∈cell ij.1+cell ij.2).card:ℝ)≤
      2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2:=by
  let T:=univ.filter fun ij:I×I=>good ij.1 ij.2∧z∈cell ij.1+cell ij.2
  let h:=dyadicH δ m
  let K:=1+16*C+2*Real.sqrt (4*C)
  let W:=K*h
  have hh:0<h:=dyadicH_pos hδ m
  have hK0:0≤K:=by dsimp [K];positivity
  have hW:0≤W:=mul_nonneg hK0 hh.le
  by_cases hEmpty:T.Nonempty
  · obtain ⟨ij,hij⟩:=hEmpty
    obtain ⟨gij,hz⟩:=(mem_filter.mp hij).2
    obtain ⟨x,hx,y,hy,hxy⟩:=hz
    let U:=univ.filter (fun i:I=>(cell i).Nonempty∧|r i-x 0|≤W)
    let V:=univ.filter (fun i:I=>(cell i).Nonempty∧|r i-y 0|≤W)
    have hU:(U.card:ℝ)≤1+2*K:=by
      have H:=separated_window_card U r hh hW (fun i hi j hj hh=>hSep i j hh (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1)
        (fun i hi=>(mem_filter.mp hi).2.2)
      apply (mul_le_mul_right hh).mp
      exact H.trans_eq (by unfold W;ring)
    have hV:(V.card:ℝ)≤1+2*K:=by
      have H:=separated_window_card V r hh hW (fun i hi j hj hh=>hSep i j hh (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1)
        (fun i hi=>(mem_filter.mp hi).2.2)
      apply (mul_le_mul_right hh).mp
      exact H.trans_eq (by unfold W;ring)
    have hSub:T⊆U×ˢV∪V×ˢU:=by
      intro kl hkl
      obtain ⟨gkl,hz'⟩:=(mem_filter.mp hkl).2
      obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
      have HS:=raw_pair_separation_square hδ.le hC (hCell _ _ hx).1 (hCell _ _ hy).1 (hCell _ _ hx').1 (hCell _ _ hy').1
        (hCell _ _ hx).2.1 (hCell _ _ hy).2.1 (hCell _ _ hx').2.1 (hCell _ _ hy').2.1 hxy hxy'
      let v:=|x 0-y 0|/2
      let v':=|x' 0-y' 0|/2
      have hv:0≤v:=by unfold v;positivity
      have hv':0≤v':=by unfold v';positivity
      have HS':|v^2-v'^2|≤4*C*δ^2:=by convert HS using 2 <;> unfold v v' <;> ring
      have hDist:|v-v'|≤(K-1)*h:=by
        by_cases hm:2 ≤ m
        · have Hlower:dyadicD m*δ/4≤v+v':=by
            have H:=hGood _ _ _ _ gij hx hy hm
            unfold v v';linarith [abs_nonneg (x' 0-y' 0)]
          rw [show v^2-v'^2=(v-v')*(v+v') by ring,abs_mul,abs_of_nonneg (add_nonneg hv hv')] at HS'
          have H:= (mul_le_mul_of_nonneg_left Hlower (abs_nonneg (v-v'))).trans HS'
          have hDp:=dyadicD_pos m
          have H1:|v-v'|≤16*C*h:=by
            apply le_of_mul_le_mul_right (a:=dyadicD m*δ/4) _ (by positivity)
            refine H.trans_eq ?_
            unfold h dyadicH;field_simp [hDp.ne'];ring
          exact H1.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith [Real.sqrt_nonneg (4*C)]) hh.le)
        · have hD:dyadicD m≤2:=by interval_cases m <;> norm_num [dyadicD]
          have H:=R210.sq_abs_sub_le_abs_sq_sub hv hv'
          have H1:=Real.sqrt_le_sqrt (H.trans HS')
          rw [Real.sqrt_sq (abs_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq hδ.le] at H1
          have H2:Real.sqrt (4*C)*δ≤2*Real.sqrt (4*C)*h:=by
            have hE:h*dyadicD m=δ:=div_mul_cancel₀ _ (dyadicD_pos m).ne'
            rw [←hE]
            nlinarith [mul_nonneg (Real.sqrt_nonneg (4*C)) (mul_nonneg hh.le (sub_nonneg.mpr hD))]
          exact H1.trans (H2.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith) hh.le))
      have H:=raw_pair_positions_from_square (mul_nonneg (show 0≤K-1 by unfold K;linarith [Real.sqrt_nonneg (4*C)]) hh.le) hDist hxy hxy'
      have HC (i:I) {p:Plane} (hp:p∈cell i) {a:ℝ} (H:|p 0-a|≤(K-1)*h):|r i-a|≤W:=
        (abs_sub_le _ _ _).trans ((add_le_add (hCell i p hp).2.2 H).trans_eq (by unfold W;ring))
      rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
      · apply mem_union.mpr;left
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,⟨⟨x',hx'⟩,HC _ hx' (by rwa [abs_sub_comm])⟩⟩,
          mem_filter.mpr ⟨mem_univ _,⟨⟨y',hy'⟩,HC _ hy' (by rwa [abs_sub_comm])⟩⟩⟩
      · apply mem_union.mpr;right
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,⟨⟨x',hx'⟩,HC _ hx' (by rwa [abs_sub_comm])⟩⟩,
          mem_filter.mpr ⟨mem_univ _,⟨⟨y',hy'⟩,HC _ hy' (by rwa [abs_sub_comm])⟩⟩⟩
    have hCard:T.card≤(U×ˢV).card+(V×ˢU).card:=(Finset.card_le_card hSub).trans (card_union_le _ _)
    rw [card_product,card_product] at hCard
    have hR:(T.card:ℝ)≤(U.card:ℝ)*(V.card:ℝ)+(V.card:ℝ)*(U.card:ℝ):=by exact_mod_cast hCard
    have HM:=mul_le_mul hU hV (Nat.cast_nonneg _) (by positivity:0≤1+2*K)
    change (T.card:ℝ)≤2*(1+2*K)^2
    nlinarith
  · have H:T=∅:=not_nonempty_iff_eq_empty.mp hEmpty
    change (T.card:ℝ)≤_
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R210.Actual
