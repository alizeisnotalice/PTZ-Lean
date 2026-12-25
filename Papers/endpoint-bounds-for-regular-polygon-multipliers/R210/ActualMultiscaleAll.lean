import R210.ActualMultiscaleCount
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2800000

lemma dyadic_scale_close {δ C:ℝ} (hδ:0<δ) (hC:0≤C) {L m n:ℕ} (hL:2≤L)
    (hLC:64*(1+C)≤dyadicD L^2) {u v:ℝ}
    (hu:0≤u) (hv:0≤v)
    (hSq:|u^2/4-v^2/4|≤4*C*δ^2)
    (hUp:v≤4*dyadicD n*δ) (hLow:2 ≤ m → dyadicD m*δ/2≤u):
    m ≤ n+L:=by
  by_cases hm:2 ≤ m
  · have H1:=pow_le_pow_left₀ (by unfold dyadicD;positivity:0≤dyadicD m*δ/2) (hLow hm) 2
    have H2:=pow_le_pow_left₀ hv hUp 2
    have H3:dyadicD m^2*δ^2≤(64*dyadicD n^2+64*C)*δ^2:=by
      nlinarith [le_of_abs_le hSq]
    have H4:dyadicD m^2≤64*dyadicD n^2+64*C:=(mul_le_mul_right (sq_pos_of_pos hδ)).mp H3
    have H5:64*dyadicD n^2+64*C≤dyadicD L^2*dyadicD n^2:=by
      have Hn:=pow_le_pow_left₀ zero_le_one (dyadicD_one n) 2
      have H6:=mul_le_mul_of_nonneg_right hLC (sq_nonneg (dyadicD n))
      nlinarith [mul_nonneg (by positivity:0≤64*C) (show 0≤dyadicD n^2-1 by norm_num only [one_pow] at Hn;linarith)]
    have H6:dyadicD m≤dyadicD (n+L):=by
      have H:=H4.trans H5
      have hP:dyadicD (n+L)=dyadicD n*dyadicD L:=by unfold dyadicD;rw [pow_add]
      rw [hP]
      have h0:0≤dyadicD n*dyadicD L:=mul_nonneg (dyadicD_pos n).le (dyadicD_pos L).le
      have h1:0≤dyadicD m:=(dyadicD_pos m).le
      nlinarith
    by_contra H
    have HH:dyadicD (n+L)<dyadicD m:=by unfold dyadicD;exact pow_lt_pow_right₀ (by norm_num) (lt_of_not_ge H)
    linarith
  · omega

/-- Constant total overlap over ALL refinement scales. The scale count
uses actual arc curvature, not an assumed disjoint-annuli statement. -/
theorem multiscale_all_count {I:Type*} [Fintype I] (M:ℕ) {δ C:ℝ} (hδ:0<δ) (hC:0≤C)
    (L:ℕ) (hL:2≤L) (hLC:64*(1+C)≤dyadicD L^2)
    (cell:Fin M→I→Set Plane) (r:Fin M→I→ℝ) (good:Fin M→I→I→Prop)
    (hCell:∀ m i x,x∈cell m i→(x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*δ^2∧|r m i-x 0|≤dyadicH δ m)
    (hSep:∀ m i j,i≠j→(cell m i).Nonempty→(cell m j).Nonempty→dyadicH δ m≤|r m i-r m j|)
    (hLow:∀ m i j x y,good m i j→x∈cell m i→y∈cell m j→(2 ≤ m.val)→dyadicD m*δ/2≤|x 0-y 0|)
    (hUp:∀ m i j x y,good m i j→x∈cell m i→y∈cell m j→|x 0-y 0|≤4*dyadicD m*δ)
    (z:Plane):
    ((univ.filter fun p:Fin M×(I×I)=>good p.1 p.2.1 p.2.2∧z∈cell p.1 p.2.1+cell p.1 p.2.2).card:ℝ)≤
      (2*(L:ℝ)+1)*(2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2):=by
  let T:=univ.filter fun p:Fin M×(I×I)=>good p.1 p.2.1 p.2.2∧z∈cell p.1 p.2.1+cell p.1 p.2.2
  let V:Fin M→Finset (I×I):=fun m=>univ.filter fun ij=>good m ij.1 ij.2∧z∈cell m ij.1+cell m ij.2
  let U:=univ.filter fun m:Fin M=>(V m).Nonempty
  let B:=2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2
  have HV:∀ m,((V m).card:ℝ)≤B:=fun m=>multiscale_single_count hδ hC m (cell m) (r m) (good m)
    (hCell m) (hSep m) (hLow m) z
  have hU:(U.card:ℝ)≤2*(L:ℝ)+1:=by
    by_cases hEmpty:U.Nonempty
    · obtain ⟨n,hn⟩:=hEmpty
      obtain ⟨ij,hij⟩:=(mem_filter.mp hn).2
      obtain ⟨gn,hz⟩:=(mem_filter.mp hij).2
      obtain ⟨x,hx,y,hy,hxy⟩:=hz
      have HU:∀ m∈U,m.val≤n.val+L∧n.val ≤ m.val+L:=by
        intro m hm
        obtain ⟨kl,hkl⟩:=(mem_filter.mp hm).2
        obtain ⟨gm,hz'⟩:=(mem_filter.mp hkl).2
        obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
        have H:=raw_pair_separation_square hδ.le hC (hCell _ _ _ hx').1 (hCell _ _ _ hy').1 (hCell _ _ _ hx).1 (hCell _ _ _ hy).1
          (hCell _ _ _ hx').2.1 (hCell _ _ _ hy').2.1 (hCell _ _ _ hx).2.1 (hCell _ _ _ hy).2.1 hxy' hxy
        constructor
        · exact dyadic_scale_close hδ hC hL hLC (abs_nonneg _) (abs_nonneg _) H (hUp _ _ _ _ _ gn hx hy) (hLow _ _ _ _ _ gm hx' hy')
        · rw [abs_sub_comm] at H
          exact dyadic_scale_close hδ hC hL hLC (abs_nonneg _) (abs_nonneg _) H (hUp _ _ _ _ _ gm hx' hy') (hLow _ _ _ _ _ gn hx hy)
      have HC:U.card≤(range (2*L+1)).card:=by
        apply card_le_card_of_injOn (fun m:Fin M=>m.val+L-n.val)
        · intro m hm;apply Finset.mem_range.mpr;have H:=HU m hm;omega
        · intro m hm k hk he;apply Fin.ext;have H:=HU m hm;have H':=HU k hk;change m.val+L-n.val=k.val+L-n.val at he;omega
      rw [card_range] at HC
      exact_mod_cast HC
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty,Nat.cast_zero]
      positivity
  have hCard:T.card=∑ m,(V m).card:=by
    simp_rw [Finset.card_eq_sum_ones]
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl;intro m hm;rw [←sum_filter]
  have hCard':∑ m,(V m).card=∑ m∈U,(V m).card:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have H:¬(V m).Nonempty:=by simpa [U] using hm'
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty]
  change (T.card:ℝ)≤_
  rw [hCard,hCard',Nat.cast_sum]
  have H:(∑ m∈U,((V m).card:ℝ))≤(U.card:ℝ)*B:=by
    rw [←nsmul_eq_mul,←sum_const];exact sum_le_sum (fun m _=>HV m)
  exact H.trans (mul_le_mul_of_nonneg_right hU (by unfold B;positivity))

end
end R210.Actual
