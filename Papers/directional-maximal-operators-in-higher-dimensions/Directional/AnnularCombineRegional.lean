import Directional.AnnularCombineCore
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma range_subtype_image {I:Type*} (f:I→ℝ) (U:Set I):
    range (fun i:U=>f i.val)=f '' U:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

lemma restrict_group_cover {I:Type*} (f:I→ℝ) (g:I→ℕ) {K:ℕ}
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j})) (U:Set I) (j:ℕ):
    SimpleCover K ((fun i:U=>f i.val) '' {i:U|g i.val=j}):=by
  apply simpleCover_mono (hGroup j)
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i.val,hi,rfl⟩

lemma secondCover_empty (K L:ℕ):SecondCover K L (∅:Set ℝ):=
  ⟨fun _=>∅,fun _=>⟨0,fun _=>simpleCover_mono (simpleCover_empty L) inter_subset_left⟩,empty_subset _⟩

theorem combine_regional_I {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hc:c≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (hreg:∀ i,2*|d| *T i ≤ |c|)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover (1+1+K) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  let W:=c*B-d*A
  let B0:=|W| /|c|
  let hi:Set I:={i|8*Δ (g i)<B0*T i}
  let lo:Set I:={i|B0*T i<Δ (g i)/8}
  let mid:Set I:=(hi∪lo)ᶜ
  have hc':0 < |c|:=abs_pos.mpr hc
  have hb0:0 ≤ B0:=div_nonneg (abs_nonneg _) hc'.le
  have hHigh:SimplePart (f '' hi):=by
    by_cases h:hi.Nonempty
    · obtain ⟨i,hi'⟩:=h
      have hW:W≠0:=by
        intro hh
        have H:8*Δ (g i)<B0*T i:=hi'
        simp [B0,hh] at H
        exact (not_lt_of_ge (hΔ _).le) (by linarith)
      have hL:0 < |W| /|c|^2:=div_pos (abs_pos.mpr hW) (pow_pos hc' _)
      have htail:∀ j:hi,|e j.val| *max |c| (|d| *T j.val) ≤ |W| *T j.val/4:=by
        intro j
        have hj:8*Δ (g j.val)<B0*T j.val:=j.property
        have hmax:max |c| (|d| *T j.val)=|c|:=max_eq_left (by linarith [hreg j.val,mul_nonneg (abs_nonneg d) (ht j.val).le])
        rw [hmax]
        have H:=mul_lt_mul_of_pos_right hj hc'
        have hB:B0*T j.val*|c|=|W| *T j.val:=by dsimp [B0];field_simp [hc'.ne']
        rw [hB] at H
        have Hb:=mul_le_mul_of_nonneg_right (he j.val).2 hc'.le
        linarith
      have H:=simple_from_distances (fun i:hi=>T i.val) (fun i:hi=>f i.val) (A/c)
        (|W| /|c|^2) hL (fun i=>ht i.val) (separated_subtype hs hi)
        (fun i=>first_order_region_I (ht i.val) hc (hreg i.val) (htail i))
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simplePart_subsingleton subsingleton_empty
  have hLow:SecondPart K (f '' lo):=by
    have hDist:∀ i:lo,(1/4)*(1/|c|)*Δ (g i.val) ≤ |f i.val-A/c| ∧
      |f i.val-A/c| ≤ (17/4)*(1/|c|)*(Δ (g i.val)/θ (g i.val)):=by
      intro i
      have hdt:|d*T i.val| ≤ |c| /2:=by rw [abs_mul,abs_of_pos (ht _)];linarith [hreg i.val]
      have hd:=abs_add_bounds hc' rfl hdt
      have hn:0 < |c+d*T i.val|:=(half_pos hc').trans_le hd.1
      have hne:c+d*T i.val≠0:=abs_pos.mp hn
      have hmain:|W*T i.val/c|=B0*T i.val:=by dsimp [B0];rw [abs_div,abs_mul,abs_of_pos (ht _)];ring
      have hi':B0*T i.val<Δ (g i.val)/8:=i.property
      have hf:f i.val-A/c=(W*T i.val/c+e i.val)/(c+d*T i.val):=by
        dsimp [f,W];field_simp [hc,hne];ring
      rw [hf]
      have H:=low_ratio_bounds hc' (hΔ _) (by rw [hmain];exact hi'.le) (he _).1 (he _).2 hd.1 hd.2
      refine ⟨H.1,H.2.trans ?_⟩
      have H':Δ (g i.val) ≤ Δ (g i.val)/θ (g i.val):=(le_div_iff₀ (hθ _).1).mpr
        (by simpa using mul_le_mul_of_nonneg_left (hθ _).2 (hΔ _).le)
      exact mul_le_mul_of_nonneg_left H' (by positivity)
    have H:=secondPart_from_group_distance (fun i:lo=>f i.val) (fun i:lo=>g i.val)
      Δ θ (A/c) (1/|c|) (by positivity) hΔ hθ hsep K (restrict_group_cover f g hGroup lo) hDist
    rwa [range_subtype_image] at H
  have hMid:SimpleCover K (f '' mid):=by
    have hwin:∀ i:mid,Δ (g i.val)/8 ≤ B0 ∧ B0 ≤ 8*Δ (g i.val)/θ (g i.val):=by
      intro i
      have h1: B0*T i.val ≤ 8*Δ (g i.val):=le_of_not_gt (fun h=>i.property (Or.inl h))
      have h2: Δ (g i.val)/8 ≤ B0*T i.val:=le_of_not_gt (fun h=>i.property (Or.inr h))
      refine ⟨h2.trans (by simpa using mul_le_mul_of_nonneg_left (ht1 _) hb0),?_⟩
      exact (le_div_iff₀ (hθ _).1).mpr ((mul_le_mul_of_nonneg_left (hθt _) hb0).trans h1)
    have H:=simpleCover_intermediate (fun i:mid=>f i.val) (fun i:mid=>g i.val)
      Δ θ B0 hΔ hsep K (restrict_group_cover f g hGroup mid) hwin
    rwa [range_subtype_image] at H
  apply secondCover_mono (secondCover_union (secondCover_union
    (secondCover_one (simplePart_second hK hHigh)) (secondCover_one hLow)) (secondCover_of_simple hK hMid))
  rintro x ⟨i,rfl⟩
  by_cases h:i∈hi
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈lo
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩

end
end Directional
