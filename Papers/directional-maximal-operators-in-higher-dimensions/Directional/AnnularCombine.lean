import Directional.AnnularCombineRegional
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem combine_regional_II {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hd:d≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (hreg:∀ i,2*|c| ≤ |d| * T i)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover (1+1+K) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  let W:=c*B-d*A
  let B0:=|W| /|d|
  let hi:Set I:={i|8*Δ (g i)<B0}
  let lo:Set I:={i|B0<Δ (g i)/8}
  let mid:Set I:=(hi∪lo)ᶜ
  have hd':0 < |d|:=abs_pos.mpr hd
  have hb0:0 ≤ B0:=div_nonneg (abs_nonneg _) hd'.le
  have hHigh:SimplePart (f '' hi):=by
    by_cases h:hi.Nonempty
    · obtain ⟨i,hi'⟩:=h
      have hW:W≠0:=by
        intro hh
        have H:8*Δ (g i)<B0:=hi'
        simp [B0,hh] at H
        exact (not_lt_of_ge (hΔ _).le) (by linarith)
      have hL:0 < |W| /|d|^2:=div_pos (abs_pos.mpr hW) (pow_pos hd' _)
      have htail:∀ j:hi,|e j.val| *max |c| (|d| *T j.val) ≤ |W| *T j.val/4:=by
        intro j
        have hj:8*Δ (g j.val)<B0:=j.property
        have hmax:max |c| (|d| *T j.val)=|d| *T j.val:=max_eq_right (by linarith [hreg j.val,abs_nonneg c])
        rw [hmax]
        have H:=mul_lt_mul_of_pos_right hj hd'
        have hB:B0*|d|=|W|:=by dsimp [B0];field_simp [hd'.ne']
        rw [hB] at H
        have Hb:=mul_le_mul_of_nonneg_right (he j.val).2 hd'.le
        have H':|e j.val| *|d| ≤ |W| /4:=by linarith
        have HH:=mul_le_mul_of_nonneg_right H' (ht j.val).le
        linarith
      have H:=simple_from_distances (fun i:hi=>(T i.val)⁻¹) (fun i:hi=>f i.val) (B/d)
        (|W| /|d|^2) hL (fun i=>inv_pos.mpr (ht i.val))
        (separated_inv (fun i=>ht i.val) (separated_subtype hs hi))
        (fun i=>first_order_region_II (ht i.val) hd (hreg i.val) (htail i))
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simplePart_subsingleton subsingleton_empty
  have hLow:SecondPart K (f '' lo):=by
    have hDist:∀ i:lo,(1/4)*(1/|d|)*Δ (g i.val) ≤ |f i.val-B/d| ∧
      |f i.val-B/d| ≤ (17/4)*(1/|d|)*(Δ (g i.val)/θ (g i.val)):=by
      intro i
      have hdt:|c| ≤ |d*T i.val| /2:=by rw [abs_mul,abs_of_pos (ht _)];linarith [hreg i.val]
      have hL:0 < |d| *T i.val:=mul_pos hd' (ht _)
      have hdp:0 < |d*T i.val|:=by rw [abs_mul,abs_of_pos (ht _)];exact hL
      have hden:=abs_add_bounds hdp rfl hdt
      rw [add_comm,abs_mul,abs_of_pos (ht _)] at hden
      have hn:0 < |c+d*T i.val|:=(half_pos hL).trans_le hden.1
      have hne:c+d*T i.val≠0:=abs_pos.mp hn
      have hmain:|-W/d|=B0:=by dsimp [B0];rw [abs_div,abs_neg]
      have hi':B0<Δ (g i.val)/8:=i.property
      have hf:f i.val-B/d=(-W/d+e i.val)/(c+d*T i.val):=by
        dsimp [f,W];field_simp [hd,hne];ring
      rw [hf]
      have H:=low_ratio_bounds hL (hΔ _) (by rw [hmain];exact hi'.le) (he _).1 (he _).2 hden.1 hden.2
      constructor
      · refine le_trans ?_ H.1
        have hh:1/|d| ≤ 1/(|d| *T i.val):=
          one_div_le_one_div_of_le hL (by simpa using mul_le_mul_of_nonneg_left (ht1 _) hd'.le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (hΔ _).le
      · refine H.2.trans ?_
        have hh:Δ (g i.val)/T i.val ≤ Δ (g i.val)/θ (g i.val):=
          div_le_div_of_nonneg_left (hΔ _).le (hθ _).1 (hθt _)
        have heq:(17/4)*(1/(|d| *T i.val))*Δ (g i.val)=
          (17/4)*(1/|d|)*(Δ (g i.val)/T i.val):=by field_simp [hd'.ne',(ht i.val).ne'];ring <;> simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
    have H:=secondPart_from_group_distance (fun i:lo=>f i.val) (fun i:lo=>g i.val)
      Δ θ (B/d) (1/|d|) (by positivity) hΔ hθ hsep K (restrict_group_cover f g hGroup lo) hDist
    rwa [range_subtype_image] at H
  have hMid:SimpleCover K (f '' mid):=by
    have hwin:∀ i:mid,Δ (g i.val)/8 ≤ B0 ∧ B0 ≤ 8*Δ (g i.val)/θ (g i.val):=by
      intro i
      have h1:B0 ≤ 8*Δ (g i.val):=le_of_not_gt (fun h=>i.property (Or.inl h))
      have h2:Δ (g i.val)/8 ≤ B0:=le_of_not_gt (fun h=>i.property (Or.inr h))
      refine ⟨h2,h1.trans ?_⟩
      exact (le_div_iff₀ (hθ _).1).mpr (by simpa using mul_le_mul_of_nonneg_left (hθ _).2 (show 0 ≤ 8*Δ (g i.val) by exact mul_nonneg (by norm_num) (hΔ _).le))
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

/-- Exact source Lemma combining groups. For ordinary first-order
groups K=3, the resulting number of second-order pieces is 11. -/
theorem actual_combine_groups {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hcd:c≠0∨d≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover ((1+1+K)+(1+1+K)+1) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  have hI:SecondCover (1+1+K) K (f '' regionI T c d):=by
    by_cases h:(regionI T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hc:=regionI_c_ne ht hcd hi
      let U:=regionI T c d
      have H:=combine_regional_I (fun i:U=>T i.val) (fun i:U=>e i.val) (fun i:U=>g i.val)
        Δ θ A B c d hc K hK (fun i=>ht i.val) (fun i=>ht1 i.val) (separated_subtype hs U)
        hΔ hθ hsep (fun i=>hθt i.val) (fun i=>i.property) (fun i=>he i.val)
        (restrict_group_cover f g hGroup U)
      change SecondCover (1+1+K) K (range (fun i:U=>f i.val)) at H
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact secondCover_empty _ _
  have hII:SecondCover (1+1+K) K (f '' regionII T c d):=by
    by_cases h:(regionII T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hd:=regionII_d_ne ht hcd hi
      let U:=regionII T c d
      have H:=combine_regional_II (fun i:U=>T i.val) (fun i:U=>e i.val) (fun i:U=>g i.val)
        Δ θ A B c d hd K hK (fun i=>ht i.val) (fun i=>ht1 i.val) (separated_subtype hs U)
        hΔ hθ hsep (fun i=>hθt i.val) (fun i=>i.property) (fun i=>he i.val)
        (restrict_group_cover f g hGroup U)
      change SecondCover (1+1+K) K (range (fun i:U=>f i.val)) at H
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact secondCover_empty _ _
  have hIII:SecondCover 1 K (f '' regionIII T c d):=
    secondCover_one (simplePart_second hK (simplePart_subsingleton ((regionIII_subsingleton ht hs c d).image f)))
  apply secondCover_mono (secondCover_union (secondCover_union hI hII) hIII)
  rintro x ⟨i,rfl⟩
  by_cases h:i∈regionI T c d
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈regionII T c d
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩
end
end Directional
