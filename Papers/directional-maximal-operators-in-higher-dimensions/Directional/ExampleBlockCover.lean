import Directional.ExampleResidual
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def quotient {n:ℕ} (s:word n) (A B c d:ℝ):ℝ:=(A+B*t s+z s)/(c+d*t s)

lemma firstDiff_group_prefix {n:ℕ} {a u s:word n} (hu:u≠a) (hs:s≠a)
    (h: firstDiff hu=firstDiff hs):
    PrefixEq u s (firstDiff hu+1):=by
  intro j hj
  by_cases hlt:j.val<firstDiff hu
  · have H1:=firstDiff_prefix hu j hlt
    have H2:=firstDiff_prefix hs j (by rw [←h];exact hlt)
    exact H1.symm.trans H2
  · have he:j.val=firstDiff hu:=by omega
    have H1:u j≠a j:=by
      have hj':j=⟨firstDiff hu,firstDiff_lt hu⟩:=Fin.ext he
      rw [hj']
      exact firstDiff_ne hu
    have H2:s j≠a j:=by
      have hj':j=⟨firstDiff hs,firstDiff_lt hs⟩:=Fin.ext (he.trans h)
      rw [hj']
      exact firstDiff_ne hs
    cases hA:a j <;> cases hU:u j <;> cases hS:s j <;> simp_all

/-- All leaves removed along a fixed comparison path at a fixed
ordinary level share a first-order affine receiver. -/
lemma path_group_simple_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (v:Bool) :
    let a:=finalPath n A B c d v
    let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
    ∀ k:ℕ,SimpleCover 3 ((fun s:I=>quotient s.val A B c d) '' {s:I|firstDiff s.property.2=k}):=by
  dsimp
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  intro k
  let U:Set I:={s|firstDiff s.property.2=k}
  let f:=fun s:I=>quotient s.val A B c d
  change SimpleCover 3 (f '' U)
  by_cases h:U.Nonempty
  · obtain ⟨u,hu⟩:=h
    have hk:k<n:=by
      have H:=firstDiff_lt u.property.2
      change firstDiff u.property.2=k at hu
      rw [hu] at H
      exact H
    have hpre:PrefixEq a u.val k:=by
      change firstDiff u.property.2=k at hu
      rw [←hu]
      exact firstDiff_prefix u.property.2
    have hne:u.val ⟨k,hk⟩≠a ⟨k,hk⟩:=by
      have he:(⟨k,hk⟩:Fin n)=⟨firstDiff u.property.2,firstDiff_lt u.property.2⟩:=Fin.ext hu.symm
      rw [he]
      exact firstDiff_ne u.property.2
    have hOrd:¬exception c d (rho k):=by
      have H:=firstDiff_nonexception A B c d v u.val u.property.1 u.property.2
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    have hGood:=path_sibling_good A B c d v hk u.val hpre hne hOrd
    have hSame:∀ s:U,PrefixEq u.val s.val.val (k+1):=by
      intro s
      have he:firstDiff u.property.2=firstDiff s.val.property.2:=hu.trans s.property.symm
      have H:=firstDiff_group_prefix u.property.2 s.val.property.2 he
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    let e:=fun s:U=>z s.val.val-prefixC u.val (k+1)-prefixD u.val (k+1)*t s.val.val
    let T:=fun s:U=>t s.val.val
    have hW:detW u.val (k+1) A B c d≠0:=
      (tail_after_good_bound hn hk (hSame ⟨u,hu⟩) A B c d hcd hGood).1
    have htail:∀ s:U,|e s| *max |c| (|d| *T s) ≤ 
        |c*(B+prefixD u.val (k+1))-d*(A+prefixC u.val (k+1))| *T s/4:=
      fun s=>(tail_after_good_bound hn hk (hSame s) A B c d hcd hGood).2
    have H:=actual_first_order_cover T e (fun s=>t_pos s.val.val)
      (separated_subtype (separated_subtype (t_separated n) _) U)
      (A+prefixC u.val (k+1)) (B+prefixD u.val (k+1)) c d hW htail
    have hEq:(fun s:U=>(A+prefixC u.val (k+1)+(B+prefixD u.val (k+1))*T s+e s)/(c+d*T s))=
        fun s:U=>f s.val:=by
      funext s
      dsimp [f,quotient,T,e]
      congr 1
      ring
    rw [hEq,range_subtype_image] at H
    exact H
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact simpleCover_empty 3

/-- One final comparison path contributes at most 11 second-order
parts from its siblings and one part from its terminal leaf. -/
theorem actual_path_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0) (v:Bool):
    SecondCover 12 3 ((fun s:word n=>quotient s A B c d) '' {s|matchesException s c d v}):=by
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  let T:=fun s:I=>t s.val
  let e:=fun s:I=>z s.val-prefixC a n-prefixD a n*t s.val
  let g:=fun s:I=>firstDiff s.property.2
  let f:=fun s:I=>quotient s.val A B c d
  have he:∀ s:I,delta n (g s)/2 ≤ |e s| ∧ |e s| ≤ 2*delta n (g s):=
    fun s=>first_difference_scale (firstDiff_lt s.property.2) (firstDiff_prefix s.property.2) (firstDiff_ne s.property.2)
  have hGroup:∀ k:ℕ,SimpleCover 3 (f '' {s:I|g s=k}):=
    path_group_simple_cover hn A B c d hcd v
  have hEq:(fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s))=f:=by
    funext s
    dsimp [f,quotient,T,e];congr 1;ring
  have HGroup:∀ j,SimpleCover 3 ((fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s)) '' {s|g s=j}):=by
    rw [hEq];exact hGroup
  have H:=actual_combine_groups T e g (delta n) (fun _=>tau n)
    (A+prefixC a n) (B+prefixD a n) c d hcd 3 (by norm_num)
    (fun s=>t_pos _) (fun s=>t_le_one _) (separated_subtype (t_separated n) _)
    (delta_pos n) (fun _=>⟨tau_pos _,tau_le_one _⟩) (actual_delta_sep n)
    (fun s=>tau_le_t hn s.val) he HGroup
  rw [hEq] at H
  have hA:SecondCover 1 3 ({quotient a A B c d}:Set ℝ):=
    secondCover_one (simplePart_second (by norm_num) (simplePart_subsingleton subsingleton_singleton))
  apply secondCover_mono (secondCover_union H hA)
  rintro x ⟨s,hs,rfl⟩
  by_cases h:s=a
  · subst s;exact Or.inr rfl
  · exact Or.inl ⟨⟨s,hs,h⟩,rfl⟩

/-- Exact uniform order-two within-block estimate: twenty-four parts
of second order, three simple pieces in every dyadic annulus. -/
theorem actual_block_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (range (fun s:word n=>quotient s A B c d)):=by
  apply secondCover_mono (secondCover_union (actual_path_cover hn A B c d hcd false)
    (actual_path_cover hn A B c d hcd true))
  rintro x ⟨s,rfl⟩
  obtain ⟨b,hb⟩:=every_word_matches s c d
  cases b
  · exact Or.inl ⟨s,hb,rfl⟩
  · exact Or.inr ⟨s,hb,rfl⟩

end Example
end
end Directional
