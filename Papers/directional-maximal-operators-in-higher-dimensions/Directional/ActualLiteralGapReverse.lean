import Directional.ActualLiteralGaps
namespace Directional
open Set Finset Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

lemma lacunary_radius_iter {lam:ℝ}(h0:0 ≤ lam)(a:ℝ)(v:ℕ→ℝ)
    (hdec:∀n,|v (n+1)-a|≤lam*|v n-a|)(i k:ℕ):
    |v (i+k)-a|≤lam^k*|v i-a|:=by
  induction k with
  |zero=>simp
  |succ k ih=>
    calc
      _ ≤ lam*|v (i+k)-a|:=hdec _
      _ ≤ lam*(lam^k*|v i-a|):=mul_le_mul_of_nonneg_left ih h0
      _=lam^(k+1)*|v i-a|:=by rw [pow_succ];ring

/-- Each closed one-sided annular strip meets a uniformly bounded
number of the *actual* division points, with arbitrary sign choices. -/
theorem literal_division_strip_cover {lam:ℝ}(h0:0 ≤ lam)(h1:lam ≤ 1)
    (N:ℕ)(hN:lam^N < 1/2)(a:ℝ)(v:ℕ→ℝ)
    (hdec:∀n,|v (n+1)-a|≤lam*|v n-a|)
    (l r R:ℝ)(hR:0 < R)(hstrip:∀ x∈Icc l r,R≤|x-a|∧|x-a|≤2*R):
    ∃ F:Finset ℝ,F.card ≤ N ∧ divisionSet a v ∩ Icc l r⊆(↑F:Set ℝ):=by
  classical
  by_cases hex:∃n:ℕ,v n∈Icc l r
  · let i:=Nat.find hex
    have hi:v i∈Icc l r:=Nat.find_spec hex
    let F:Finset ℝ:=(Finset.range N).image (fun k=>v (i+k))
    refine ⟨F,(Finset.card_image_le).trans_eq (Finset.card_range N),?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx.1 with he|he
    · subst x
      have H:=(hstrip a hx.2).1
      rw [sub_self,abs_zero] at H
      linarith
    · obtain ⟨j,rfl⟩:=he
      have hij:i ≤ j:=Nat.find_min' hex hx.2
      have hji:j < i+N:=by
        by_contra! H
        let k:=j-i
        have he:i+k=j:=by dsimp [k];omega
        have hk:N ≤ k:=by dsimp [k];omega
        have H0:=lacunary_radius_iter h0 a v hdec i k
        rw [he] at H0
        have H1:|v j-a|≤lam^N*(2*R):=
          H0.trans (mul_le_mul (pow_le_pow_of_le_one h0 h1 hk) (hstrip _ hi).2 (abs_nonneg _) (by positivity))
        have H2:lam^N*(2*R) < R:=by nlinarith [mul_lt_mul_of_pos_right hN (by positivity:0 < 2*R)]
        exact (not_lt_of_ge (hstrip _ hx.2).1) (H1.trans_lt H2)
      have hk:j-i < N:=by omega
      exact Finset.mem_image.mpr ⟨j-i,Finset.mem_range.mpr hk,by congr 1;omega⟩
  · refine ⟨∅,by simp,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx.1 with he|he
    · subst x;have H:=(hstrip a hx.2).1; rw [sub_self,abs_zero] at H;linarith
    · obtain ⟨j,rfl⟩:=he
      exact False.elim (hex ⟨j,hx.2⟩)

def divisionRank (F:Finset ℝ)(x:ℝ):ℕ:=(F.filter (fun z=>z < x)).card
lemma divisionRank_le (F:Finset ℝ)(x:ℝ):divisionRank F x ≤ F.card:=Finset.card_filter_le _ _
lemma divisionRank_gap {D:Set ℝ}{F:Finset ℝ}{l r x y:ℝ}
    (hFD:D∩Icc l r⊆(↑F:Set ℝ))(hx:x∈Icc l r)(hy:y∈Icc l r)
    (hxD:x∉D)(hyD:y∉D)(hxy:divisionRank F x=divisionRank F y):
    y∈gapComponent D x:=by
  change Disjoint (Icc (min x y) (max x y)) D
  apply Set.disjoint_left.mpr
  intro z hz hDz
  have hZ:z∈Icc l r:=⟨(le_min hx.1 hy.1).trans hz.1,hz.2.trans (max_le hx.2 hy.2)⟩
  have hzF:z∈F:=hFD ⟨hDz,hZ⟩
  rcases le_total x y with H|H
  · have hs:F.filter (fun z=>z < x)⊆F.filter (fun z=>z < y):=fun u hu=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,((Finset.mem_filter.mp hu).2.trans_le H)⟩
    have he:F.filter (fun z=>z < x)=F.filter (fun z=>z < y):=
      Finset.eq_of_subset_of_card_le hs (by simpa only [divisionRank] using hxy.ge)
    rw [min_eq_left H,max_eq_right H] at hz
    have hzy:z < y:=lt_of_le_of_ne hz.2 (fun hh=>hyD (hh ▸ hDz))
    have hzX:z∈F.filter (fun z=>z < x):=he.symm ▸ Finset.mem_filter.mpr ⟨hzF,hzy⟩
    exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hzX).2
  · have hs:F.filter (fun z=>z < y)⊆F.filter (fun z=>z < x):=fun u hu=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,((Finset.mem_filter.mp hu).2.trans_le H)⟩
    have he:F.filter (fun z=>z < y)=F.filter (fun z=>z < x):=
      Finset.eq_of_subset_of_card_le hs (by simpa only [divisionRank] using hxy.le)
    rw [min_eq_right H,max_eq_left H] at hz
    have hzx:z < x:=lt_of_le_of_ne hz.2 (fun hh=>hxD (hh ▸ hDz))
    have hzY:z∈F.filter (fun z=>z < y):=he.symm ▸ Finset.mem_filter.mpr ⟨hzF,hzx⟩
    exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hzY).2

lemma annOrder_of_card (q:ℕ){K:ℕ}(hK:1 ≤ K){S:Set ℝ}(hS:S.encard ≤ (K:ℕ∞)):AnnOrder q K S:=by
  induction q with
  |zero=>exact hS
  |succ q ih=>exact annOrder_promote q hK ih

/-- A strip with N division points is a disjoint union of at most N+1
cells of the actual full complementary-interval partition, and its
retained division points. -/
theorem annOrder_division_strip (q K N:ℕ)(S D:Set ℝ)(l r:ℝ)
    (F:Finset ℝ)(hF:F.card ≤ N)(hFD:D∩Icc l r⊆(↑F:Set ℝ))
    (hGap:∀x∈S,x∉D→AnnOrder q K (S∩gapComponent D x)):
    AnnOrder q ((N+1)*K+(N+1)) (S∩Icc l r):=by
  classical
  let Q:Fin (N+1)→Set ℝ:=fun i=>{x|x∈S∩Icc l r ∧ x∉D ∧ divisionRank F x=i.val}
  let Z:=S∩Icc l r∩D
  have hQ:∀ i,AnnOrder q K (Q i):=by
    intro i
    by_cases he:(Q i).Nonempty
    · obtain ⟨x,hx⟩:=he
      refine annOrder_monoSet (hGap x hx.1.1 hx.2.1) ?_
      intro y hy
      exact ⟨hy.1.1,divisionRank_gap hFD hx.1.2 hy.1.2 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp he]
      exact annOrder_empty q K
  have hZ:AnnOrder q (N+1) Z:=by
    apply annOrder_of_card q (by omega)
    have hSub:Z⊆(↑F:Set ℝ):=fun x hx=>hFD ⟨hx.2,hx.1.2⟩
    refine (encard_le_encard hSub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show F.card ≤ N+1 by omega)
  have hSub:S∩Icc l r⊆(⋃ i,Q i)∪Z:=by
    intro x hx
    by_cases hd:x∈D
    · exact Or.inr ⟨hx,hd⟩
    · have hr:divisionRank F x ≤ N:=(divisionRank_le F x).trans hF
      exact Or.inl (mem_iUnion.mpr ⟨⟨divisionRank F x,by omega⟩,hx,hd,rfl⟩)
  exact annOrder_monoSet (annOrder_union q (annOrder_finiteUnion q K (N+1) Q hQ) hZ) hSub

/-- General complete-gap classes, including retained division points and
arbitrary geometric decay λ, really imply uniform annular order. -/
theorem literalGap_annOrder {lam:ℝ}(h0:0 < lam)(h1:lam < 1):
    ∀ q:ℕ,∃ K:ℕ,1 ≤ K∧∀ S:Set ℝ,LiteralGapClass lam q S→AnnOrder q K S:=by
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one (by norm_num:0 < (1/2:ℝ)) h1
  intro q
  induction q with
  |zero=>exact ⟨1,le_rfl,fun S hs=>annOrder_subsingleton 0 le_rfl hs⟩
  |succ q ih=>
    obtain ⟨K,hK,ih⟩:=ih
    let M:=2*((N+1)*K+(N+1))
    have hM:1 ≤ M:=by dsimp [M];omega
    refine ⟨M,hM,?_⟩
    intro S hs
    obtain ⟨a,v,l,r,hv,hdec,hl,hr,hB,hS,hG⟩:=hs
    let D:=divisionSet a v
    refine ⟨fun _=>S,fun _=>a,fun x hx=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hx⟩,?_⟩
    intro i j
    let R:ℝ:=(2:ℝ)^j
    have hR:0 < R:=by positivity
    have hstrip0:∀ x∈Icc (a+R) (a+2*R),R≤|x-a|∧|x-a|≤2*R:=by
      intro x hx;rw [abs_of_nonneg (by linarith [hx.1])];exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hstrip1:∀ x∈Icc (a-2*R) (a-R),R≤|x-a|∧|x-a|≤2*R:=by
      intro x hx;rw [abs_of_nonpos (by linarith [hx.2])];exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    obtain ⟨F0,hF0,hFD0⟩:=literal_division_strip_cover h0.le h1.le N hN a v hdec _ _ R hR hstrip0
    obtain ⟨F1,hF1,hFD1⟩:=literal_division_strip_cover h0.le h1.le N hN a v hdec _ _ R hR hstrip1
    have hA:=annOrder_division_strip q K N S D (a+R) (a+2*R) F0 hF0 hFD0 (fun x hx hn=>ih _ (hG x hx hn))
    have hB:=annOrder_division_strip q K N S D (a-2*R) (a-R) F1 hF1 hFD1 (fun x hx hn=>ih _ (hG x hx hn))
    have hSub:S∩annulus a j⊆(S∩Icc (a+R) (a+2*R))∪(S∩Icc (a-2*R) (a-R)):=by
      intro x hx
      have H0:R≤|x-a|:=hx.2.1
      have H1:|x-a|≤2*R:=(annulus_upper hx.2).le
      rcases le_total a x with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at H0 H1
        exact Or.inl ⟨hx.1,by constructor <;> linarith⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at H0 H1
        exact Or.inr ⟨hx.1,by constructor <;> linarith⟩
    have H:=annOrder_union q hA hB
    exact annOrder_monoSet (by simpa [M,two_mul] using H) hSub

theorem literalGapCover_annOrder {lam:ℝ}(h0:0 < lam)(h1:lam < 1)(q K:ℕ):
    ∃ M:ℕ,∀ S:Set ℝ,LiteralGapCover lam q K S→AnnOrder q M S:=by
  obtain ⟨L,hL,h⟩:=literalGap_annOrder h0 h1 q
  exact ⟨K*L,fun S hs=>by obtain ⟨P,hP,hS⟩:=hs;exact annOrder_monoSet (annOrder_finiteUnion q L K P (fun i=>h _ (hP i))) hS⟩
end
end Directional

