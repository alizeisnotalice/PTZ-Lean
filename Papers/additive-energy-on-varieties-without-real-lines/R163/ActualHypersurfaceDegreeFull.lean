import R163.ActualAffineBezoutFull
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Exact degree upper bound of a genuine prime affine hypersurface,
using rank-one finite affine fibers and the actual projective gate. -/
namespace R163.Actual
open Set Ideal MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_finite_hypersurface_line_bound {n:ℕ} (p:CoordRing (n+1))
    (π:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords n) (hπ:Function.Surjective π)
    (y:ComplexCoords n)
    (hT:({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).Finite)
    (hne:({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).Nonempty):
    ({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).ncard≤p.totalDegree := by
  let K:=LinearMap.ker π
  have hdim:Module.finrank ℂ K=1:=by
    have H:=LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ,finrank_top] at H
    simp only [ComplexCoords,Module.finrank_pi,Fintype.card_fin] at H
    change n+Module.finrank ℂ K=n+1 at H
    omega
  letI:Nontrivial K:=Module.nontrivial_of_finrank_pos (by rw [hdim];decide)
  obtain ⟨v,hv⟩:=exists_ne (0:K)
  have hv0:(v:ComplexCoords (n+1))≠0:=fun h=>hv (Subtype.ext h)
  obtain ⟨x0,hx0⟩:=hne
  let f (t:ℂ):ComplexCoords (n+1):=x0+t • (v:ComplexCoords (n+1))
  let Q:=linePoly x0 (v:ComplexCoords (n+1)) p
  let S: Set ℂ:={t|Q.IsRoot t}
  have hfi:Function.Injective f:=by
    intro a b h
    have hn:∃ i:Fin (n+1),v.1 i≠0:=by
      by_cases H:∃ i:Fin (n+1),v.1 i≠0
      · exact H
      · push_neg at H; exact (hv0 (funext H)).elim
    obtain ⟨i,hi⟩:=hn
    have he:=congrFun h i
    change x0 i+a*v.1 i=x0 i+b*v.1 i at he
    exact mul_right_cancel₀ hi (add_left_cancel he)
  have he:f '' S={x|MvPolynomial.eval x p=0}∩π⁻¹'{y}:=by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,?_⟩
      · change MvPolynomial.eval (x0+t • (v:ComplexCoords (n+1))) p=0
        rw [←linePoly_eval]
        exact ht
      · change π (x0+t • (v:ComplexCoords (n+1)))=y
        rw [map_add,map_smul,show π v=0 from v.2,smul_zero,add_zero]
        exact hx0.2
    · rintro ⟨hz,hzY⟩
      have hkv:z-x0∈K:=by
        change π (z-x0)=0
        rw [map_sub,show π z=y from hzY,show π x0=y from hx0.2,sub_self]
      obtain ⟨t,ht⟩:=(finrank_eq_one_iff_of_nonzero' v hv).mp hdim ⟨z-x0,hkv⟩
      have ht':t • (v:ComplexCoords (n+1))=z-x0:=congrArg Subtype.val ht
      have hEq:f t=z:=by dsimp [f];rw [ht'];abel
      refine ⟨t,?_ ,hEq⟩
      change Q.eval t=0
      rw [show Q=linePoly x0 (v:ComplexCoords (n+1)) p from rfl,linePoly_eval,←show f t=x0+t • (v:ComplexCoords (n+1)) from rfl,hEq]
      exact hz
  have hQ:Q≠0:=by
    intro hz
    have hS:S=univ:=by ext t;simp [S,hz,Polynomial.IsRoot]
    have hf:(Set.range f).Finite:=by
      rw [←Set.image_univ,hS.symm,he]
      exact hT
    exact (Set.infinite_range_of_injective hfi) hf
  rw [←he,Set.ncard_image_of_injective _ hfi]
  exact (polynomial_root_ncard_le hQ).trans (linePoly_degree_le _ _ _)

theorem actual_prime_hypersurface_projective_budget {n:ℕ} {p:CoordRing (n+1)} (hp:Prime p):
    ProjectiveIrredBudget n p.totalDegree {x|MvPolynomial.eval x p=0} := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  let V:=zeroLocus I
  haveI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hV:IsIrreducibleAlgebraic V:=⟨actual_zeroLocus_algebraic _,(MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I).symm ▸ inferInstance⟩
  have hd:complexDimension V=(n:WithBot ℕ∞):=by
    unfold complexDimension V
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact prime_hypersurface_dim hp
  have he:V={x|MvPolynomial.eval x p=0}:=by
    ext x
    constructor
    · intro hx
      exact hx p (Ideal.subset_span (mem_singleton p))
    · intro hx
      have H:I≤vanishingIdeal ({x}:Set (ComplexCoords (n+1))):=Ideal.span_le.mpr (by
        intro q hq
        rw [mem_singleton_iff.mp hq]
        change p∈vanishingIdeal ({x}:Set (ComplexCoords (n+1)))
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact hx)
      exact zeroLocus_anti_mono H (zeroLocus_vanishingIdeal_le {x} (mem_singleton x))
  rw [←he]
  have hpdeg:1≤p.totalDegree:=by
    by_cases h:p.totalDegree=0
    · have eq:=totalDegree_eq_zero_iff_eq_C.mp h
      have hne:MvPolynomial.coeff 0 p≠0:=fun hz=>hp.ne_zero (by rw [eq,hz,map_zero])
      exact (hp.not_unit (eq ▸ hne.isUnit.map MvPolynomial.C)).elim
    · omega
  refine ⟨hV,hd,hpdeg,?_⟩
  obtain ⟨H,hH,h⟩:=actual_generic_projective_threshold (d:=n) V (p.totalDegree+1)
  refine ⟨H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hy,hcenter,hf⟩:=actual_good_center_normalization_with_gate hV hd hH
    have hsurj:Function.Surjective (complexMatrixProjection M):=fun t=>by
      obtain ⟨x,hx⟩:=(hf t).2
      exact ⟨x,hx.2⟩
    have hbound:=actual_finite_hypersurface_line_bound p (complexMatrixProjection M) hsurj (realEmbed y)
      (he ▸ (hf _).1) (he ▸ (hf _).2)
    have hT:(V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).ncard≤p.totalDegree:=by rwa [he]
    have H0:=h (sectionParameters (affineSectionParameters M (realEmbed y))) hy
    rw [sectionMatrix_parameters] at H0
    have hEq:=actual_projective_section_affine_eq hV.1 M hcenter (realEmbed y)
    have hf':(projectiveSection V (affineSectionParameters M (realEmbed y))).Finite:=by rw [hEq];exact (hf _).1.image _
    have hb':(projectiveSection V (affineSectionParameters M (realEmbed y))).ncard≤p.totalDegree:=by
      rw [hEq,Set.ncard_image_of_injective _ (affine_projective_embedding_inj _)];exact hT
    exact (((finite_ncard_le_iff_no_many _ _).mp ⟨hf',hb'⟩) H0).elim
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many _ _).mpr hnone

theorem actual_projective_budget_union {n d B1 B2:ℕ} {V W:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget d B1 V) (hW:ProjectiveVarietyBudget d B2 W):
    ProjectiveVarietyBudget d (B1+B2) (V∪W) := by
  obtain ⟨m,P,a,b,hP,hPi,hb⟩:=hV
  obtain ⟨r,Q,c,e,hQ,hQi,he⟩:=hW
  let S:Fin (m+r) → Set (ComplexCoords n):=Fin.addCases P Q
  refine ⟨m+r,S,Fin.addCases a c,Fin.addCases b e,?_,?_,?_⟩
  · ext x
    constructor
    · rintro (hx|hx)
      · rw [hP] at hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.castAdd r i,by simpa [S] using hi⟩
      · rw [hQ] at hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd m i,by
          change x∈S (Fin.natAdd m i)
          rw [show S (Fin.natAdd m i)=Q i from Fin.addCases_right i]
          exact hi⟩
    · rintro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      cases i using Fin.addCases with
      | left j=>exact Or.inl (hP.symm ▸ mem_iUnion.mpr ⟨j,by simpa [S] using hi⟩)
      | right j=>exact Or.inr (hQ.symm ▸ mem_iUnion.mpr ⟨j,by rw [show S (Fin.natAdd m j)=Q j from Fin.addCases_right j] at hi;exact hi⟩)
  · intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.addCases_left,S] using hPi j
    · simpa only [Fin.addCases_right,S] using hQi j
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]
    exact add_le_add hb he

theorem actual_irred_product_cut_budget {n d B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget d B V) (L:List (CoordRing (n+1))) (hL:∀ p∈L,Prime p):
    ProjectiveVarietyBudget (d+n) (B*(L.map MvPolynomial.totalDegree).sum)
      (V∩{x|MvPolynomial.eval x L.prod=0}) := by
  induction L with
  | nil =>
    have he:V∩{x|MvPolynomial.eval x ([]:List (CoordRing (n+1))).prod=0}=∅:=by ext x;simp
    rw [he]
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,fun i=>Fin.elim0 i,by simp⟩
  | cons p L ih =>
    have hp:Prime p:=hL _ List.mem_cons_self
    have hQ:=actual_affine_Bezout_full hV (actual_prime_hypersurface_projective_budget hp)
    have hR:=ih (fun q hq=>hL _ (List.mem_cons_of_mem _ hq))
    have hUnion:=actual_projective_budget_union hQ hR
    have he:V∩{x|MvPolynomial.eval x (p::L).prod=0}=
        (V∩{x|MvPolynomial.eval x p=0})∪(V∩{x|MvPolynomial.eval x L.prod=0}):=by
      ext x
      simp [List.prod_cons,map_mul,mul_eq_zero,and_or_left]
    rw [he,List.map_cons,List.sum_cons,mul_add]
    exact hUnion

theorem actual_totalDegree_list_prod {n:ℕ} (L:List (CoordRing n)) (hL:∀ p∈L,p≠0):
    L.prod.totalDegree=(L.map MvPolynomial.totalDegree).sum := by
  induction L with
  | nil=>simp
  | cons p L ih=>
    have hL':∀ q∈L,q≠0:=fun q hq=>hL _ (List.mem_cons_of_mem _ hq)
    have hp:=hL p List.mem_cons_self
    have hprod:L.prod≠0:=List.prod_ne_zero (fun h=>hL' 0 h rfl)
    rw [List.prod_cons,MvPolynomial.totalDegree_mul_of_isDomain hp hprod,ih hL',List.map_cons,List.sum_cons]

theorem actual_polynomial_cut_degree_full {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget (k+1) B V) (F:CoordRing (n+1)) (hF:F∉vanishingIdeal V):
    ProjectiveVarietyBudget k (B*F.totalDegree) (V∩{x|MvPolynomial.eval x F=0}) := by
  have hFn:F≠0:=fun he=>hF (he ▸ Ideal.zero_mem _)
  letI:NormalizationMonoid (CoordRing (n+1)):=UniqueFactorizationMonoid.normalizationMonoid
  let L:List (CoordRing (n+1)):=(UniqueFactorizationMonoid.normalizedFactors F).toList
  have hL:∀ p∈L,Prime p:=fun p hp=>UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toList.mp hp)
  have hAssoc:Associated L.prod F:=by
    dsimp [L]
    rw [Multiset.prod_toList]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hFn
  have hFset:{x:ComplexCoords (n+1)|MvPolynomial.eval x F=0}={x|MvPolynomial.eval x L.prod=0}:=by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩:=hAssoc.symm.dvd
      change MvPolynomial.eval x L.prod=0
      rw [ha,map_mul]
      exact mul_eq_zero.mpr (Or.inl hx)
    · intro hx
      obtain ⟨a,ha⟩:=hAssoc.dvd
      change MvPolynomial.eval x F=0
      rw [ha,map_mul]
      exact mul_eq_zero.mpr (Or.inl hx)
  have hDegree:(L.map MvPolynomial.totalDegree).sum≤F.totalDegree:=by
    rw [←actual_totalDegree_list_prod L (fun p hp=>(hL p hp).ne_zero)]
    obtain ⟨q,hq⟩:=hAssoc.dvd
    have hLn:L.prod≠0:=List.prod_ne_zero (fun h=>(hL 0 h).ne_zero rfl)
    have hqn:q≠0:=fun hz=>hFn (by rw [hq,hz,mul_zero])
    rw [hq,MvPolynomial.totalDegree_mul_of_isDomain hLn hqn]
    exact Nat.le_add_right _ _
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=actual_irred_product_cut_budget hV L hL
  rw [hFset]
  refine ⟨m,W,d,b,hW,fun i=>⟨?_,(hWi i).2⟩,hb.trans (Nat.mul_le_mul_left B hDegree)⟩
  have hAlg:IsAlgebraic (V∩{x|MvPolynomial.eval x F=0}):=by
    apply inter_algebraic hV.1.1
    have he:{x|MvPolynomial.eval x F=0}=zeroLocus (Ideal.span ({F}:Set (CoordRing (n+1)))):=by
      ext x
      constructor
      · intro hx
        have H:Ideal.span {F}≤vanishingIdeal ({x}:Set (ComplexCoords (n+1))):=Ideal.span_le.mpr (by
          intro q hq
          rw [mem_singleton_iff.mp hq]
          change F∈vanishingIdeal ({x}:Set (ComplexCoords (n+1)))
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
          exact hx)
        exact zeroLocus_anti_mono H (zeroLocus_vanishingIdeal_le {x} (mem_singleton x))
      · intro hx
        exact hx F (Ideal.subset_span (mem_singleton F))
    exact he.symm ▸ actual_zeroLocus_algebraic _
  have hdim:=proper_dimension_drop hV.1 hAlg ⟨inter_subset_left,fun H=>hF (fun x hx=>(H hx).2)⟩
  rw [hV.2.1] at hdim
  have hSub:W i⊆V∩{x|MvPolynomial.eval x F=0}:=by
    rw [hFset,hW]
    exact fun x hx=>mem_iUnion.mpr ⟨i,hx⟩
  have hh:=actual_dimension_mono hSub
  rw [(hWi i).2.2.1] at hh
  have HH:((d i:ℕ):WithBot ℕ∞)+1≤((k+1:ℕ):WithBot ℕ∞):=(add_le_add_right hh 1).trans hdim
  rw [←Nat.cast_succ] at HH
  exact Nat.le_of_succ_le_succ (by exact_mod_cast HH)

theorem actual_projective_budget_mono_degree {n d B C:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget d B V) (hBC:B≤C):ProjectiveVarietyBudget d C V := by
  obtain ⟨m,W,e,b,hW,hWi,hb⟩:=hV
  exact ⟨m,W,e,b,hW,hWi,hb.trans hBC⟩

theorem actual_projective_partition_wall_degree_full {n k B D:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V)
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords (k+1)) (hπ:π '' V=univ)
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) (hD:q.totalDegree≤D):
    ProjectiveVarietyBudget k (B*D) (actualWall V π q) := by
  cases n with
  | zero =>
    have H:=actual_irred_dimension_le_ambient hV.1 hV.2.1
    omega
  | succ n =>
    let F:=complexLinearPullback π (MvPolynomial.map Complex.ofRealHom q)
    have hF:F∉vanishingIdeal V:=by
      intro H
      have hq0:MvPolynomial.map Complex.ofRealHom q=0:=by
        apply MvPolynomial.funext
        intro y
        obtain ⟨x,hx,rfl⟩:y∈π '' V:=hπ.symm ▸ mem_univ _
        rw [map_zero,←complexLinearPullback_eval]
        exact H x hx
      exact hq (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa using hq0))
    have hFd:F.totalDegree≤D:=
      (aeval_linear_totalDegree (linearComponentPoly π) (linearComponentPoly_degree π) _).trans
        ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hD)
    have he:actualWall V π q=V∩{x|MvPolynomial.eval x F=0}:=by
      ext x
      simp [actualWall,F,complexLinearPullback_eval]
    rw [he]
    exact actual_projective_budget_mono_degree (actual_polynomial_cut_degree_full hV F hF) (Nat.mul_le_mul_left B hFd)

end
end R163.Actual
