import Directional.ActualDependentCover
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def rankSum (h:Fin k→Form (EVec d))(η:ℝ)(S:Set (EVec d)):ℕ:=
  ∑ i:Fin k,(treeWeight (h i) η S).toNat
lemma rank_of_adaptive_bound (η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞))(l:Form (EVec d)):treeWeight l η S≤(R:ℕ∞):=
  (le_iSup (fun h=>treeWeight h η S) l).trans hS
lemma rank_finite_of_bound (η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞))(l:Form (EVec d)):treeWeight l η S≠⊤:=
  (lt_of_le_of_lt (rank_of_adaptive_bound η S hS l) (ENat.coe_lt_top R)).ne
lemma rankSum_bound (h:Fin k→Form (EVec d))(η:ℝ)(S:Set (EVec d)){R:ℕ}
    (hS:adaptiveWeight η S≤(R:ℕ∞)):rankSum h η S≤k*R:=by
  unfold rankSum
  calc
    _≤∑ _i:Fin k,R:=Finset.sum_le_sum (fun i _=>ENat.toNat_le_of_le_coe (rank_of_adaptive_bound η S hS (h i)))
    _=_:=by simp

lemma rankSum_strict (h:Fin k→Form (EVec d))(η:ℝ){S U:Set (EVec d)}(hU:U⊆S)
    (hf:∀ i,treeWeight (h i) η S≠⊤)(hdrop:∃ i,treeWeight (h i) η U<treeWeight (h i) η S):
    rankSum h η U<rankSum h η S:=by
  obtain ⟨i,hi⟩:=hdrop
  have hfi:treeWeight (h i) η U≠⊤:=(hi.trans_le le_top).ne
  have hlt:(treeWeight (h i) η U).toNat<(treeWeight (h i) η S).toNat:=by
    apply ENat.coe_lt_coe.mp
    rwa [ENat.coe_toNat hfi,ENat.coe_toNat (hf i)]
  unfold rankSum
  exact Finset.sum_lt_sum (fun j _=>ENat.toNat_le_toNat (treeWeight_mono hU) (hf j)) ⟨i,Finset.mem_univ _,hlt⟩

lemma allPairSlices_hereditary (h:Fin k→Form (EVec d)){S U:Set (EVec d)}(hU:U⊆S)
    {b:ℕ}(hOld:allPairSlices h S b):allPairSlices h U b:=
  fun i j hij l=>complexity_hereditary (hOld i j hij l) (fun u hu=>⟨hU hu.1,hu.2⟩)

lemma complexity_ambient_small (d b:ℕ)(hd:d≤1)(S:Set (EVec d)):Complexity d b S:=by
  by_cases h0:d=0
  · subst d;exact Complexity.axis S 0 (fun u _=>⟨0,Subsingleton.elim _ _⟩)
  · have h1:d=1:=by omega
    subst d
    let v:EVec 1:=EuclideanSpace.single 0 1
    refine Complexity.axis S v (fun u _=>⟨u 0,?_⟩)
    ext i
    have he:i=0:=Subsingleton.elim _ _
    subst i
    simp [v,EuclideanSpace.single_apply]

/-- Genuine proper span reduction: choose coordinates on the actual span
and pull back every allowed linear test to the smaller Euclidean space. -/
theorem complexity_proper_span {η:ℝ}{R B:ℕ}
    (hSmall:∀ m<d,∀ S:Set (EVec m),adaptiveWeight η S≤(R:ℕ∞) → Complexity m B S)
    {S:Set (EVec d)}(hS:adaptiveWeight η S≤(R:ℕ∞))
    (hsp:Submodule.span ℝ S≠⊤):Complexity d B S:=by
  let W:=Submodule.span ℝ S
  let m:=Module.finrank ℝ W
  have hm:m<d:=by
    have H:=Submodule.finrank_lt hsp
    rw [finrank_euclideanSpace_fin] at H
    exact H
  let T:EVec m≃ₗ[ℝ]W:=LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  let A:EVec m→ₗ[ℝ]EVec d:=W.subtype.comp T.toLinearMap
  have hA:Function.Injective A:=Subtype.val_injective.comp T.injective
  let U:=A⁻¹' S
  have he:A '' U=S:=by
    ext u;constructor
    · rintro ⟨v,hv,rfl⟩;exact hv
    · intro hu
      let w:W:=⟨u,Submodule.subset_span hu⟩
      refine ⟨T.symm w,?_,?_⟩
      · change A (T.symm w)∈S
        change ((T (T.symm w)):EVec d)∈S
        rw [T.apply_symm_apply];exact hu
      · change ((T (T.symm w)):EVec d)=u
        rw [T.apply_symm_apply]
  rw [←he]
  exact Complexity.linearImage A hA U (hSmall m hm U (rank_bound_preimage η A hA hS))

lemma full_span_nonempty {S:Set (EVec d)}(hd:0<d)(hsp:Submodule.span ℝ S=⊤):S.Nonempty:=by
  by_contra H
  have he:S=∅:=not_nonempty_iff_eq_empty.mp H
  rw [he,Submodule.span_empty] at hsp
  have hvec:EuclideanSpace.single ⟨0,hd⟩ (1:ℝ) ∈(⊥:Submodule ℝ (EVec d)):=by rw [hsp];trivial
  have hz:EuclideanSpace.single (⟨0,hd⟩:Fin d) (1:ℝ)=(0:EVec d):=by simpa using hvec
  have H:=congrArg (fun v:EVec d=>v (⟨0,hd⟩:Fin d)) hz
  simp [EuclideanSpace.single_apply] at H

lemma zero_set_proper_span (g:Form (EVec d))(hg:g≠0)(S:Set (EVec d)):
    Submodule.span ℝ {u∈S|g u=0}≠⊤:=by
  intro he
  have H:Submodule.span ℝ {u∈S|g u=0}≤LinearMap.ker g:=
    Submodule.span_le.mpr (fun _ hu=>LinearMap.mem_ker.mpr hu.2)
  rw [he] at H
  apply hg
  ext u
  exact LinearMap.mem_ker.mp (H Submodule.mem_top)

/-- A basis of genuine coordinate functionals is an invertible linear
coordinate map on the actual Euclidean space. -/
def formCoordinates (h:Fin d→Form (EVec d)):EVec d→ₗ[ℝ]EVec d:=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp (LinearMap.pi h)
lemma formCoordinates_apply (h:Fin d→Form (EVec d))(u:EVec d)(i:Fin d):
    formCoordinates h u i=h i u:=rfl
lemma formCoordinates_injective (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h):
    Function.Injective (formCoordinates h):=by
  have hsp:Submodule.span ℝ (range h)=⊤:=hli.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,Subspace.dual_finrank_eq,finrank_euclideanSpace_fin])
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hZ:∀ i,h i u=0:=by
    intro i
    have H:=congrArg (fun w:EVec d=>w i) (LinearMap.mem_ker.mp hu)
    exact H
  let g:Form (EVec d):=(innerSL ℝ u).toLinearMap
  have hg:g∈Submodule.span ℝ (range h):=by rw [hsp];exact Submodule.mem_top
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  have H:=LinearMap.congr_fun ha u
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hZ,mul_zero,Finset.sum_const_zero] at H
  change 0=⟪u,u⟫_ℝ at H
  rw [real_inner_self_eq_norm_sq] at H
  exact norm_eq_zero.mp (by nlinarith)
def formCoordinateEquiv (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h):EVec d≃ₗ[ℝ]EVec d:=
  LinearEquiv.ofBijective (formCoordinates h) ⟨formCoordinates_injective h hli,
    LinearMap.injective_iff_surjective.mp (formCoordinates_injective h hli)⟩

lemma formCoordinateEquiv_form (h:Fin d→Form (EVec d))(hli:LinearIndependent ℝ h)(i:Fin d):
    (coordForm i).comp (formCoordinateEquiv h hli).toLinearMap=h i:=by ext u;rfl

lemma complexity_full_coordinates {d b:ℕ}(hd:2≤d)(h:Fin d→Form (EVec d))
    (hli:LinearIndependent ℝ h)(S:Set (EVec d))(hn:∀ i u,u∈S→h i u≠0)
    (hOld:allPairSlices h S b):Complexity d (b+1) S:=by
  apply Complexity.slice hd (formCoordinateEquiv h hli)
  · intro i
    have he:coordinateZero (fun j=>(coordForm j).comp (formCoordinateEquiv h hli).toLinearMap) i S=∅:=by
      ext u
      change (u∈S∧((coordForm i).comp (formCoordinateEquiv h hli).toLinearMap) u=0)↔u∈∅
      rw [formCoordinateEquiv_form]
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun H=>hn i u H.1 H.2
    rw [he];exact complexity_empty d b
  · intro i j hij l
    rw [formCoordinateEquiv_form,formCoordinateEquiv_form]
    exact hOld i j hij.ne l

lemma ratioSlice_subset_annulus (H G:Form (EVec d))(S:Set (EVec d))(l:ℤ):
    ratioSlice H G l S⊆ratioAnnulus H G ((2:ℝ)^l) S:=by
  intro u hu
  refine ⟨hu.1,hu.2.1,hu.2.2.1.le,?_⟩
  rw [mul_comm (2:ℝ),←zpow_add_one₀ (by norm_num)]
  exact hu.2.2.2

lemma ratioSlice_reverse_subset_annulus (H G:Form (EVec d))(S:Set (EVec d))(l:ℤ):
    ratioSlice G H l S⊆ratioAnnulus H G (1/(2:ℝ)^(l+1)) S:=by
  intro u hu
  have hI:u∈ratioInterval G H ((2:ℝ)^l) 2 S:=ratioSlice_subset_annulus G H S l hu
  have hR:=ratioInterval_reverse G H S (r:=(2:ℝ)^l) (M:=2) (by positivity) (by norm_num) hI
  rw [show (2:ℝ)*2^l=2^(l+1) by rw [zpow_add_one₀ (by norm_num),mul_comm]] at hR
  exact hR

lemma allPairSlices_snoc (h:Fin k→Form (EVec d))(g:Form (EVec d))(S:Set (EVec d))
    {b c:ℕ}(hOld:allPairSlices h S b)(hNew:allNewAnnuli h g S c):
    allPairSlices (Fin.snoc h g) S (max b c):=by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · -- last versus an old coordinate
    intro j
    refine Fin.lastCases ?_ ?_ j
    · intro H l;exact False.elim (H rfl)
    · intro j H l
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact complexity_mono_cost (complexity_hereditary (hNew j _ (by positivity)) (ratioSlice_reverse_subset_annulus (h j) g S l)) (le_max_right ..)
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · intro H l
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact complexity_mono_cost (complexity_hereditary (hNew i _ (by positivity)) (ratioSlice_subset_annulus (h i) g S l)) (le_max_right ..)
    · intro j H l
      simp only [Fin.snoc_castSucc]
      exact complexity_mono_cost (hOld i j (fun he=>H (congrArg Fin.castSucc he)) l) (le_max_left ..)
end
end Directional
