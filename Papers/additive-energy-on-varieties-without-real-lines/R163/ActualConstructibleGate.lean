import R163.ActualProjectiveDegree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! Constructible gate transfer for actual complex affine parameters.
Chevalley's theorem is used through its genuine finite-presentation ring
homomorphism statement; the complex-point realization of the image is
proved by the Nullstellensatz, not an assumed constructible image for
arbitrary sets. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 150000

/-- Evaluation at an actual complex point gives its prime ideal. -/
def coordEvalSpec {ι:Type*} (x:ι→ℂ):PrimeSpectrum (MvPolynomial ι ℂ):=
  ⟨RingHom.ker (MvPolynomial.eval x),RingHom.ker_isPrime (MvPolynomial.eval x)⟩

@[simp] theorem coordEvalSpec_mem {ι:Type*} (x:ι→ℂ) (p:MvPolynomial ι ℂ):
    p∈(coordEvalSpec x).asIdeal↔MvPolynomial.eval x p=0 := Iff.rfl

/-- The actual complex points of a basic constructible tuple. -/
theorem coordEvalSpec_mem_basic {ι:Type*} (x:ι→ℂ)
    (C:PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι ℂ)):
    coordEvalSpec x∈C.toSet ↔
       (∀ i,MvPolynomial.eval x (C.g i)=0) ∧ MvPolynomial.eval x C.f≠0 := by
  unfold PrimeSpectrum.BasicConstructibleSetData.toSet
  rw [Set.mem_diff,PrimeSpectrum.mem_zeroLocus,PrimeSpectrum.mem_zeroLocus]
  simp only [Set.range_subset_iff,Set.singleton_subset_iff]
  change ((∀ i, MvPolynomial.eval x (C.g i)=0) ∧ MvPolynomial.eval x C.f≠0) ↔ _
  rfl

/-- If no actual real point of a nonempty Euclidean open set belongs to a
constructible bad locus, all complex points of the bad locus lie in a single
proper polynomial hypersurface. The finite basic-constructible description
gives an explicit product of nonzero equations. -/
theorem actual_constructible_real_open_gate {n:ℕ}
    (s:Set (PrimeSpectrum (CoordRing n))) (hs:IsConstructible s)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hbad:∀ x∈U,coordEvalSpec (realEmbed x)∉s):
    ∃ H:CoordRing n,H≠0∧∀ x:ComplexCoords n,coordEvalSpec x∈s→MvPolynomial.eval x H=0 := by
  classical
  obtain ⟨S,hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  have Hlocal : ∀ c : S,∃ p:CoordRing n,p≠0∧
      ∀ x:ComplexCoords n,coordEvalSpec x∈c.1.toSet→MvPolynomial.eval x p=0 := by
    intro c
    by_cases h : ∃ i,c.1.g i≠0
    · obtain ⟨i,hi⟩ := h
      refine ⟨c.1.g i,hi,fun x hx=>((coordEvalSpec_mem_basic x c.1).mp hx).1 i⟩
    · push_neg at h
      have hf:c.1.f=0 := by
        by_contra hn
        obtain ⟨x,hx,hxne⟩:∃ x∈U,MvPolynomial.eval (realEmbed x) c.1.f≠0:=by
          by_contra! H
          exact hn (complexPoly_zero_of_real_open c.1.f U hU hUn H)
        apply hbad x hx
        rw [←hS]
        apply Set.mem_iUnion₂.mpr
        exact ⟨c.1,c.2,(coordEvalSpec_mem_basic (realEmbed x) c.1).mpr
          ⟨fun i=>by rw [h i,map_zero],hxne⟩⟩
      refine ⟨1,one_ne_zero,?_⟩
      intro x hx
      have H:=((coordEvalSpec_mem_basic x c.1).mp hx).2
      rw [hf,map_zero] at H
      exact (H rfl).elim
  choose p hp hpzero using Hlocal
  let H:=∏ c:S,p c
  have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun c _=>hp c)
  refine ⟨H,hH,?_⟩
  intro x hx
  rw [←hS] at hx
  obtain ⟨c,hc,hcx⟩:=Set.mem_iUnion₂.mp hx
  rw [show H=∏ c:S,p c from rfl,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,hc⟩:S)) (hpzero ⟨c,hc⟩ x hcx)

/-- Projection onto the parameter variables (right summand). -/
def rightParameterHom (m n:ℕ):CoordRing m→+* MvPolynomial (Fin n ⊕ Fin m) ℂ:=
  (MvPolynomial.rename Sum.inr).toRingHom

theorem rightParameterHom_finitePresentation (m n:ℕ):
    (rightParameterHom m n).FinitePresentation := by
  let E:=MvPolynomial.sumAlgEquiv ℂ (Fin n) (Fin m)
  let f:CoordRing m→+* MvPolynomial (Fin n) (CoordRing m):=MvPolynomial.C
  have hf:f.FinitePresentation := by
    change (algebraMap (CoordRing m) (MvPolynomial (Fin n) (CoordRing m))).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  let g: MvPolynomial (Fin n) (CoordRing m)→+* MvPolynomial (Fin n ⊕ Fin m) ℂ :=
    E.symm.toAlgHom.toRingHom
  have hg:g.FinitePresentation := by
    apply RingHom.FinitePresentation.of_surjective g E.symm.surjective
    rw [(RingHom.injective_iff_ker_eq_bot g).mp E.symm.injective]
    exact Submodule.fg_bot
  have hgf:g.comp f=rightParameterHom m n := by
    have H:E.toAlgHom.toRingHom.comp (rightParameterHom m n)=f:=by
      exact congrArg AlgHom.toRingHom (MvPolynomial.sumAlgEquiv_comp_rename_inr
        (R:=ℂ) (S₁:=Fin n) (S₂:=Fin m))
    apply RingHom.ext
    intro p
    apply E.injective
    change E (E.symm (f p))=E (rightParameterHom m n p)
    rw [E.apply_symm_apply]
    exact (congrArg (fun T:CoordRing m→+* MvPolynomial (Fin n) (CoordRing m)=>T p) H).symm
  rw [←hgf]
  exact RingHom.FinitePresentation.comp hg hf

theorem rightParameterHom_comap_eval {m n:ℕ}
    (x:ComplexCoords m) (y:ComplexCoords n):
    PrimeSpectrum.comap (rightParameterHom m n) (coordEvalSpec (Sum.elim y x)) =
      coordEvalSpec x := by
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval (Sum.elim y x) (MvPolynomial.rename Sum.inr p)=0 ↔ MvPolynomial.eval x p=0
  rw [MvPolynomial.eval_rename]
  rfl

/-- Chevalley's image of a constructible spectrum locus has exactly the
expected actual complex parameter points. Every prime ideal over an
evaluation point can be specialized to a complex point preserving the
chosen basic constructible inequation by the Nullstellensatz. -/
theorem rightParameterHom_complex_image {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) ℂ)))
    (hs:IsConstructible s) (x:ComplexCoords m):
    coordEvalSpec x∈PrimeSpectrum.comap (rightParameterHom m n) '' s ↔
      ∃ y:ComplexCoords n,coordEvalSpec (Sum.elim y x)∈s := by
  constructor
  · rintro ⟨J,hJ,hparam⟩
    obtain ⟨S,hS⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
    rw [←hS] at hJ
    obtain ⟨c,hc,hJc⟩:=Set.mem_iUnion₂.mp hJ
    have hp:∀ i,c.g i∈J.asIdeal:=fun i=>hJc.1 ⟨i,rfl⟩
    have hf:c.f∉J.asIdeal:=fun H=>hJc.2 (Set.singleton_subset_iff.mpr H)
    letI : J.asIdeal.IsPrime:=J.isPrime
    obtain ⟨w,hw,hfw⟩:∃ w∈MvPolynomial.zeroLocus J.asIdeal,MvPolynomial.eval w c.f≠0 := by
      by_contra! H
      have hv:c.f∈MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus J.asIdeal):=H
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hv
      exact hf hv
    have hwparam:∀ i:Fin m,w (Sum.inr i)=x i := by
      intro i
      have hmem: MvPolynomial.X i-MvPolynomial.C (x i)∈
          (coordEvalSpec x).asIdeal:=by rw [coordEvalSpec_mem];simp
      rw [←hparam] at hmem
      have hmem':MvPolynomial.rename Sum.inr (MvPolynomial.X i-MvPolynomial.C (x i))∈J.asIdeal:=hmem
      have he:=hw _ hmem'
      simp only [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at he
      exact he
    let y:ComplexCoords n:=fun i=>w (Sum.inl i)
    have he:Sum.elim y x=w:=by
      funext i
      cases i with
      | inl i=>rfl
      | inr i=>exact (hwparam i).symm
    refine ⟨y,?_⟩
    rw [he,←hS]
    exact Set.mem_iUnion₂.mpr ⟨c,hc,(coordEvalSpec_mem_basic w c).mpr
      ⟨fun i=>hw _ (hp i),hfw⟩⟩
  · rintro ⟨y,hy⟩
    exact ⟨coordEvalSpec (Sum.elim y x),hy,rightParameterHom_comap_eval x y⟩


/-- A genuine existential polynomial parameter projection, with proper
generic gate when all witnesses are excluded on a nonempty real open set. -/
theorem actual_constructible_projection_real_open_gate {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) ℂ)))
    (hs:IsConstructible s) (U:Set (RealCoords m)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hbad:∀ x∈U,∀ y:ComplexCoords n,coordEvalSpec (Sum.elim y (realEmbed x))∉s):
    ∃ H:CoordRing m,H≠0∧∀ x:ComplexCoords m,∀ y:ComplexCoords n,
      coordEvalSpec (Sum.elim y x)∈s→MvPolynomial.eval x H=0 := by
  let t:=PrimeSpectrum.comap (rightParameterHom m n) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image
    (rightParameterHom_finitePresentation m n) hs
  obtain ⟨H,hH,hh⟩:=actual_constructible_real_open_gate t ht U hU hUn
    (fun x hx H=>by
      obtain ⟨y,hy⟩:=(rightParameterHom_complex_image s hs (realEmbed x)).mp H
      exact hbad x hx y hy)
  exact ⟨H,hH,fun x y hy=>hh x ((rightParameterHom_complex_image s hs x).mpr ⟨y,hy⟩)⟩

theorem actual_constructible_comap_preimage {A B:Type*} [CommRing A] [CommRing B]
    (f:A→+* B) {s:Set (PrimeSpectrum A)} (hs:IsConstructible s):
    IsConstructible (PrimeSpectrum.comap f ⁻¹' s) := by
  obtain ⟨S,rfl⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  rw [←PrimeSpectrum.ConstructibleSetData.toSet_map]
  exact (S.map f).isConstructible_toSet

theorem coordEvalSpec_rename {ι κ:Type*} (f:ι→κ) (x:κ→ℂ):
    PrimeSpectrum.comap (MvPolynomial.rename f).toRingHom (coordEvalSpec x) =
      coordEvalSpec (x∘f) := by
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval x (MvPolynomial.rename f p)=0 ↔ MvPolynomial.eval (x∘f) p=0
  rw [MvPolynomial.eval_rename]

/-- The coordinate renaming selecting witness i among r joint witnesses. -/
def chooseWitnessVar {r n m:ℕ} (i:Fin r):Fin n ⊕ Fin m→Fin (r*n)⊕Fin m :=
  Sum.map (fun j=>finProdFinEquiv (i,j)) id

def witnessCoords {r n:ℕ} (z:ComplexCoords (r*n)) (i:Fin r):ComplexCoords n:=
  fun j=>z (finProdFinEquiv (i,j))

theorem chooseWitnessVar_eval {r n m:ℕ} (i:Fin r) (z:ComplexCoords (r*n)) (x:ComplexCoords m):
    (Sum.elim z x)∘chooseWitnessVar (m:=m) i=Sum.elim (witnessCoords z i) x := by
  funext j
  cases j <;> rfl

/-- Spectrum locus of r distinct actual points in the same constructible
fiber. All r labels are constrained by the original locus s, and each
pair of different labels differs in at least one actual coordinate.
The finite unions of basic opens are essential: no multiplicities or
assumed injectivity of a projection are substituted. -/
def distinctWitnessLocus {n m:ℕ} (r:ℕ)
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))):
    Set (PrimeSpectrum (MvPolynomial (Fin (r*n)⊕Fin m) ℂ)) :=
  (⋂ i:Fin r,PrimeSpectrum.comap (MvPolynomial.rename (chooseWitnessVar (n:=n) (m:=m) i)).toRingHom ⁻¹' s)
    ∩ ⋂ p:{p:Fin r×Fin r // p.1≠p.2},⋃ j:Fin n,
      (↑(PrimeSpectrum.basicOpen ((MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.1,j))) : MvPolynomial (Fin (r*n)⊕Fin m) ℂ)-
        MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.2,j))))) : Set (PrimeSpectrum (MvPolynomial (Fin (r*n)⊕Fin m) ℂ)))

theorem distinctWitnessLocus_constructible {n m:ℕ} (r:ℕ)
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))) (hs:IsConstructible s):
    IsConstructible (distinctWitnessLocus r s) := by
  unfold distinctWitnessLocus
  exact (IsConstructible.iInter (fun i=>actual_constructible_comap_preimage _ hs)).inter
    (IsConstructible.iInter (fun p=>IsConstructible.iUnion (fun j=>PrimeSpectrum.isConstructible_basicOpen)))

theorem distinctWitnessLocus_eval {r n m:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ)))
    (z:ComplexCoords (r*n)) (x:ComplexCoords m):
    coordEvalSpec (Sum.elim z x)∈distinctWitnessLocus r s ↔
      (∀ i:Fin r,coordEvalSpec (Sum.elim (witnessCoords z i) x)∈s) ∧
      Function.Injective (witnessCoords (r:=r) (n:=n) z) := by
  unfold distinctWitnessLocus
  rw [Set.mem_inter_iff]
  have hA:(coordEvalSpec (Sum.elim z x)∈
      ⋂ i:Fin r,PrimeSpectrum.comap (MvPolynomial.rename (chooseWitnessVar (n:=n) (m:=m) i)).toRingHom ⁻¹' s) ↔
      ∀ i:Fin r,coordEvalSpec (Sum.elim (witnessCoords z i) x)∈s := by
    simp only [Set.mem_iInter,Set.mem_preimage,coordEvalSpec_rename,chooseWitnessVar_eval]
  rw [hA,Set.mem_iInter]
  constructor
  · rintro ⟨ha,H⟩
    refine ⟨ha,?_⟩
    intro i j h
    by_contra hne
    obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (H ⟨(i,j),hne⟩)
    change MvPolynomial.eval (Sum.elim z x)
      (MvPolynomial.X (Sum.inl (finProdFinEquiv (i,k)))-
       MvPolynomial.X (Sum.inl (finProdFinEquiv (j,k))))≠0 at hk
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X] at hk
    exact hk (sub_eq_zero.mpr (congrFun h k))
  · rintro ⟨ha,H⟩
    refine ⟨ha,?_⟩
    intro p
    apply Set.mem_iUnion.mpr
    obtain ⟨k,hk⟩:∃ k:Fin n,witnessCoords z p.1.1 k≠witnessCoords z p.1.2 k:=by
      by_contra hno
      have he:∀ k:Fin n,witnessCoords z p.1.1 k=witnessCoords z p.1.2 k:=by
        intro k
        by_contra hne
        exact hno ⟨k,hne⟩
      exact p.2 (H (funext he))
    refine ⟨k,?_⟩
    change MvPolynomial.eval (Sum.elim z x)
      (MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.1,k)))-
       MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.2,k))))≠0
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X]
    exact sub_ne_zero.mpr hk

/-- Encode any r-tuple of complex points by the genuine joint coordinate
parameter. This is an exact bijective indexing convention. -/
def packWitness {r n:ℕ} (w:Fin r → ComplexCoords n):ComplexCoords (r*n):=
  fun j=>w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem witnessCoords_pack {r n:ℕ} (w:Fin r → ComplexCoords n):
    witnessCoords (packWitness w)=w:=by
  funext i j
  simp [witnessCoords,packWitness]

/-- Finite cardinal bound iff there are no B+1 distinct points in the set. -/
theorem finite_ncard_le_iff_no_many {α:Type*} [Nonempty α] (S:Set α) (B:ℕ):
    S.Finite∧S.ncard≤B ↔
      ¬∃ f:Fin (B+1)→α,(∀ i,f i∈S)∧Function.Injective f := by
  rw [←Set.encard_le_coe_iff_finite_ncard_le]
  constructor
  · intro h
    rintro ⟨f,hf,hi⟩
    have H:Set.encard (Set.univ:Set (Fin (B+1)))≤S.encard:=
      Set.encard_le_encard_of_injOn (fun i _=>hf i) hi.injOn
    have hB:(B+1:ℕ∞)≤S.encard:=by simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using H
    exact (not_le_of_gt (show (B:ℕ∞)<(B+1:ℕ∞) by exact_mod_cast Nat.lt_succ_self B)) (hB.trans h)
  · intro h
    by_contra hnot
    have H:=lt_of_not_ge hnot
    have hlarge:(B+1:ℕ∞)≤S.encard:=by
      by_cases hS:S.Finite
      · have hn:B<S.ncard:=by
          rw [←hS.cast_ncard_eq] at H
          exact_mod_cast H
        rw [←hS.cast_ncard_eq]
        exact_mod_cast Nat.succ_le_of_lt hn
      · rw [Set.Infinite.encard_eq (show S.Infinite from hS)]
        exact le_top
    have Hle:Set.encard (Set.univ:Set (Fin (B+1)))≤S.encard:=by simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using hlarge
    obtain ⟨f,hf,hi⟩:=
      (Set.finite_univ:Set.Finite (Set.univ:Set (Fin (B+1)))).exists_injOn_of_encard_le Hle
    exact h ⟨f,fun i=>hf (Set.mem_univ i),fun i j he=>hi (Set.mem_univ i) (Set.mem_univ j) he⟩

/-- Generic complex fiber cardinal bound for a real-parameter constructible
family: a finite bound on a nonempty real Euclidean open set is inherited
by all complex parameters outside one nonzero polynomial gate. -/
theorem actual_constructible_generic_fiber_bound {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))) (hs:IsConstructible s)
    (B:ℕ) (U:Set (RealCoords m)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hgood:∀ x∈U,({y:ComplexCoords n|coordEvalSpec (Sum.elim y (realEmbed x))∈s}).Finite ∧
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y (realEmbed x))∈s}).ncard≤B):
    ∃ H:CoordRing m,H≠0∧∀ x:ComplexCoords m,MvPolynomial.eval x H≠0→
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y x)∈s}).Finite ∧
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y x)∈s}).ncard≤B := by
  let S:=distinctWitnessLocus (B+1) s
  have hS:IsConstructible S:=distinctWitnessLocus_constructible _ _ hs
  obtain ⟨H,hH,Hgate⟩:=actual_constructible_projection_real_open_gate S hS U hU hUn
    (fun x hx z hz=>by
      obtain ⟨ha,hi⟩:=(distinctWitnessLocus_eval s z (realEmbed x)).mp hz
      exact (finite_ncard_le_iff_no_many _ _).mp (hgood x hx) ⟨_,ha,hi⟩)
  refine ⟨H,hH,fun x hx=>(finite_ncard_le_iff_no_many _ _).mpr ?_⟩
  rintro ⟨w,hw,hi⟩
  let z:=packWitness w
  have hz:coordEvalSpec (Sum.elim z x)∈S:=
    (distinctWitnessLocus_eval s z x).mpr (by rw [show witnessCoords z=w from witnessCoords_pack w]; exact ⟨hw,hi⟩)
  exact hx (Hgate x z hz)

end
end R163.Actual
