import R163.ActualSpecialSectionBudget

/-! Exact generic cardinality of the actual projective sections, through
the constructible dichotomy rather than multiplicity or a model field. -/
namespace R163.Actual
open Set Ideal MvPolynomial PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_constructible_generic_dichotomy {n:ℕ}
    (s:Set (PrimeSpectrum (CoordRing n))) (hs:IsConstructible s):
    ∃ H:CoordRing n,H≠0∧
      ((∀ x:ComplexCoords n,MvPolynomial.eval x H≠0→coordEvalSpec x∈s)∨
       (∀ x:ComplexCoords n,MvPolynomial.eval x H≠0→coordEvalSpec x∉s)) := by
  classical
  obtain ⟨S,hS⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  by_cases h:∃ c:S,(∀ i,c.1.g i=0)∧c.1.f≠0
  · obtain ⟨c,hg,hf⟩:=h
    refine ⟨c.1.f,hf,Or.inl (fun x hx=>?_ )⟩
    rw [←hS]
    exact mem_iUnion₂.mpr ⟨c.1,c.2,(coordEvalSpec_mem_basic x c.1).mpr
      ⟨fun i=>by rw [hg i,map_zero],hx⟩⟩
  · have hlocal:∀ c:S,∃ p:CoordRing n,p≠0∧
        ∀ x:ComplexCoords n,coordEvalSpec x∈c.1.toSet→MvPolynomial.eval x p=0:=by
      intro c
      by_cases h':∃ i,c.1.g i≠0
      · obtain ⟨i,hi⟩:=h'
        exact ⟨c.1.g i,hi,fun x hx=>((coordEvalSpec_mem_basic x c.1).mp hx).1 i⟩
      · push_neg at h'
        have hf:c.1.f=0:=by
          by_cases hn:c.1.f=0
          · exact hn
          · exact (h ⟨c,h',hn⟩).elim
        refine ⟨1,one_ne_zero,?_⟩
        intro x hx
        have H:=((coordEvalSpec_mem_basic x c.1).mp hx).2
        rw [hf,map_zero] at H
        exact (H rfl).elim
    choose p hp hpzero using hlocal
    let H:=∏ c:S,p c
    have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun c _=>hp c)
    refine ⟨H,hH,Or.inr (fun x hx hsx=>?_)⟩
    rw [←hS] at hsx
    obtain ⟨c,hc,hcx⟩:=mem_iUnion₂.mp hsx
    apply hx
    rw [show H=∏ c:S,p c from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,hc⟩:S)) (hpzero ⟨c,hc⟩ x hcx)

theorem actual_generic_projective_threshold {n d:ℕ} (V:Set (ComplexCoords n)) (r:ℕ):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ((∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y H≠0 →
        ∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f)∨
       (∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y H≠0 →
        ¬∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f)) := by
  let s:=distinctWitnessLocus r (projectiveSectionLocus (d:=d) V)
  have hs:IsConstructible s:=distinctWitnessLocus_constructible _ _ (projectiveSectionLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (r*(n+1))) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image
    (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔
      ∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (r*(n+1))) '' s from rfl,
      rightParameterHom_complex_image s hs]
    constructor
    · rintro ⟨z,hz⟩
      have h:=(distinctWitnessLocus_eval (projectiveSectionLocus (d:=d) V) z y).mp hz
      exact ⟨witnessCoords z,fun i=>(projectiveSectionLocus_eval _ _ _).mp (h.1 i),h.2⟩
    · rintro ⟨f,hf,hi⟩
      refine ⟨packWitness f,(distinctWitnessLocus_eval (projectiveSectionLocus (d:=d) V) _ _).mpr ?_⟩
      rw [witnessCoords_pack]
      exact ⟨fun i=>(projectiveSectionLocus_eval _ _ _).mpr (hf i),hi⟩
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,?_⟩
  rcases h with h|h
  · exact Or.inl (fun y hy=>(he y).mp (h y hy))
  · exact Or.inr (fun y hy H=>h y hy ((he y).mpr H))

theorem actual_generic_projective_count {n d B:ℕ} {V:Set (ComplexCoords n)} (hB:ProjectiveDegreeLE V d B):
    ∃ (b:ℕ) (G:CoordRing (d*(n+1))),b≤B∧G≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) G≠0 →
        (projectiveSection V C).Finite∧(projectiveSection V C).ncard=b := by
  obtain ⟨H,hH,hHs⟩:=hB
  choose P hP hth using fun r:Fin (B+2)=>actual_generic_projective_threshold (d:=d) V r.val
  let G:=H*(∏ r:Fin (B+2),P r)
  have hG:G≠0:=mul_ne_zero hH (Finset.prod_ne_zero_iff.mpr (fun r _=>hP r))
  have hfactor:∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y G≠0 →
      MvPolynomial.eval y H≠0 ∧ ∀ r,MvPolynomial.eval y (P r)≠0 := by
    intro y hy
    change MvPolynomial.eval y (H*(∏ r:Fin (B+2),P r))≠0 at hy
    rw [map_mul,map_prod] at hy
    exact ⟨left_ne_zero_of_mul hy,fun r=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) r (Finset.mem_univ r)⟩
  obtain ⟨M,y,hy⟩:=real_generic_section_exists hG
  let C0:=affineSectionParameters M (realEmbed y)
  have hb0:=hHs C0 ((hfactor (sectionParameters C0) hy).1)
  let b:=(projectiveSection V C0).ncard
  refine ⟨b,G,hb0.2,hG,?_⟩
  intro C hC
  have hbC:=hHs C ((hfactor (sectionParameters C) hC).1)
  have hcomp:∀ a:Fin (B+2),
      (∃ f:Fin a.val → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V C0)∧Function.Injective f)↔
      (∃ f:Fin a.val → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V C)∧Function.Injective f):=by
    intro a
    rcases hth a with h|h
    · constructor
      · intro _
        have H:=h (sectionParameters C) ((hfactor _ hC).2 a)
        rwa [sectionMatrix_parameters] at H
      · intro _
        have H:=h (sectionParameters C0) ((hfactor _ hy).2 a)
        rwa [sectionMatrix_parameters] at H
    · have H1:=h (sectionParameters C0) ((hfactor _ hy).2 a)
      have H2:=h (sectionParameters C) ((hfactor _ hC).2 a)
      rw [sectionMatrix_parameters] at H1 H2
      exact ⟨fun H=>(H1 H).elim,fun H=>(H2 H).elim⟩
  refine ⟨hbC.1,le_antisymm ?_ ?_⟩
  · have h0:=((finite_ncard_le_iff_no_many (projectiveSection V C0) b).mp ⟨hb0.1,le_rfl⟩)
    have hbound:b+1<B+2:=by have :=hb0.2;change b≤B at this;omega
    apply And.right ((finite_ncard_le_iff_no_many (projectiveSection V C) b).mpr ?_)
    intro hw
    exact h0 ((hcomp ⟨b+1,hbound⟩).mpr hw)
  · let c:=(projectiveSection V C).ncard
    have h0:=((finite_ncard_le_iff_no_many (projectiveSection V C) c).mp ⟨hbC.1,le_rfl⟩)
    have hbound:c+1<B+2:=by have :=hbC.2;change c≤B at this;omega
    apply And.right ((finite_ncard_le_iff_no_many (projectiveSection V C0) c).mpr ?_)
    intro hw
    exact h0 ((hcomp ⟨c+1,hbound⟩).mp hw)

theorem actual_good_center_normalization_with_gate {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    {H:CoordRing (d*(n+1))} (hH:H≠0):
    ∃ (M:Fin d → RealCoords n) (y:RealCoords d),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 ∧
      (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0) ∧
      ∀ v:ComplexCoords d,(V∩(complexMatrixProjection M)⁻¹'{v}).Finite ∧
        (V∩(complexMatrixProjection M)⁻¹'{v}).Nonempty := by
  obtain ⟨M0,y,hy⟩:=real_generic_section_exists hH
  let U:Set (Fin d → RealCoords n):={M|MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0}
  let S:Set (Fin d → RealCoords n):={M|∀ x:ComplexCoords n,
    ProjectiveConePred V (Fin.cons 0 x) → complexMatrixProjection M x=0 → x=0}
  obtain ⟨M1,hM1,hS1⟩:=actual_projective_centers_dense n d hV hd U (section_coeff_matrix_open H _) ⟨M0,hy⟩
  obtain ⟨M,hM,g,hgi,hgint,hg⟩:=actual_normalization_dense n d hV hd (U∩S)
    ((section_coeff_matrix_open H _).inter (actual_projective_center_open V)) ⟨M1,hM1,hS1⟩
  have hsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hg hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  refine ⟨M,y,hM.1,hM.2,fun v=>⟨linearNormalization_finite_fibers g M hg hgint v,?_⟩⟩
  obtain ⟨x,hx,he⟩:v∈complexMatrixProjection M '' V:=hsurj.symm ▸ mem_univ _
  exact ⟨x,hx,he⟩

theorem actual_affine_normalization_gen_bound {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):
    ∃ B:ℕ,∀ H:CoordRing (k*(n+1)),H≠0 →
      ∃ (M:Fin k → RealCoords n) (y:RealCoords k),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 ∧
      (projectiveSection V (affineSectionParameters M (realEmbed y))).Finite ∧
      (projectiveSection V (affineSectionParameters M (realEmbed y))).ncard≤B := by
  obtain ⟨m,P,hP,hPe⟩:=finite_equations_subfamily (vanishingIdeal V:Set (CoordRing n))
  let D:=1+∑ i:Fin m,(P i).totalDegree
  have hD:1≤D:=by simp [D]
  have hPd:∀ i,(P i).totalDegree≤D:=by
    intro i
    have h:(P i).totalDegree≤∑ j:Fin m,(P j).totalDegree:=Finset.single_le_sum (f:=fun j=>(P j).totalDegree) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    dsimp [D]
    omega
  refine ⟨D^(2^n-1),fun H hH=>?_⟩
  obtain ⟨M,y,hgate,hcenter,hfib⟩:=actual_good_center_normalization_with_gate hV hd hH
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let Q (i:Fin k):CoordRing n:=realLinearForm (M i)-MvPolynomial.C (y i:ℂ)
  let F:Fin (m+k) → CoordRing n:=Fin.addCases P Q
  have hF:∀ i,(F i).totalDegree≤D:=by
    intro i
    cases i using Fin.addCases with
    | left i=>simpa [F] using hPd i
    | right i=>
      simp only [F,Fin.addCases_right,Q]
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · exact (realLinearForm_degree _).trans hD
      · simp
  have hST:systemZeros F=T:=by
    ext x
    change (∀ i:Fin (m+k),MvPolynomial.eval x (F i)=0) ↔ x∈V∧complexMatrixProjection M x=realEmbed y
    constructor
    · intro h
      have hVx:x∈V:=by
        rw [hV.1]
        change x∈{x:ComplexCoords n|∀ p∈(vanishingIdeal V:Set (CoordRing n)),MvPolynomial.eval x p=0}
        rw [hPe]
        intro i
        simpa [F] using h (Fin.castAdd k i)
      refine ⟨hVx,?_⟩
      funext j
      have hj:=h (Fin.natAdd m j)
      simpa [F,Q,realLinearForm_eval,sub_eq_zero,realEmbed,complexMatrixProjection] using hj
    · rintro ⟨hx,hπ⟩ i
      cases i using Fin.addCases with
      | left i=>simpa [F] using hP i x hx
      | right j=>
        have hj:=congrFun hπ j
        simpa [F,Q,realLinearForm_eval,sub_eq_zero,realEmbed,complexMatrixProjection] using hj
  have hTf:T.Finite:=(hfib _).1
  have hB:=actual_finite_system_bound n (m+k) D hD F hF (hST.symm ▸ hTf)
  rw [hST] at hB
  refine ⟨M,y,hgate,?_⟩
  rw [actual_projective_section_affine_eq hV.1 M hcenter]
  exact ⟨hTf.image _,by rw [Set.ncard_image_of_injective T (affine_projective_embedding_inj n)];exact hB⟩

theorem actual_irred_has_projective_degree {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ B:ℕ,ProjectiveDegreeLE V d B := by
  obtain ⟨B,hB⟩:=actual_affine_normalization_gen_bound hV hd
  obtain ⟨H,hH,h⟩:=actual_generic_projective_threshold (d:=d) V (B+1)
  refine ⟨B,H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hy,hf,hb⟩:=hB H hH
    have hbad:=h (sectionParameters (affineSectionParameters M (realEmbed y))) hy
    rw [sectionMatrix_parameters] at hbad
    exact (((finite_ncard_le_iff_no_many (projectiveSection V (affineSectionParameters M (realEmbed y))) B).mp ⟨hf,hb⟩) hbad).elim
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mpr hnone

theorem actual_generic_no_infinity {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        ∀ z∈projectiveSection V C,z 0≠0 := by
  let s:=projectiveSectionLocus (d:=d) V ∩ PrimeSpectrum.zeroLocus
    ({MvPolynomial.X (Sum.inl (0:Fin (n+1)))}:Set (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ))
  have hs:IsConstructible s:=(projectiveSectionLocus_constructible V).inter (mvPolynomial_spec_zeroLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔ ∃ z∈projectiveSection V (sectionMatrix y),z 0=0:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s from rfl,
      rightParameterHom_complex_image s hs]
    apply exists_congr
    intro z
    change coordEvalSpec (Sum.elim z y)∈s ↔ _
    unfold s
    rw [mem_inter_iff,projectiveSectionLocus_eval,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    simp
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,fun C hC z hz hz0=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hG,hcenter,hf⟩:=actual_good_center_normalization_with_gate hV hd hH
    have hbad:coordEvalSpec (sectionParameters (affineSectionParameters M (realEmbed y)))∈t:=h _ hG
    obtain ⟨w,hw,hw0⟩:=(he _).mp hbad
    rw [sectionMatrix_parameters,actual_projective_section_affine_eq hV.1 M hcenter] at hw
    obtain ⟨x,hx,rfl⟩:=hw
    exact one_ne_zero hw0
  · apply h _ hC
    exact (he _).mpr ⟨z,by simpa only [sectionMatrix_parameters] using hz,hz0⟩

theorem projective_section_affine_eq_of_no_infty {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (C:Fin d → ComplexCoords (n+1)) (h0:∀ z∈projectiveSection V C,z 0≠0):
    projectiveSection V C=(fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' affineComplexSection V C := by
  apply le_antisymm _ (affineComplexSection_embedding V C)
  intro z hz
  have hz1:z 0=1:=by
    obtain ⟨i,hi,hiz⟩:=hz.1.1
    have hi0:i=0:=by
      by_cases he:i=0
      · exact he
      · exact (h0 z hz (hiz 0 (Fin.pos_iff_ne_zero.mpr he))).elim
    rwa [hi0] at hi
  have he:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←hz1];exact (Fin.cons_self_tail z).symm
  have hCone:ProjectiveConePred V (Fin.cons (1:ℂ) (Fin.tail z)):=he ▸ hz.1.2
  refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp hCone,?_⟩,he.symm⟩
  intro i
  have h:=hz.2 i
  rw [he,Fin.sum_univ_succ] at h
  simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using h

theorem actual_affine_sections_avoid_lowdim {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (hd:complexDimension V<(d:WithBot ℕ∞)):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        affineComplexSection V C=∅ := by
  let s:=projectiveSectionLocus (d:=d) V ∩ PrimeSpectrum.zeroLocus
    ({MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1}:Set (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ))
  have hs:IsConstructible s:=(projectiveSectionLocus_constructible V).inter (mvPolynomial_spec_zeroLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔ (affineComplexSection V (sectionMatrix y)).Nonempty:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s from rfl,
      rightParameterHom_complex_image s hs]
    constructor
    · rintro ⟨z,hz⟩
      have hsec: z∈projectiveSection V (sectionMatrix y):=(projectiveSectionLocus_eval _ _ _).mp hz.1
      have h0:z 0=1:=by
        have H:= ((PrimeSpectrum.mem_zeroLocus _ _).mp hz.2) (Set.mem_singleton _)
        change MvPolynomial.eval (Sum.elim z y) (MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1)=0 at H
        simpa [sub_eq_zero] using H
      have hEq:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←h0];exact (Fin.cons_self_tail z).symm
      refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp (hEq ▸ hsec.1.2),?_⟩⟩
      intro j
      have h:=hsec.2 j
      rw [hEq,Fin.sum_univ_succ] at h
      simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using h
    · rintro ⟨x,hx⟩
      refine ⟨Fin.cons (1:ℂ) x,⟨(projectiveSectionLocus_eval _ _ _).mpr
        (affineComplexSection_embedding V _ ⟨x,hx,rfl⟩),?_⟩⟩
      rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
      change MvPolynomial.eval (Sum.elim (Fin.cons (1:ℂ) x) y) (MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1)=0
      simp
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y0,hy0⟩:=real_generic_section_exists hH
    obtain ⟨F,hF,hFval⟩:=actual_image_polynomial_of_dim_lt hV hd (complexMatrixProjection M)
    let U:Set (RealCoords d):={y|MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0}
    have hU:IsOpen U:=section_coeff_y_open H M
    obtain ⟨y,hy,hyF⟩:∃ y∈U,MvPolynomial.eval (realEmbed y) F≠0:=by
      by_cases Hgood:∃ y∈U,MvPolynomial.eval (realEmbed y) F≠0
      · exact Hgood
      · push_neg at Hgood
        exact (hF (complexPoly_zero_of_real_open F U hU ⟨y0,hy0⟩ Hgood)).elim
    obtain ⟨z,hz⟩:=(he _).mp (h (sectionParameters (affineSectionParameters M (realEmbed y))) hy)
    rw [sectionMatrix_parameters] at hz
    have hyz:complexMatrixProjection M z=realEmbed y:=by
      funext i
      have H:=hz.2 i
      change -(y i:ℂ)+(∑ j:Fin n,(M i j:ℂ)*z j)=0 at H
      change (∑ j:Fin n,(M i j:ℂ)*z j)=(y i:ℂ)
      linear_combination H
    exact (hyF (hyz ▸ hFval z hz.1)).elim
  · apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    apply h (sectionParameters C) hC
    exact (he _).mpr (by simpa only [sectionMatrix_parameters] using hne)

theorem actual_generic_projective_count_positive {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ (b:ℕ) (G:CoordRing (d*(n+1))),1≤b∧G≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) G≠0 →
        (projectiveSection V C).Finite∧(projectiveSection V C).ncard=b := by
  obtain ⟨B,hB⟩:=actual_irred_has_projective_degree hV hd
  obtain ⟨b,G,hb,hG,hcount⟩:=actual_generic_projective_count hB
  obtain ⟨M,y,hgate,hcenter,hfib⟩:=actual_good_center_normalization_with_gate hV hd hG
  have H:=hcount (affineSectionParameters M (realEmbed y)) hgate
  have he:=actual_projective_section_affine_eq hV.1 M hcenter (realEmbed y)
  have hne:(projectiveSection V (affineSectionParameters M (realEmbed y))).Nonempty:=by rw [he];exact (hfib _).2.image _
  have hpos:0<b:=H.2 ▸ hne.ncard_pos H.1
  exact ⟨b,G,Nat.succ_le_of_lt hpos,hG,hcount⟩

def affineRowPoly {n:ℕ} (C:ComplexCoords (n+1)):CoordRing n:=
  MvPolynomial.C (C 0)+∑ j:Fin n,MvPolynomial.C (C j.succ)*MvPolynomial.X j

theorem affineRowPoly_eval {n:ℕ} (C:ComplexCoords (n+1)) (x:ComplexCoords n):
    MvPolynomial.eval x (affineRowPoly C)=C 0+∑ j:Fin n,C j.succ*x j:=by
  simp [affineRowPoly,map_sum]

theorem finite_pairwise_union_ncard {ι α:Type*} [Fintype ι] (S:ι → Set α)
    (hS:∀ i,(S i).Finite) (hpair:Pairwise (fun i j=>Disjoint (S i) (S j))):
    (⋃ i,S i).Finite∧(⋃ i,S i).ncard=∑ i,(S i).ncard := by
  classical
  let F:ι → Finset α:=fun i=>(hS i).toFinset
  let U:=Finset.univ.biUnion F
  have he:↑U=(⋃ i,S i):=by
    ext z
    simp [U,F,Set.Finite.mem_toFinset]
  have hf:(⋃ i,S i).Finite:=he ▸ U.finite_toSet
  refine ⟨hf,?_⟩
  have hc:U.card=∑ i,(F i).card:=by
    apply Finset.card_biUnion
    intro i hi j hj hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.mp (hpair hij) ((hS i).mem_toFinset.mp hz) ((hS j).mem_toFinset.mp hz')
  rw [←he,Set.ncard_coe_Finset,hc]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Set.ncard_eq_toFinset_card (S i) (hS i)).symm

theorem actual_linear_cut_degree_sum {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V)
    (a:ComplexCoords (n+1)) (ha:affineRowPoly a∉vanishingIdeal V):
    ProjectiveVarietyBudget k B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  obtain ⟨m,W,hW,hWi⟩:=actual_arbitrary_cut_pure_cover hV.1 hV.2.1 (affineRowPoly a) ha
  choose b G hb hG hcount using fun i=>actual_generic_projective_count_positive (hWi i).1 (hWi i).2.1
  choose E hE hInf using fun i=>actual_generic_no_infinity (hWi i).1 (hWi i).2.1
  have hPairs:∀ p:Fin m×Fin m,∃ H:CoordRing (k*(n+1)),H≠0∧
      ∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        (p.1≠p.2 → affineComplexSection (W p.1∩W p.2) C=∅):=by
    intro p
    by_cases h:p.1=p.2
    · exact ⟨1,one_ne_zero,fun _ _ H=>(H h).elim⟩
    · have hAlg:=inter_algebraic (hWi p.1).1.1 (hWi p.2).1.1
      have hlt:=proper_dimension_drop (hWi p.1).1 hAlg
        ⟨inter_subset_left,fun H=>(hWi p.1).2.2 p.2 h (H.trans inter_subset_right)⟩
      rw [(hWi p.1).2.1] at hlt
      obtain ⟨H,hH,havoid⟩:=actual_affine_sections_avoid_lowdim hAlg (dim_lt_nat_of_add_one_le hlt)
      exact ⟨H,hH,fun C hC _=>havoid C hC⟩
  choose H hH hAvoid using hPairs
  let P:CoordRing (k*(n+1)):=(∏ i,G i)*(∏ i,E i)*(∏ p:Fin m×Fin m,H p)
  have hP:P≠0:=mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>hG i)) (Finset.prod_ne_zero_iff.mpr (fun i _=>hE i)))
    (Finset.prod_ne_zero_iff.mpr (fun p _=>hH p))
  obtain ⟨M,y,hgate⟩:=real_generic_section_exists hP
  let C:=affineSectionParameters M (realEmbed y)
  change MvPolynomial.eval (sectionParameters C) P≠0 at hgate
  unfold P at hgate
  simp only [map_mul,map_prod] at hgate
  have hGC:∀ i,MvPolynomial.eval (sectionParameters C) (G i)≠0:=fun i=>
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hgate)) i (Finset.mem_univ i)
  have hEC:∀ i,MvPolynomial.eval (sectionParameters C) (E i)≠0:=fun i=>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hgate)) i (Finset.mem_univ i)
  have hHC:∀ p:Fin m×Fin m,MvPolynomial.eval (sectionParameters C) (H p)≠0:=fun p=>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hgate) p (Finset.mem_univ p)
  let T:=fun i=>affineComplexSection (W i) C
  have hT:∀ i,(T i).Finite∧(T i).ncard=b i := by
    intro i
    have h:=hcount i C (hGC i)
    rw [projective_section_affine_eq_of_no_infty (hWi i).1.1 C (hInf i C (hEC i))] at h
    exact ⟨h.1.of_finite_image (affine_projective_embedding_inj n).injOn,
      (Set.ncard_image_of_injective (T i) (affine_projective_embedding_inj n)) ▸ h.2⟩
  have hpair:Pairwise (fun i j=>Disjoint (T i) (T j)):=by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hx'
    have hh:=hAvoid (i,j) C (hHC (i,j)) hij
    have hm:x∈affineComplexSection (W i∩W j) C:=⟨⟨hx.1,hx'.1⟩,hx.2⟩
    rw [hh] at hm
    exact hm
  have hUnion:=finite_pairwise_union_ncard T (fun i=>(hT i).1) hpair
  have he:affineComplexSection V (Fin.cons a C)=⋃ i,T i:=by
    ext x
    constructor
    · intro hx
      have hF:MvPolynomial.eval x (affineRowPoly a)=0:=by
        rw [affineRowPoly_eval]
        exact hx.2 0
      have hxW:x∈V∩{z|MvPolynomial.eval z (affineRowPoly a)=0}:=⟨hx.1,hF⟩
      rw [hW] at hxW
      obtain ⟨i,hi⟩:=mem_iUnion.mp hxW
      exact mem_iUnion.mpr ⟨i,hi,fun j=>hx.2 j.succ⟩
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hw:x∈V∩{z|MvPolynomial.eval z (affineRowPoly a)=0}:=hW.symm ▸ mem_iUnion.mpr ⟨i,hi.1⟩
      refine ⟨hw.1,?_⟩
      intro j
      cases j using Fin.cases with
      | zero=>exact (affineRowPoly_eval a x).symm ▸ hw.2
      | succ j=>exact hi.2 j
  have hs:=actual_special_affine_section_le hV.1 hV.2.1 hV.2.2.2 (Fin.cons a C) (he.symm ▸ hUnion.1)
  rw [he,hUnion.2] at hs
  have hsum:(∑ i,b i)≤B:=by simpa only [(hT _).2] using hs
  refine ⟨m,W,fun _=>k,b,hW,fun i=>⟨le_rfl,(hWi i).1,(hWi i).2.1,hb i,?_⟩,hsum⟩
  exact ⟨G i,hG i,fun C hC=>⟨(hcount i C hC).1,le_of_eq (hcount i C hC).2⟩⟩

end
end R163.Actual
