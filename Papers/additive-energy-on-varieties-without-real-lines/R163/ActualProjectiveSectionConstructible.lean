import R163.ActualConstructibleGate

/-! Actual projective sections form a constructible family. In particular
a uniform cardinal bound on any nonempty real Euclidean open box of
complementary hyperplane coefficients suffices for the original projective
degree bound, with a nonzero complex polynomial gate. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000

theorem mvPolynomial_spec_zeroLocus_constructible {ι:Type*} [Finite ι]
    (S:Set (MvPolynomial ι ℂ)):
    IsConstructible (PrimeSpectrum.zeroLocus S) := by
  have hf:(Ideal.span S).FG:=IsNoetherian.noetherian _
  rw [←PrimeSpectrum.zeroLocus_span,←isConstructible_compl]
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hf).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

def projectiveNormalizedLocus (n:ℕ):Set (PrimeSpectrum (CoordRing (n+1))):=
  ⋃ i:Fin (n+1),PrimeSpectrum.zeroLocus ({MvPolynomial.X i-1} ∪
    {p |∃ j:Fin (n+1), j < i ∧ p=MvPolynomial.X j})

theorem projectiveNormalizedLocus_constructible (n:ℕ):
    IsConstructible (projectiveNormalizedLocus n) := by
  unfold projectiveNormalizedLocus
  exact IsConstructible.iUnion (fun i=>mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveNormalizedLocus_eval {n:ℕ} (z:ComplexCoords (n+1)):
    coordEvalSpec z∈projectiveNormalizedLocus n ↔ ProjectiveNormalized z := by
  unfold projectiveNormalizedLocus ProjectiveNormalized
  simp only [Set.mem_iUnion,PrimeSpectrum.mem_zeroLocus,Set.union_subset_iff,
    Set.singleton_subset_iff,coordEvalSpec_mem,map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero]
  constructor
  · rintro ⟨i,hi,hz⟩
    have hi' : MvPolynomial.eval z (MvPolynomial.X i-1)=0 := hi
    rw [map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero] at hi'
    exact ⟨i,hi',fun j hj=>by
      have H := hz (show MvPolynomial.X j ∈ {p|∃ j:Fin (n+1),j < i ∧ p=MvPolynomial.X j}
        from ⟨j,hj,rfl⟩)
      change MvPolynomial.eval z (MvPolynomial.X j)=0 at H
      simpa using H⟩
  · rintro ⟨i,hi,hz⟩
    refine ⟨i,?_,?_⟩
    · change MvPolynomial.eval z (MvPolynomial.X i-1)=0
      simp [hi]
    · rintro _ ⟨j,hj,rfl⟩
      change MvPolynomial.eval z (MvPolynomial.X j)=0
      simpa using hz j hj

/-- The actual homogeneous equations vanishing on the affine image. -/
def projectiveHomogeneousEquations {n:ℕ} (V:Set (ComplexCoords n)):Set (CoordRing (n+1)):=
  {p|∃ m:ℕ,p.IsHomogeneous m ∧
    ∀ x∈V,MvPolynomial.eval (Fin.cons (α:=fun _=>ℂ) 1 x) p=0}

def projectiveClosureLocus {n:ℕ} (V:Set (ComplexCoords n)):
    Set (PrimeSpectrum (CoordRing (n+1))) :=
  projectiveNormalizedLocus n ∩ PrimeSpectrum.zeroLocus (projectiveHomogeneousEquations V)

theorem projectiveClosureLocus_constructible {n:ℕ} (V:Set (ComplexCoords n)):
    IsConstructible (projectiveClosureLocus V) :=
  (projectiveNormalizedLocus_constructible n).inter (mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveClosureLocus_eval {n:ℕ} (V:Set (ComplexCoords n)) (z:ComplexCoords (n+1)):
    coordEvalSpec z∈projectiveClosureLocus V ↔ z∈actualProjectiveClosure V := by
  unfold projectiveClosureLocus actualProjectiveClosure
  rw [Set.mem_inter_iff,projectiveNormalizedLocus_eval,PrimeSpectrum.mem_zeroLocus]
  constructor
  · rintro ⟨hn,hz⟩
    exact ⟨hn,fun m H hH hzero=>hz ⟨m,hH,hzero⟩⟩
  · rintro ⟨hn,hz⟩
    refine ⟨hn,?_⟩
    intro H hH
    obtain ⟨m,hm,hzero⟩:=hH
    exact hz m H hm hzero

/-- Inverse of the section-parameter vectorization. -/
def sectionMatrix {n d:ℕ} (y:ComplexCoords (d*(n+1))):
    Fin d → ComplexCoords (n+1):=
  fun i j=>y (finProdFinEquiv (i,j))

theorem sectionMatrix_parameters {n d:ℕ} (C:Fin d → ComplexCoords (n+1)):
    sectionMatrix (sectionParameters C)=C := by
  funext i j
  simp [sectionMatrix,sectionParameters]

/-- Polynomial for one hyperplane equation, jointly in the actual witness
and the actual flattened matrix parameters. -/
def sectionEquation {n d:ℕ} (i:Fin d):
    MvPolynomial (Fin (n+1) ⊕ Fin (d*(n+1))) ℂ :=
  ∑ j:Fin (n+1),MvPolynomial.X (Sum.inr (finProdFinEquiv (i,j)))*MvPolynomial.X (Sum.inl j)

theorem sectionEquation_eval {n d:ℕ} (z:ComplexCoords (n+1))
    (y:ComplexCoords (d*(n+1))) (i:Fin d):
    MvPolynomial.eval (Sum.elim z y) (sectionEquation i)=
      ∑ j:Fin (n+1),sectionMatrix y i j*z j := by
  simp [sectionEquation,sectionMatrix,map_sum]

/-- The exact projective section family viewed as a constructible subset of
the spectrum of the joint witness/section-coefficient ring. -/
def projectiveSectionLocus {n d:ℕ} (V:Set (ComplexCoords n)):
    Set (PrimeSpectrum (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ)) :=
  (PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom ⁻¹' projectiveClosureLocus V)
    ∩PrimeSpectrum.zeroLocus (Set.range (sectionEquation (n:=n) (d:=d)))

theorem projectiveSectionLocus_constructible {n d:ℕ} (V:Set (ComplexCoords n)):
    IsConstructible (projectiveSectionLocus (d:=d) V) :=
  (actual_constructible_comap_preimage _ (projectiveClosureLocus_constructible V)).inter
    (mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveSectionLocus_eval {n d:ℕ} (V:Set (ComplexCoords n))
    (z:ComplexCoords (n+1)) (y:ComplexCoords (d*(n+1))):
    coordEvalSpec (Sum.elim z y)∈projectiveSectionLocus (d:=d) V ↔
      z∈projectiveSection V (sectionMatrix y) := by
  unfold projectiveSectionLocus projectiveSection
  rw [Set.mem_inter_iff,Set.mem_preimage,coordEvalSpec_rename]
  have he:(Sum.elim z y)∘Sum.inl=z:=rfl
  rw [he,projectiveClosureLocus_eval,PrimeSpectrum.mem_zeroLocus]
  simp only [Set.range_subset_iff]
  change (z∈actualProjectiveClosure V ∧ ∀ i:Fin d,
    MvPolynomial.eval (Sum.elim z y) (sectionEquation i)=0) ↔
      z∈actualProjectiveClosure V ∧ ∀ i:Fin d,∑ j,sectionMatrix y i j*z j=0
  simp only [sectionEquation_eval]

/-- Exact original generic projective degree gate from a genuine real
Euclidean open patch of sections. It does not assume all affine
projections are uniformly finite; it concerns projective sections of
the actual homogeneous closure and arbitrary complex coefficients
off the proven nonzero polynomial gate. -/
theorem projective_degree_of_real_open_sections {n d B:ℕ} {V:Set (ComplexCoords n)}
    (U:Set (RealCoords (d*(n+1)))) (hU:IsOpen U) (hUn:U.Nonempty)
    (H:∀ y∈U,(projectiveSection V (sectionMatrix (realEmbed y))).Finite∧
      (projectiveSection V (sectionMatrix (realEmbed y))).ncard≤B):
    ProjectiveDegreeLE V d B := by
  let s:=projectiveSectionLocus (d:=d) V
  have hs:=projectiveSectionLocus_constructible (d:=d) V
  have he:∀ y:ComplexCoords (d*(n+1)),
      {z:ComplexCoords (n+1)|coordEvalSpec (Sum.elim z y)∈s}=
      projectiveSection V (sectionMatrix y):=fun y=>Set.ext (fun z=>projectiveSectionLocus_eval V z y)
  obtain ⟨G,hG,hbound⟩:=actual_constructible_generic_fiber_bound s hs B U hU hUn (fun y hy=>by
    rw [he]
    exact H y hy)
  refine ⟨G,hG,fun C hC=>?_⟩
  have h:=hbound (sectionParameters C) hC
  rw [he,sectionMatrix_parameters] at h
  exact h

end
end R163.Actual
