import R163.ActualFullMain

/-! Genuine projective closure via homogeneous vanishing polynomials, with
actual normalized projective points and generic complementary hyperplane
sections. The degree is expressed by cardinality on a nonempty Zariski-open
set of section parameters, not as a bound on arbitrary affine fibers. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

/-- The unique representative whose first nonzero homogeneous coordinate is one. -/
def ProjectiveNormalized {n:ℕ} (x: ComplexCoords (n+1)) : Prop :=
  ∃ i: Fin (n+1), x i=1∧∀ j < i, x j=0

theorem normalized_projective_nonzero {n:ℕ} {x: ComplexCoords (n+1)} (hx: ProjectiveNormalized x):x≠0 := by
  obtain ⟨i,hi,_⟩:=hx
  intro he
  rw [he] at hi
  exact zero_ne_one hi

/-- Every nonzero homogeneous vector has its normalized representative. -/
theorem normalized_projective_exists {n:ℕ} {x:ComplexCoords (n+1)} (hx:x≠0):
    ∃ a:ℂ,a≠0∧ProjectiveNormalized (a • x) := by
  classical
  let S:=Finset.univ.filter (fun i:Fin (n+1)=>x i≠0)
  have hS:S.Nonempty:=by
    by_contra! H
    apply hx
    funext i
    by_contra hi
    exact H ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i:=S.min' hS
  have hi:x i≠0:=(Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨(x i)⁻¹,inv_ne_zero hi,⟨i,?_,?_⟩⟩
  · change (x i)⁻¹*x i=1
    exact inv_mul_cancel₀ hi
  · intro j hj
    have hj0:x j=0:=by
      by_contra hjn
      have hjS:j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjn⟩
      exact (not_le_of_gt hj) (Finset.min'_le S j hjS)
    change (x i)⁻¹*x j=0
    rw [hj0,mul_zero]

/-- Normalized representatives are unique within a scalar equivalence class. -/
theorem normalized_projective_unique {n:ℕ} {x y:ComplexCoords (n+1)}
    (hx:ProjectiveNormalized x) (hy:ProjectiveNormalized y) {a:ℂ} (ha:a≠0) (he:y=a • x):x=y := by
  obtain ⟨i,hi,hiz⟩:=hx
  obtain ⟨j,hj,hjz⟩:=hy
  have hji:i=j:=by
    rcases lt_trichotomy i j with hij|hij|hij
    · have h:=hjz i hij
      rw [he] at h
      change a*x i=0 at h
      rw [hi,mul_one] at h
      exact False.elim (ha h)
    · exact hij
    · have h:=hiz j hij
      rw [he] at hj
      change a*x j=1 at hj
      rw [h,mul_zero] at hj
      exact False.elim (zero_ne_one hj)
  subst j
  have ha1:a=1:=by
    rw [he] at hj
    change a*x i=1 at hj
    rwa [hi,mul_one] at hj
  rw [he,ha1,one_smul]

/-- Genuine projective closure of the affine locus, in the normalized model of projective space. -/
def actualProjectiveClosure {n:ℕ} (V: Set (ComplexCoords n)) : Set (ComplexCoords (n+1)) :=
  {z | ProjectiveNormalized z ∧ ∀ (m:ℕ) (H: CoordRing (n+1)),
    H.IsHomogeneous m  →  (∀ x∈V,MvPolynomial.eval (Fin.cons (α:=fun _=>ℂ) 1 x) H=0) → MvPolynomial.eval z H=0}

def projectiveSection {n d:ℕ} (V: Set (ComplexCoords n)) (C: Fin d → ComplexCoords (n+1)) :
    Set (ComplexCoords (n+1)) :=
  {z∈actualProjectiveClosure V | ∀ i: Fin d,∑ j: Fin (n+1),C i j*z j=0}

def sectionParameters {n d:ℕ} (C: Fin d → ComplexCoords (n+1)) : ComplexCoords (d*(n+1)) :=
  fun u=>C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

/-- Standard geometric degree upper bound: on a nonempty principal
Zariski-open set of coefficient matrices of complementary hyperplanes,
the actual projective section is finite with no more than B distinct
projective points. This is the generic-intersection degree convention. -/
def ProjectiveDegreeLE {n:ℕ} (V: Set (ComplexCoords n)) (d B:ℕ) : Prop :=
  ∃ H: CoordRing (d*(n+1)),H≠0∧
    ∀ C: Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0  → 
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B

def affineSectionParameters {n d:ℕ} (M: Fin d → RealCoords n) (y: ComplexCoords d) :
    Fin d → ComplexCoords (n+1) :=
  fun i=>Fin.cons (α:=fun _=>ℂ) (-y i) (realEmbed (M i))

theorem affine_projective_embedding_inj (n:ℕ):
    Function.Injective (fun x: ComplexCoords n=>Fin.cons (α:=fun _=>ℂ) (1:ℂ) x):=by
  intro x y h
  exact (Fin.cons_inj.mp h).2

theorem affine_embedding_projectiveClosure {n:ℕ} {V: Set (ComplexCoords n)} {x: ComplexCoords n} (hx:x∈V):
    Fin.cons (α:=fun _=>ℂ) (1:ℂ) x∈actualProjectiveClosure V := by
  refine ⟨⟨0,rfl,?_⟩,fun m H hH hzero=>hzero x hx⟩
  intro j hj
  exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)

theorem projective_degree_controls_generic_affine_sections {n d B:ℕ} {V: Set (ComplexCoords n)}
    (H: CoordRing (d*(n+1)))
    (hH:∀ C: Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0  → 
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M: Fin d → RealCoords n) (y: ComplexCoords d)
    (hy: MvPolynomial.eval (sectionParameters (affineSectionParameters M y)) H≠0):
    (V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧
      (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{y}
  let f:=fun x: ComplexCoords n=>Fin.cons (α:=fun _=>ℂ) (1:ℂ) x
  let S:=projectiveSection V (affineSectionParameters M y)
  have hs:f '' T⊆S:=by
    rintro z ⟨x,hx,rfl⟩
    refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
    intro i
    simp only [S,f,affineSectionParameters,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one]
    have H:=congrFun (show complexMatrixProjection M x=y from hx.2) i
    change (∑ j: Fin n,(M i j:ℂ)*x j)=y i at H
    change -y i + (∑ j: Fin n,(M i j:ℂ)*x j)=0
    rw [H];ring
  obtain ⟨hSf,hSc⟩:=hH (affineSectionParameters M y) hy
  have hf:=affine_projective_embedding_inj n
  have hTf: T.Finite:=(hSf.subset hs).of_finite_image hf.injOn
  exact ⟨hTf, (by rw [←Set.ncard_image_of_injective T hf];exact (Set.ncard_le_ncard hs hSf).trans hSc)⟩

theorem section_coeff_matrix_open {n d:ℕ} (H: CoordRing (d*(n+1))) (y: ComplexCoords d):
    IsOpen {M: Fin d → RealCoords n | MvPolynomial.eval (sectionParameters (affineSectionParameters M y)) H≠0} := by
  have hcont: Continuous (fun M: Fin d → RealCoords n=>sectionParameters (affineSectionParameters M y)):=by
    apply continuous_pi
    intro u
    let i: Fin d:=(finProdFinEquiv.symm u).1
    let j: Fin (n+1):=(finProdFinEquiv.symm u).2
    change Continuous (fun M: Fin d → RealCoords n=>Fin.cons (α:=fun _=>ℂ) (-y i) (realEmbed (M i)) j)
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp hcont) continuous_const

theorem section_coeff_y_open {n d:ℕ} (H: CoordRing (d*(n+1))) (M: Fin d → RealCoords n):
    IsOpen {y: RealCoords d | MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0} := by
  have hcont: Continuous (fun y: RealCoords d=>sectionParameters (affineSectionParameters M (realEmbed y))):=by
    apply continuous_pi
    intro u
    let i: Fin d:=(finProdFinEquiv.symm u).1
    let j: Fin (n+1):=(finProdFinEquiv.symm u).2
    change Continuous (fun y: RealCoords d=>Fin.cons (α:=fun _=>ℂ) (-(y i:ℂ)) (realEmbed (M i)) j)
    cases j using Fin.cases with
    | zero => exact (Complex.continuous_ofReal.comp (continuous_apply i)).neg
    | succ j => exact continuous_const
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp hcont) continuous_const

theorem real_generic_section_exists {n d:ℕ} {H: CoordRing (d*(n+1))} (hH: H≠0):
    ∃ (M: Fin d → RealCoords n) (y: RealCoords d),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 := by
  obtain ⟨w,hw⟩:∃ w: RealCoords (d*(n+1)),MvPolynomial.eval (realEmbed w) H≠0:=by
    by_contra! h
    exact hH (complexPoly_eq_zero_of_real_eval H h)
  let M: Fin d → RealCoords n:=fun i j=>w (finProdFinEquiv (i,j.succ))
  let y: RealCoords d:=fun i=> -w (finProdFinEquiv (i,0))
  refine ⟨M,y,?_⟩
  have he:sectionParameters (affineSectionParameters M (realEmbed y))=realEmbed w:=by
    funext u
    obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
    simp only [sectionParameters,Equiv.symm_apply_apply,affineSectionParameters]
    cases j using Fin.cases with
    | zero => simp [y,realEmbed]
    | succ j => rfl
  rwa [he]

end
end R163.Actual
