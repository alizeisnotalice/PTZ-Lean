import R163.ActualExactProjectiveProjection
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Direct generic projective degree upper bound two for an actual
quadric. A complementary section is parameterized by the two free
homogeneous coordinates using the adjugate of a generically nonsingular
minor. One nonzero polynomial gate excludes the point at infinity in
this parameterization and ensures a nonzero quadratic in the ratio. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Matrix
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def sectionMinor {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Matrix (Fin n) (Fin n) R :=
  fun i j=>C i j.succ.succ

def sectionFreeFirst {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Fin n → R:=fun i=>C i 0

def sectionFreeSecond {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Fin n → R:=fun i=>C i (Fin.succ 0)

def sectionKernelVector {R:Type*} [CommRing R] {n:ℕ}
    (C:Fin n → Fin (n+2) → R) (s t:R):Fin (n+2) → R :=
  Fin.cons ((sectionMinor C).det*s)
    (Fin.cons ((sectionMinor C).det*t)
      (-((sectionMinor C).adjugate *ᵥ (s • sectionFreeFirst C+t • sectionFreeSecond C))))

theorem sectionKernelVector_linear {n:ℕ} (C:Fin n → ComplexCoords (n+2)) (s t:ℂ):
    sectionKernelVector C s t=s • sectionKernelVector C 1 0+t • sectionKernelVector C 0 1 := by
  funext i
  cases i using Fin.cases with
  | zero=>simp [sectionKernelVector,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_comm]
  | succ i=>
    cases i using Fin.cases with
    | zero=>simp [sectionKernelVector,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_comm]
    | succ i=>
      simp only [sectionKernelVector,Fin.cons_succ,one_smul,zero_smul,add_zero,zero_add,
        Matrix.mulVec_add,Matrix.mulVec_smul,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring

theorem actual_section_kernel_relation {n:ℕ} (C:Fin n → ComplexCoords (n+2))
    (z:ComplexCoords (n+2)) (hz:∀ i:Fin n,∑ j:Fin (n+2),C i j*z j=0):
    (sectionMinor C).det • z=sectionKernelVector C (z 0) (z (Fin.succ 0)) := by
  let A:=sectionMinor C
  let w:ComplexCoords n:=fun i=>z i.succ.succ
  have hw:A *ᵥ w=-(z 0 • sectionFreeFirst C+z (Fin.succ 0) • sectionFreeSecond C):=by
    funext i
    have H:=hz i
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at H
    change ∑ j:Fin n,C i j.succ.succ*z j.succ.succ=-(z 0*C i 0+z (Fin.succ 0)*C i (Fin.succ 0))
    linear_combination H
  have he:A.adjugate *ᵥ (A *ᵥ w)= A.det • w:=by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_one_eq_diagonal]
    simp
  rw [hw] at he
  have he' : -(A.adjugate *ᵥ (z 0 • sectionFreeFirst C+z (Fin.succ 0) • sectionFreeSecond C))=A.det • w:=by
    rwa [Matrix.mulVec_neg] at he
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact (congrFun he' i).symm

def actualQuadForm {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):ℂ :=
  ∑ i:Fin n,∑ j:Fin n,Q i j*z i*z j

def actualQuadPoly {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):CoordRing n :=
  ∑ i:Fin n,∑ j:Fin n,MvPolynomial.C (Q i j)*MvPolynomial.X i*MvPolynomial.X j

theorem actualQuadPoly_eval {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):
    MvPolynomial.eval z (actualQuadPoly Q)=actualQuadForm Q z:=by
  simp [actualQuadForm,actualQuadPoly]

theorem actualQuadPoly_homogeneous {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):
    (actualQuadPoly Q).IsHomogeneous 2 := by
  unfold actualQuadPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact ((MvPolynomial.isHomogeneous_C (Fin n) (Q i j)).mul (MvPolynomial.isHomogeneous_X ℂ i)).mul (MvPolynomial.isHomogeneous_X ℂ j)

theorem actualQuadPoly_degree {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):
    (actualQuadPoly Q).totalDegree≤2:=by
  unfold actualQuadPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  have H: (MvPolynomial.C (Q i j)*MvPolynomial.X i).totalDegree≤1:=by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  omega

theorem actualQuadForm_smul {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (a:ℂ) (z:ComplexCoords n):
    actualQuadForm Q (a • z)=a^2*actualQuadForm Q z:=by
  unfold actualQuadForm
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;ring

theorem actualQuadForm_parallelogram {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (u v:ComplexCoords n):
    actualQuadForm Q (u+v)+actualQuadForm Q (u-v)-2*actualQuadForm Q u=2*actualQuadForm Q v:=by
  unfold actualQuadForm
  simp only [Pi.add_apply,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;ring

/-- The actual projective section has at most two points whenever the
determinant and the quadratic on the second kernel vector are nonzero. -/
theorem actual_projective_quad_section {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0) (C:Fin n → ComplexCoords (n+2))
    (hdet:(sectionMinor C).det≠0) (hv:actualQuadForm Q (sectionKernelVector C 0 1)≠0):
    (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤2 := by
  let S:=projectiveSection V C
  let a:=sectionKernelVector C 1 0
  let b:=sectionKernelVector C 0 1
  let d:ℂ:=(sectionMinor C).det
  have hd:d≠0:=hdet
  let P:=linePoly a b (actualQuadPoly Q)
  have hP:P≠0:=by
    intro he
    have h (t:ℂ):actualQuadForm Q (a+t • b)=0:=by
      have H:=congrArg (Polynomial.eval t) he
      rwa [Polynomial.eval_zero,show P=linePoly a b (actualQuadPoly Q) from rfl,linePoly_eval,actualQuadPoly_eval] at H
    have h0:actualQuadForm Q a=0:=by simpa using h 0
    have h1:actualQuadForm Q (a+b)=0:=by simpa using h 1
    have hm1:actualQuadForm Q (a-b)=0:=by simpa [sub_eq_add_neg] using h (-1)
    have H:=actualQuadForm_parallelogram Q a b
    rw [h0,h1,hm1] at H
    apply hv
    change actualQuadForm Q b=0
    linear_combination -H/2
  have hfor (z:ComplexCoords (n+2)) (hz:z∈S):
      d • z=z 0 • a+z (Fin.succ 0) • b ∧ actualQuadForm Q z=0 := by
    have h1:=actual_section_kernel_relation C z hz.2
    rw [sectionKernelVector_linear] at h1
    refine ⟨h1,?_⟩
    rw [←actualQuadPoly_eval]
    exact hz.1.2 2 (actualQuadPoly Q) (actualQuadPoly_homogeneous Q) (fun x hx=>by rw [actualQuadPoly_eval];exact hV x hx)
  have hfirst : ∀ (z:ComplexCoords (n+2)), z∈S → ¬ (z (0:Fin (n+2)) = (0:ℂ)) := by
    intro z hz
    by_contra! hz0
    have H := (hfor z hz).1
    have hQ := (hfor z hz).2
    rw [hz0,zero_smul,zero_add] at H
    have hv0 : z (Fin.succ 0)=0 := by
      have h:=congrArg (actualQuadForm Q) H
      rw [actualQuadForm_smul,actualQuadForm_smul,hQ,mul_zero] at h
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right hv)
    have hz' : d • z=0 := by rw [hv0,zero_smul] at H; exact H
    exact (normalized_projective_nonzero hz.1.1) ((smul_eq_zero.mp hz').resolve_left hd)
  let f := fun z:ComplexCoords (n+2)=>z (Fin.succ 0)/z 0
  have hratio (z:ComplexCoords (n+2)) (hz:z∈S):
      d • z=z 0 • (a+f z • b):=by
    rw [(hfor z hz).1,smul_add,smul_smul]
    congr 1
    have h0:=hfirst z hz
    simp [f,div_eq_mul_inv,h0,mul_assoc,mul_comm,mul_left_comm]
  have hf: Set.InjOn f S := by
    intro x hx y hy he
    have hx0:=hfirst x hx
    have hy0:=hfirst y hy
    have Hx:=hratio x hx
    have Hy:=hratio y hy
    rw [←he] at Hy
    have Hx' : x=(x 0/d) • (a+f x • b):=by
      have H:=congrArg (fun w:ComplexCoords (n+2)=>d⁻¹ • w) Hx
      simp only [smul_smul,inv_mul_cancel₀ hd,one_smul] at H
      simpa [div_eq_mul_inv,mul_comm] using H
    have Hy' : y=(y 0/d) • (a+f x • b):=by
      have H:=congrArg (fun w:ComplexCoords (n+2)=>d⁻¹ • w) Hy
      simp only [smul_smul,inv_mul_cancel₀ hd,one_smul] at H
      simpa [div_eq_mul_inv,mul_comm] using H
    apply normalized_projective_unique hx.1.1 hy.1.1 (div_ne_zero hy0 hx0)
    calc
      y=(y 0/d) • (a+f x • b):=Hy'
      _=((y 0/x 0)*(x 0/d)) • (a+f x • b):=by
        congr 1
        field_simp
      _=(y 0/x 0) • ((x 0/d) • (a+f x • b)):=by rw [smul_smul]
      _=(y 0/x 0) • x:=congrArg (fun w:ComplexCoords (n+2)=>(y 0/x 0) • w) Hx'.symm
  have hs:f '' S⊆{t | P.IsRoot t}:=by
    rintro t ⟨z,hz,rfl⟩
    change P.eval (f z)=0
    rw [show P=linePoly a b (actualQuadPoly Q) from rfl,linePoly_eval,actualQuadPoly_eval]
    have H:=congrArg (actualQuadForm Q) (hratio z hz)
    rw [actualQuadForm_smul,actualQuadForm_smul,(hfor z hz).2,mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ (hfirst z hz))
  have hfin:=Polynomial.finite_setOf_isRoot hP
  have hSf:S.Finite:=(hfin.subset hs).of_finite_image hf
  refine ⟨hSf,?_⟩
  rw [←Set.ncard_image_of_injOn hf]
  exact (Set.ncard_le_ncard hs hfin).trans ((polynomial_root_ncard_le hP).trans ((linePoly_degree_le a b _).trans (actualQuadPoly_degree Q)))

theorem sectionKernelVector_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S)
    {n:ℕ} (C:Fin n → Fin (n+2) → R) (s t:R):
    (fun j=>f (sectionKernelVector C s t j))=
      sectionKernelVector (fun i j=>f (C i j)) (f s) (f t) := by
  have hA:f.mapMatrix (sectionMinor C)=sectionMinor (fun i j=>f (C i j)):=rfl
  have hdet:=f.map_det (sectionMinor C)
  rw [hA] at hdet
  have hadj:=f.map_adjugate (sectionMinor C)
  rw [hA] at hadj
  funext j
  cases j using Fin.cases with
  | zero=>simp only [sectionKernelVector,Fin.cons_zero,map_mul,hdet]
  | succ j=>
    cases j using Fin.cases with
    | zero=>simp only [sectionKernelVector,Fin.cons_succ,Fin.cons_zero,map_mul,hdet]
    | succ j=>
      simp only [sectionKernelVector,Fin.cons_succ,Pi.neg_apply,map_neg,Matrix.mulVec,dotProduct,
        map_sum,map_mul,Pi.add_apply,map_add,Pi.smul_apply,smul_eq_mul,sectionFreeFirst,sectionFreeSecond]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [show f ((sectionMinor C).adjugate j i)=(sectionMinor (fun i j=>f (C i j))).adjugate j i from
        congrFun (congrFun hadj j) i]

def symbolicSection (n:ℕ):Fin n → Fin (n+2) → CoordRing (n*(n+2)) :=
  fun i j=>MvPolynomial.X (finProdFinEquiv (i,j))

theorem symbolicSection_eval {n:ℕ} (C:Fin n → ComplexCoords (n+2)) (i:Fin n) (j:Fin (n+2)):
    MvPolynomial.eval (sectionParameters C) (symbolicSection n i j)=C i j:=by
  simp [symbolicSection,sectionParameters]

def quadraticSectionGate {n:ℕ} (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ):CoordRing (n*(n+2)) :=
  let P:=symbolicSection n
  let b:=sectionKernelVector P 0 1
  (sectionMinor P).det*(∑ i:Fin (n+2),∑ j:Fin (n+2),MvPolynomial.C (Q i j)*b i*b j)

theorem quadraticSectionGate_eval {n:ℕ} (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (C:Fin n → ComplexCoords (n+2)):
    MvPolynomial.eval (sectionParameters C) (quadraticSectionGate Q)=
      (sectionMinor C).det*actualQuadForm Q (sectionKernelVector C 0 1) := by
  let f:=MvPolynomial.eval (sectionParameters C)
  have hA:f.mapMatrix (sectionMinor (symbolicSection n))=sectionMinor C:=by
    ext i j
    exact symbolicSection_eval C i j.succ.succ
  have hdet:=f.map_det (sectionMinor (symbolicSection n))
  rw [hA] at hdet
  have hK:=sectionKernelVector_map f (symbolicSection n) 0 1
  simp only [show (fun i j=>f (symbolicSection n i j)) = C from by funext i j;exact symbolicSection_eval C i j,map_zero,map_one] at hK
  unfold quadraticSectionGate actualQuadForm
  change f ((sectionMinor (symbolicSection n)).det*(∑ i:Fin (n+2),∑ j:Fin (n+2),
    MvPolynomial.C (Q i j)*sectionKernelVector (symbolicSection n) 0 1 i*sectionKernelVector (symbolicSection n) 0 1 j))=_
  simp only [map_mul,map_sum,hdet]
  simp only [f,MvPolynomial.eval_C,congrFun hK]

theorem projective_degree_quadric_le_two {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0)
    (hex:∃ C:Fin n → ComplexCoords (n+2),(sectionMinor C).det≠0∧
       actualQuadForm Q (sectionKernelVector C 0 1)≠0):
    ProjectiveDegreeLE V n 2 := by
  refine ⟨quadraticSectionGate Q,?_,?_⟩
  · obtain ⟨C,hdet,hv⟩:=hex
    intro he
    have H:=quadraticSectionGate_eval Q C
    rw [he,map_zero] at H
    exact mul_ne_zero hdet hv H.symm
  · intro C hC
    rw [quadraticSectionGate_eval] at hC
    exact actual_projective_quad_section Q hV C (left_ne_zero_of_mul hC) (right_ne_zero_of_mul hC)

/-- The simple free-coordinate witness works whenever the second
homogeneous diagonal coefficient is nonzero. -/
theorem projective_degree_quadric_le_two_diag {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0)
    (hq:Q (Fin.succ 0) (Fin.succ 0)≠0):
    ProjectiveDegreeLE V n 2 := by
  apply projective_degree_quadric_le_two Q hV
  let C:Fin n → ComplexCoords (n+2):=fun i=>Fin.cons 0 (Fin.cons 0 (fun j:Fin n=>if i=j then 1 else 0))
  have hA:sectionMinor C=1:=by ext i j; rfl
  have hb:sectionKernelVector C 0 1=Pi.single (Fin.succ (0:Fin (n+1))) 1:=by
    have h0:sectionFreeFirst C=0:=rfl
    have h1:sectionFreeSecond C=0:=rfl
    funext j
    cases j using Fin.cases with
    | zero=>simp [sectionKernelVector,hA,Pi.single_apply]
    | succ j=>
      cases j using Fin.cases with
      | zero=>simp [sectionKernelVector,hA,Pi.single_apply]
      | succ j=>
        have hne:j.succ.succ≠(Fin.succ (0:Fin (n+1))):=by
          intro h
          have H:=congrArg Fin.val h
          simp at H
        have hne1:j.succ.succ≠(1:Fin (n+2)):=hne
        simp [sectionKernelVector,hA,h0,h1,Pi.single_apply,hne1]
  refine ⟨C,by rw [hA,Matrix.det_one];exact one_ne_zero,?_⟩
  rw [hb]
  simpa [actualQuadForm,Pi.single_apply,mul_ite,ite_mul] using hq


theorem actualQuadForm_diagonal {n:ℕ} (d:Fin n → ℂ) (z:ComplexCoords n):
    actualQuadForm (Matrix.diagonal d) z=∑ i:Fin n,d i*(z i)^2 := by
  unfold actualQuadForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pow_two,mul_assoc]
  · intro j _ hj
    simp [Matrix.diagonal_apply,Ne.symm hj]
  · simp

theorem actualQuadForm_add {n:ℕ} (Q R:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):
    actualQuadForm (Q+R) z=actualQuadForm Q z+actualQuadForm R z:=by
  unfold actualQuadForm
  simp [add_mul,Finset.sum_add_distrib]

theorem actualQuadForm_single {n:ℕ} (i j:Fin n) (z:ComplexCoords n):
    actualQuadForm (fun u v=>if u=i then (if v=j then 1 else 0) else 0) z=z i*z j:=by
  unfold actualQuadForm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb;simp [hb]
    · simp
  · intro a _ ha;simp [ha]
  · simp

/-- Actual affine complex unit sphere. -/
def complexUnitSphere (n:ℕ):Set (ComplexCoords n):={z | ∑ i:Fin n,(z i)^2=1}

theorem unitSphere_projective_degree_le_two (n:ℕ):
    ProjectiveDegreeLE (complexUnitSphere (n+1)) n 2 := by
  let d:Fin (n+2) → ℂ:=Fin.cons (-1) (fun _:Fin (n+1)=>1)
  let Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ:=Matrix.diagonal d
  apply projective_degree_quadric_le_two_diag Q
  · intro x hx
    rw [show Q=Matrix.diagonal d from rfl,actualQuadForm_diagonal,Fin.sum_univ_succ]
    change (∑ i:Fin (n+1),(x i)^2)=1 at hx
    simp [d,hx]
  · simp [Q,d]

/-- Actual complex elliptic paraboloid (last affine coordinate is the
sum of squares of the previous coordinates). -/
def complexEllipticParaboloid (n:ℕ):Set (ComplexCoords (n+1)):=
  {z | z (Fin.last n)=∑ i:Fin n,(z i.castSucc)^2}

def paraboloidHomogeneousDiag (n:ℕ):Fin (n+2) → ℂ:=
  Fin.cons 0 (fun i:Fin (n+1)=>if i=Fin.last n then 0 else -1)

def paraboloidHomogeneousMatrix (n:ℕ):Matrix (Fin (n+2)) (Fin (n+2)) ℂ:=
  Matrix.diagonal (paraboloidHomogeneousDiag n)+(show Matrix (Fin (n+2)) (Fin (n+2)) ℂ from fun u v=>if u=0 then (if v=Fin.last (n+1) then 1 else 0) else 0)

theorem paraboloidHomogeneous_eval (n:ℕ) (x:ComplexCoords (n+1)):
    actualQuadForm (paraboloidHomogeneousMatrix n) (Fin.cons 1 x)=
      x (Fin.last n)-∑ i:Fin n,(x i.castSucc)^2 := by
  rw [paraboloidHomogeneousMatrix,actualQuadForm_add,actualQuadForm_diagonal,
    actualQuadForm_single,Fin.sum_univ_succ]
  simp only [paraboloidHomogeneousDiag,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,
    ←Fin.succ_last,one_mul]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]

theorem ellipticParaboloid_projective_degree_le_two (n:ℕ) (hn:1≤n):
    ProjectiveDegreeLE (complexEllipticParaboloid n) n 2 := by
  apply projective_degree_quadric_le_two_diag (paraboloidHomogeneousMatrix n)
  · intro x hx
    rw [paraboloidHomogeneous_eval,sub_eq_zero]
    exact hx
  · have h0:(0:Fin (n+1))≠Fin.last n:=by
      intro h
      have H:=congrArg Fin.val h
      simp at H
      omega
    simp [paraboloidHomogeneousMatrix,paraboloidHomogeneousDiag,h0]


end
end R163.Actual
