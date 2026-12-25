import R163.ActualEquations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-! Real-coefficient linear Noether normalization: geometric linear
elimination rather than the non-linear substitution used by the bundled
general normalization theorem. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem realCoeffPoly_coeff {n : ℕ} (p : CoordRing n) (m : Fin n →₀ ℕ) :
    MvPolynomial.coeff m (realCoeffPoly p)=(MvPolynomial.coeff m p).re := by
  classical
  unfold realCoeffPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m∈p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hne
      simp [MvPolynomial.coeff_monomial,hne]
    · intro h
      exact False.elim (h hm)
  · have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [hz]
    simp only [Complex.zero_re]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b≠m := fun e=>hm (e ▸ hb)
    simp [MvPolynomial.coeff_monomial,hne]

theorem imagCoeffPoly_coeff {n : ℕ} (p : CoordRing n) (m : Fin n →₀ ℕ) :
    MvPolynomial.coeff m (imagCoeffPoly p)=(MvPolynomial.coeff m p).im := by
  classical
  unfold imagCoeffPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m∈p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hne
      simp [MvPolynomial.coeff_monomial,hne]
    · intro h
      exact False.elim (h hm)
  · have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [hz]
    simp only [Complex.zero_im]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b≠m := fun e=>hm (e ▸ hb)
    simp [MvPolynomial.coeff_monomial,hne]

/-- A complex polynomial cannot vanish identically on the real coordinate
plane. This detects the real direction needed for linear normalization. -/
theorem complexPoly_eq_zero_of_real_eval {n : ℕ} (p : CoordRing n)
    (h : ∀ x : RealCoords n,MvPolynomial.eval (realEmbed x) p=0) : p=0 := by
  have hr : realCoeffPoly p=0 := MvPolynomial.funext (fun x=>by rw [realCoeffPoly_eval,h]; simp)
  have hi : imagCoeffPoly p=0 := MvPolynomial.funext (fun x=>by rw [imagCoeffPoly_eval,h]; simp)
  ext m
  apply Complex.ext
  · rw [←realCoeffPoly_coeff,hr]; simp
  · rw [←imagCoeffPoly_coeff,hi]; simp

theorem topHomogeneous_ne_zero {n : ℕ} {p : CoordRing n} (hp : p≠0) :
    homogeneousComponent p.totalDegree p≠0 := by
  classical
  obtain ⟨m,hm,hdeg⟩ := Finset.exists_max_image p.support
    (fun s : Fin n→₀ ℕ=>s.sum (fun _ e=>e)) (MvPolynomial.support_nonempty.mpr hp)
  have hd : m.degree=p.totalDegree := by
    apply le_antisymm
    · exact le_totalDegree hm
    · exact Finset.sup_le hdeg
  intro h
  have hc := congrArg (MvPolynomial.coeff m) h
  rw [coeff_homogeneousComponent,if_pos hd,MvPolynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

theorem exists_real_linear_direction {n : ℕ} {p : CoordRing n} (hp : p≠0) :
    ∃ c : RealCoords n, (∀ i,c i≠0) ∧
      MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0 := by
  classical
  let q := (∏ i : Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p
  have hq : q≠0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i)) (topHomogeneous_ne_zero hp)
  obtain ⟨c,hc⟩ : ∃ c : RealCoords n,MvPolynomial.eval (realEmbed c) q≠0 := by
    by_contra! h
    exact hq (complexPoly_eq_zero_of_real_eval q h)
  rw [show q=(∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p from rfl,map_mul,map_prod] at hc
  simp only [MvPolynomial.eval_X] at hc
  have hdir : ∀ i, c i≠0 := by
    intro i hi
    have hz : ∏ i : Fin n,realEmbed c i=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi])
    exact hc (by rw [hz,zero_mul])
  exact ⟨c,hdir,right_ne_zero_of_mul hc⟩

def linearSubst {n : ℕ} (c : RealCoords (n+1)) : CoordRing (n+1) →ₐ[ℂ] CoordRing (n+1) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C ((c 0):ℂ)*MvPolynomial.X 0)
    (fun i : Fin n=>MvPolynomial.X i.succ+MvPolynomial.C ((c i.succ):ℂ)*MvPolynomial.X 0))

def linearSubstInv {n : ℕ} (c : RealCoords (n+1)) : CoordRing (n+1) →ₐ[ℂ] CoordRing (n+1) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C (((c 0):ℂ)⁻¹)*MvPolynomial.X 0)
    (fun i : Fin n=>MvPolynomial.X i.succ-MvPolynomial.C (((c i.succ):ℂ)/((c 0):ℂ))*MvPolynomial.X 0))

theorem linearSubst_comp_inv {n : ℕ} {c : RealCoords (n+1)} (hc : c 0≠0) :
    (linearSubst c).comp (linearSubstInv c)=AlgHom.id _ _ := by
  have hc' : ((c 0):ℂ)≠0 := by exact_mod_cast hc
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases
  · simp only [AlgHom.comp_apply,linearSubstInv,MvPolynomial.aeval_X,Fin.cases_zero,
      map_mul,MvPolynomial.aeval_C,linearSubst,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hc',MvPolynomial.C_1,one_mul]
  · simp only [AlgHom.comp_apply,linearSubstInv,MvPolynomial.aeval_X,Fin.cases_succ,
      map_sub,map_mul,MvPolynomial.aeval_C,linearSubst,Fin.cases_zero,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hc']
    ring

theorem linearSubstInv_comp {n : ℕ} {c : RealCoords (n+1)} (hc : c 0≠0) :
    (linearSubstInv c).comp (linearSubst c)=AlgHom.id _ _ := by
  have hc' : ((c 0):ℂ)≠0 := by exact_mod_cast hc
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases
  · simp only [AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_zero,
      map_mul,MvPolynomial.aeval_C,linearSubstInv,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc',MvPolynomial.C_1,one_mul]
  · simp only [AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_succ,
      map_add,map_mul,MvPolynomial.aeval_C,linearSubstInv,Fin.cases_zero,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,div_eq_mul_inv]
    ring

def linearSubstEquiv {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing (n+1) ≃ₐ[ℂ] CoordRing (n+1) :=
  AlgEquiv.ofAlgHom (linearSubst c) (linearSubstInv c) (linearSubst_comp_inv hc) (linearSubstInv_comp hc)

def linearElimHom {n : ℕ} (c : RealCoords (n+1)) :
    CoordRing (n+1) →ₐ[ℂ] Polynomial (CoordRing n) :=
  (MvPolynomial.finSuccEquiv ℂ n).toAlgHom.comp (linearSubst c)

theorem linearElimHom_X_zero {n : ℕ} (c : RealCoords (n+1)) :
    linearElimHom c (MvPolynomial.X 0)=Polynomial.C (MvPolynomial.C ((c 0):ℂ))*Polynomial.X := by
  simp only [linearElimHom,AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_zero,
    map_mul]
  change MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C ((c 0):ℂ))*MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X 0)=_
  rw [MvPolynomial.finSuccEquiv_X_zero]
  rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]
  rfl

theorem linearElimHom_X_succ {n : ℕ} (c : RealCoords (n+1)) (i : Fin n) :
    linearElimHom c (MvPolynomial.X i.succ)=Polynomial.C (MvPolynomial.X i)+
      Polynomial.C (MvPolynomial.C ((c i.succ):ℂ))*Polynomial.X := by
  simp only [linearElimHom,AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_succ,
    map_add,map_mul]
  change MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X i.succ)+MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C ((c i.succ):ℂ))*MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X 0)=_
  rw [MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ]
  rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]
  rfl

theorem linearElim_X_natDegree {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0) (i : Fin (n+1)) :
    (linearElimHom c (MvPolynomial.X i)).natDegree=1 := by
  have hci : (MvPolynomial.C ((c i):ℂ) : CoordRing n)≠0 := by simp [hc i]
  cases i using Fin.cases
  · rw [linearElimHom_X_zero,Polynomial.natDegree_C_mul_X _ hci]
  · rw [linearElimHom_X_succ,Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ hci
    · rw [Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ hci]; omega

theorem linearElim_X_leadingCoeff {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0) (i : Fin (n+1)) :
    (linearElimHom c (MvPolynomial.X i)).leadingCoeff=MvPolynomial.C ((c i):ℂ) := by
  rw [Polynomial.leadingCoeff,linearElim_X_natDegree hc]
  cases i using Fin.cases
  · rw [linearElimHom_X_zero]; simp
  · rw [linearElimHom_X_succ]; simp

theorem linearElim_monomial {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0)
    (m : Fin (n+1)→₀ ℕ) {a : ℂ} (ha : a≠0) :
    (linearElimHom c (MvPolynomial.monomial m a)).natDegree=m.degree ∧
    (linearElimHom c (MvPolynomial.monomial m a)).leadingCoeff=
      MvPolynomial.C (a*∏ i : Fin (n+1),(c i:ℂ)^m i) := by
  have hn : ∀ i : Fin (n+1), linearElimHom c (MvPolynomial.X i)≠0 := by
    intro i h
    have hdeg := linearElim_X_natDegree hc i
    rw [h] at hdeg
    simp at hdeg
  have hC : linearElimHom c (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by simp [linearElimHom,linearSubst]
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,hC]
  constructor
  · rw [Polynomial.natDegree_mul (by simp [ha]) (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hn i))),
      Polynomial.natDegree_C,zero_add,Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (hn i))]
    simp only [Polynomial.natDegree_pow,linearElim_X_natDegree hc,mul_one]
    change (∑ i,m i)=m.sum (fun _ e=>e)
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  · simp only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_prod,
      Polynomial.leadingCoeff_pow,map_mul,map_prod,map_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [linearElim_X_leadingCoeff hc]
  · exact fun _=>pow_zero _

/-- The true coefficient of highest total degree in the linear elimination
polynomial is independent of all remaining coordinates and equals the top
homogeneous form evaluated at the real direction. -/
theorem linearElim_top {n : ℕ} {p : CoordRing (n+1)} {c : RealCoords (n+1)}
    (hc : ∀ i,c i≠0) (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimHom c p).natDegree=p.totalDegree ∧ (linearElimHom c p).leadingCoeff=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)) := by
  classical
  let d := p.totalDegree
  let R := linearElimHom c p
  have he : R=∑ m∈p.support,linearElimHom c (monomial m (MvPolynomial.coeff m p)) := by
    rw [←map_sum,p.support_sum_monomial_coeff]
  have hb : ∀ m∈p.support,(linearElimHom c (monomial m (MvPolynomial.coeff m p))).natDegree≤d := by
    intro m hm
    rw [(linearElim_monomial hc m (mem_support_iff.mp hm)).1]
    exact le_totalDegree hm
  have hR : R.natDegree≤d := by
    rw [he]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ hb
  have hcoeff : R.coeff d=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent d p)) := by
    rw [he,Polynomial.finset_sum_coeff,homogeneousComponent_apply,map_sum,map_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hmdeg : m.degree≤d := le_totalDegree hm
    have hmono := linearElim_monomial hc m (mem_support_iff.mp hm)
    by_cases hed : m.degree=d
    · rw [if_pos hed,←hed,←hmono.1,Polynomial.coeff_natDegree,hmono.2]
      rw [MvPolynomial.eval_monomial,Finsupp.prod_pow]
      rfl
    · rw [if_neg hed]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hmono.1.trans_lt (lt_of_le_of_ne hmdeg hed))]
  have hne : R.coeff d≠0 := by rw [hcoeff]; simp [h,d]
  have hdeg : R.natDegree=d := le_antisymm hR (Polynomial.le_natDegree_of_ne_zero hne)
  refine ⟨hdeg,?_⟩
  rw [Polynomial.leadingCoeff,hdeg,hcoeff]

theorem linearElim_leadingCoeff {n : ℕ} {p : CoordRing (n+1)} {c : RealCoords (n+1)}
    (hc : ∀ i,c i≠0) (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimHom c p).leadingCoeff=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)) := (linearElim_top hc h).2

/-- One elimination step. Its coordinate-polynomial description is the
genuine projection along a real direction with nonzero first coordinate. -/
def linearElimEquiv {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing (n+1) ≃ₐ[ℂ] Polynomial (CoordRing n) :=
  (linearSubstEquiv c hc).trans (MvPolynomial.finSuccEquiv ℂ n)

theorem linearElimEquiv_apply {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) (p : CoordRing (n+1)) :
    linearElimEquiv c hc p=linearElimHom c p := rfl

def linearElimIdeal {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    Ideal (Polynomial (CoordRing n)) := I.map (linearElimEquiv c hc)

def linearElimQuotientEquiv {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    (Polynomial (CoordRing n) ⧸ linearElimIdeal I c hc) ≃ₐ[ℂ] (CoordRing (n+1) ⧸ I) :=
  Ideal.quotientEquivAlg (linearElimIdeal I c hc) I (linearElimEquiv c hc).symm (by
    unfold linearElimIdeal
    symm
    exact Ideal.map_of_equiv (I:=I) (linearElimEquiv c hc).toRingEquiv)

def linearElimBaseHom {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing n →ₐ[CoordRing n] (Polynomial (CoordRing n) ⧸ linearElimIdeal I c hc) :=
  (Ideal.Quotient.mkₐ (CoordRing n) (linearElimIdeal I c hc)).comp
    (Algebra.ofId (CoordRing n) (Polynomial (CoordRing n)))

def linearElimStep {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing n →ₐ[ℂ] (CoordRing (n+1) ⧸ I) :=
  (linearElimQuotientEquiv I c hc).toAlgHom.comp ((linearElimBaseHom I c hc).restrictScalars ℂ)

theorem linearElimStep_integral {n : ℕ} {I : Ideal (CoordRing (n+1))} {p : CoordRing (n+1)}
    (hp : p∈I) {c : RealCoords (n+1)} (hc : ∀ i,c i≠0)
    (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimStep I c (hc 0)).IsIntegral := by
  have hunit : IsUnit ((linearElimEquiv c (hc 0)) p).leadingCoeff := by
    rw [linearElimEquiv_apply,linearElim_leadingCoeff hc h]
    exact h.isUnit.map MvPolynomial.C
  have hmem : (linearElimEquiv c (hc 0)) p∈linearElimIdeal I c (hc 0) :=
    Ideal.mem_map_of_mem _ hp
  have hb : (linearElimBaseHom I c (hc 0)).IsIntegral := by
    exact (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hunit).quotient_isIntegral
      (Submodule.smul_of_tower_mem _ hunit.unit⁻¹.val hmem)
  exact hb.trans _ _ (isIntegral_of_surjective _ (linearElimQuotientEquiv I c (hc 0)).surjective)

theorem linearElimEquiv_symm_C_X {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) (i : Fin n) :
    (linearElimEquiv c hc).symm (Polynomial.C (MvPolynomial.X i))=
      MvPolynomial.X i.succ-MvPolynomial.C ((c i.succ:ℂ)/(c 0:ℂ))*MvPolynomial.X 0 := by
  change (linearSubstEquiv c hc).symm ((MvPolynomial.finSuccEquiv ℂ n).symm (Polynomial.C (MvPolynomial.X i)))=_
  rw [show (MvPolynomial.finSuccEquiv ℂ n).symm (Polynomial.C (MvPolynomial.X i))=MvPolynomial.X i.succ from
    (AlgEquiv.symm_apply_eq _).2 MvPolynomial.finSuccEquiv_X_succ.symm]
  change linearSubstInv c (MvPolynomial.X i.succ)=_
  simp [linearSubstInv]

theorem linearElimStep_X {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) (i : Fin n) :
    linearElimStep I c hc (MvPolynomial.X i)=Ideal.Quotient.mk I
      (MvPolynomial.X i.succ-MvPolynomial.C ((c i.succ:ℂ)/(c 0:ℂ))*MvPolynomial.X 0) := by
  change (linearElimQuotientEquiv I c hc)
    (Ideal.Quotient.mk (linearElimIdeal I c hc) (Polynomial.C (MvPolynomial.X i)))=_
  change Ideal.Quotient.mk I ((linearElimEquiv c hc).symm (Polynomial.C (MvPolynomial.X i)))=_
  rw [linearElimEquiv_symm_C_X]


def realLinearForm {n : ℕ} (a : RealCoords n) : CoordRing n :=
  ∑ i : Fin n,MvPolynomial.C ((a i):ℂ)*MvPolynomial.X i

theorem realLinearForm_eval {n : ℕ} (a : RealCoords n) (z : ComplexCoords n) :
    MvPolynomial.eval z (realLinearForm a)=∑ i : Fin n,(a i:ℂ)*z i := by
  simp [realLinearForm]

theorem realLinearForm_basis {n : ℕ} (i : Fin n) :
    realLinearForm (fun j=>if j=i then 1 else 0)=MvPolynomial.X i := by
  classical
  unfold realLinearForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne; simp [hne]
  · simp

def elimLiftRow {n : ℕ} (c : RealCoords (n+1)) (a : RealCoords n) : RealCoords (n+1) :=
  Fin.cons (-∑ j : Fin n,a j*c j.succ/c 0) a

theorem linearElimStep_form {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0)
    (a : RealCoords n) :
    linearElimStep I c hc (realLinearForm a)=Ideal.Quotient.mk I (realLinearForm (elimLiftRow c a)) := by
  unfold realLinearForm
  have hC (z : ℂ) : linearElimStep I c hc (MvPolynomial.C z)=Ideal.Quotient.mk I (MvPolynomial.C z) := by rw [MvPolynomial.algHom_C]; rfl
  simp only [map_sum,map_mul,hC,linearElimStep_X]
  simp only [←map_mul,←map_sum]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [elimLiftRow,Fin.cons_zero,Fin.cons_succ]
  push_cast
  simp_rw [mul_sub,←mul_assoc,←map_mul]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,←map_sum, map_neg]
  have he : (∑ x : Fin n,(a x:ℂ)*((c x.succ:ℂ)/(c 0:ℂ)))=
      ∑ x : Fin n,(a x:ℂ)*(c x.succ:ℂ)/(c 0:ℂ) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [he]
  ring


end
end R163.Actual
