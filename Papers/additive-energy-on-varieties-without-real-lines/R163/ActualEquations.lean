import R163.ActualAlgebraic

/-! Actual bounded-degree real defining equations from complex equations. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

noncomputable def realCoeffPoly {n : ℕ} (P : CoordRing n) :
    MvPolynomial (Fin n) ℝ := ∑ m ∈ P.support, monomial m (coeff m P).re

noncomputable def imagCoeffPoly {n : ℕ} (P : CoordRing n) :
    MvPolynomial (Fin n) ℝ := ∑ m ∈ P.support, monomial m (coeff m P).im

lemma realCoeffPoly_degree {n : ℕ} (P : CoordRing n) :
    (realCoeffPoly P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

lemma imagCoeffPoly_degree {n : ℕ} (P : CoordRing n) :
    (imagCoeffPoly P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

lemma realCoeffPoly_eval {n : ℕ} (P : CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (realCoeffPoly P) = ((MvPolynomial.eval (realEmbed x)) P).re := by
  rw [realCoeffPoly,map_sum,MvPolynomial.eval_eq']
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial]
  simp only [realEmbed]
  have hprod : (∏ i : Fin n, (x i:ℂ) ^ m i) = ((∏ i : Fin n, x i ^ m i : ℝ):ℂ) := by
    push_cast
    rfl
  have hre := congrArg Complex.re hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.ofReal_re] at hre
  simp only [Complex.ofReal_im] at him
  rw [Complex.mul_re,hre,him]
  simp [Finsupp.prod_pow]

lemma imagCoeffPoly_eval {n : ℕ} (P : CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (imagCoeffPoly P) = ((MvPolynomial.eval (realEmbed x)) P).im := by
  rw [imagCoeffPoly,map_sum,MvPolynomial.eval_eq']
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial]
  simp only [realEmbed]
  have hprod : (∏ i : Fin n, (x i:ℂ) ^ m i) = ((∏ i : Fin n, x i ^ m i : ℝ):ℂ) := by
    push_cast
    rfl
  have hre := congrArg Complex.re hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.ofReal_re] at hre
  simp only [Complex.ofReal_im] at him
  rw [Complex.mul_im,hre,him]
  simp [Finsupp.prod_pow]

/-- True real polynomial of degree ≤2B representing the common real zeros
of any finite complex equation list of degree ≤B. -/
noncomputable def sumSquaresEquation {n m : ℕ} (P : Fin m → CoordRing n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, ((realCoeffPoly (P j))^2 + (imagCoeffPoly (P j))^2)

theorem sumSquaresEquation_degree {n m : ℕ} (P : Fin m → CoordRing n) {B : ℕ}
    (hB : ∀ j, (P j).totalDegree≤B) :
    (sumSquaresEquation P).totalDegree≤2*B := by
  unfold sumSquaresEquation
  apply totalDegree_finsetSum_le
  intro j hj
  apply (totalDegree_add _ _).trans
  apply max_le
  · rw [pow_two]
    exact (totalDegree_mul _ _).trans (by
      have h := (realCoeffPoly_degree (P j)).trans (hB j)
      omega)
  · rw [pow_two]
    exact (totalDegree_mul _ _).trans (by
      have h := (imagCoeffPoly_degree (P j)).trans (hB j)
      omega)

theorem sumSquaresEquation_zero_iff {n m : ℕ} (P : Fin m → CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (sumSquaresEquation P) = 0 ↔
      ∀ j, MvPolynomial.eval (realEmbed x) (P j)=0 := by
  simp only [sumSquaresEquation, map_sum, map_add, map_pow, realCoeffPoly_eval, imagCoeffPoly_eval]
  constructor
  · intro h j
    have hnonneg : ∀ i : Fin m, i ∈ Finset.univ →
      0≤((MvPolynomial.eval (realEmbed x)) (P i)).re^2+((MvPolynomial.eval (realEmbed x)) (P i)).im^2 :=
      fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h j (Finset.mem_univ _)
    apply Complex.ext
    · simp only [Complex.zero_re]
      have h1 : (((MvPolynomial.eval (realEmbed x)) (P j)).re)^2=0 := by
        nlinarith [sq_nonneg ((MvPolynomial.eval (realEmbed x)) (P j)).im]
      exact sq_eq_zero_iff.mp h1
    · simp only [Complex.zero_im]
      have h1 : (((MvPolynomial.eval (realEmbed x)) (P j)).im)^2=0 := by
        nlinarith [sq_nonneg ((MvPolynomial.eval (realEmbed x)) (P j)).re]
      exact sq_eq_zero_iff.mp h1
  · intro h
    simp [h]

/-- Affine translation of a coordinate-ring polynomial does not increase
total degree. -/
theorem translatePoly_degree {n : ℕ} (t : ComplexCoords n) (P : CoordRing n) :
    (translatePoly t P).totalDegree≤P.totalDegree := by
  unfold translatePoly
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ i : Fin n, m i := by
      apply Finset.sum_le_sum
      intro i hi
      have hd : (X i - C (t i)).totalDegree≤1 :=
        (totalDegree_sub _ _).trans (by simp)
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) hd)
    _ = m.sum (fun _ e => e) := by
      symm
      exact Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ _ := le_totalDegree hm

/-- A finite complex family of degree ≤B defining V yields one actual real
polynomial of degree ≤2B defining the real translated intersection.
This proves the real-equation step assuming the low-degree separation
theorem, not assuming a real component bound. -/
theorem translated_real_equation {n m : ℕ} (V : Set (ComplexCoords n))
    (P : Fin m → CoordRing n) (B : ℕ)
    (hV : V={x | ∀ j,MvPolynomial.eval x (P j)=0})
    (hB : ∀ j,(P j).totalDegree≤B) (t : RealCoords n) :
    ∃ F : MvPolynomial (Fin n) ℝ, F.totalDegree≤2*B ∧
      {x | MvPolynomial.eval x F=0}=realPart (V∩translated V (realEmbed t)) := by
  let Q : Fin (m+m) → CoordRing n :=
    Fin.addCases P (fun j => translatePoly (realEmbed t) (P j))
  refine ⟨sumSquaresEquation Q,sumSquaresEquation_degree Q (fun j => ?_),?_⟩
  · refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Q] using hB i
    · intro i
      simpa only [Q,Fin.addCases_right] using (translatePoly_degree (realEmbed t) (P i)).trans (hB i)
  · ext x
    change MvPolynomial.eval x (sumSquaresEquation Q)=0 ↔ realEmbed x∈V∩translated V (realEmbed t)
    rw [sumSquaresEquation_zero_iff]
    change (∀ j, MvPolynomial.eval (realEmbed x) (Q j)=0) ↔
      realEmbed x∈V ∧ realEmbed x-realEmbed t∈V
    rw [hV]
    constructor
    · intro h
      exact ⟨fun i => by simpa [Q] using h (Fin.castAdd m i),
        fun i => by simpa only [Q,Fin.addCases_right,translatePoly_eval] using h (Fin.natAdd m i)⟩
    · rintro ⟨h1,h2⟩ j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simpa [Q] using h1 i
      · intro i
        simpa only [Q,Fin.addCases_right,translatePoly_eval] using h2 i

end R163.Actual
