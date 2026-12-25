import R163.Geometry
import R163.Induction
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Actual algebraic geometry for R163. Polynomial restrictions are made in
the true complex coordinate ring; no modeled incidence count is used here. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

abbrev RealCoords (n : ℕ) := Fin n → ℝ
abbrev ComplexCoords (n : ℕ) := Fin n → ℂ
abbrev CoordRing (n : ℕ) := MvPolynomial (Fin n) ℂ

def realEmbed {n : ℕ} (x : RealCoords n) : ComplexCoords n :=
  fun i => (x i : ℂ)

def realPart {n : ℕ} (V : Set (ComplexCoords n)) : Set (RealCoords n) :=
  realEmbed ⁻¹' V

def IsAlgebraic {n : ℕ} (V : Set (ComplexCoords n)) : Prop :=
  V = zeroLocus (vanishingIdeal V)

def IsIrreducibleAlgebraic {n : ℕ} (V : Set (ComplexCoords n)) : Prop :=
  IsAlgebraic V ∧ (vanishingIdeal V).IsPrime

noncomputable def complexDimension {n : ℕ} (V : Set (ComplexCoords n)) : WithBot ℕ∞ :=
  ringKrullDim (CoordRing n ⧸ vanishingIdeal V)

/-- Genuine coordinate-ring evaluation along an affine complex line. -/
noncomputable def linePoly {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n) :
    Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)) f

lemma linePoly_eval {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n) (z : ℂ) :
    (linePoly p v f).eval z = MvPolynomial.eval (p + z • v) f := by
  unfold linePoly
  change Polynomial.evalRingHom z (eval₂Hom Polynomial.C _ f) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- A polynomial vanishing on all integral forward parameters vanishes on the
entire complex line. -/
lemma linePoly_zero_of_nat {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n)
    (h : ∀ m : ℕ, MvPolynomial.eval (p + (m:ℂ) • v) f = 0) :
    linePoly p v f = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun m : Fin ((linePoly p v f).natDegree+1) => (m.val:ℂ))
  · intro a b hab
    apply Fin.ext
    change (a.val:ℂ)=(b.val:ℂ) at hab
    exact_mod_cast hab
  · intro m
    rw [linePoly_eval]
    exact h m.val
  · simp

def translated {n : ℕ} (V : Set (ComplexCoords n)) (t : ComplexCoords n) :
    Set (ComplexCoords n) := {z | z-t∈V}

/-- Translation by a fixed complex vector is induced by affine substitution. -/
noncomputable def translatePoly {n : ℕ} (t : ComplexCoords n) (f : CoordRing n) : CoordRing n :=
  eval₂Hom MvPolynomial.C (fun i => X i - MvPolynomial.C (t i)) f

lemma translatePoly_eval {n : ℕ} (t x : ComplexCoords n) (f : CoordRing n) :
    MvPolynomial.eval x (translatePoly t f) = MvPolynomial.eval (x-t) f := by
  unfold translatePoly
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.sub_apply]

lemma translated_algebraic {n : ℕ} {V : Set (ComplexCoords n)} (hV : IsAlgebraic V)
    (t : ComplexCoords n) : IsAlgebraic (translated V t) := by
  unfold IsAlgebraic
  apply le_antisymm (zeroLocus_vanishingIdeal_le _)
  intro x hx
  change x-t ∈ V
  rw [hV]
  intro f hf
  have hp : translatePoly t f ∈ vanishingIdeal (translated V t) := by
    intro y hy
    rw [translatePoly_eval]
    exact hf (y-t) hy
  rw [← translatePoly_eval]
  exact hx _ hp

lemma inter_algebraic {n : ℕ} {V W : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hW : IsAlgebraic W) : IsAlgebraic (V∩W) := by
  unfold IsAlgebraic
  apply le_antisymm (zeroLocus_vanishingIdeal_le _)
  intro x hx
  constructor
  · rw [hV]
    exact fun p hp => hx p (vanishingIdeal_anti_mono inter_subset_left hp)
  · rw [hW]
    exact fun p hp => hx p (vanishingIdeal_anti_mono inter_subset_right hp)

/-- One-sided translation invariance already forces a line through any real
point. This avoids relying on an unproved geometric dimension theorem. -/
theorem real_line_of_translation_subset {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hp : (realPart V).Nonempty) {t : RealCoords n} (ht : t≠0)
    (hsub : V ⊆ translated V (realEmbed t)) :
    ContainsRealLine (realPart V) := by
  obtain ⟨p,hp⟩ := hp
  let v := -t
  have hv : v≠0 := by
    simpa [v] using ht
  refine ⟨p,v,hv,?_⟩
  have hstep : ∀ z ∈ V, z + realEmbed v ∈ V := by
    intro z hz
    have hh := hsub hz
    change z-realEmbed t ∈ V at hh
    convert hh using 1
    ext i
    simp [realEmbed,v,sub_eq_add_neg]
  have hnat : ∀ m : ℕ, realEmbed p + (m:ℂ) • realEmbed v ∈ V := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      convert hstep _ ih using 1
      ext i
      simp [Nat.cast_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
      ring
  intro r
  change realEmbed (p+r • v) ∈ V
  rw [hV]
  intro f hf
  have hlo : linePoly (realEmbed p) (realEmbed v) f = 0 :=
    linePoly_zero_of_nat _ _ f (fun m => hf _ (hnat m))
  have he := congrArg (Polynomial.eval (r:ℂ)) hlo
  rw [linePoly_eval, Polynomial.eval_zero] at he
  convert he using 1
  congr 1
  ext i <;> simp [MvPolynomial.eval_X,realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- Exact properness of the complex intersection for every nonzero real shift
on any algebraic set with a nonempty line-free real locus. -/
theorem translated_inter_proper {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    V ∩ translated V (realEmbed t) ⊂ V := by
  refine ⟨inter_subset_left,?_⟩
  intro hsub
  exact hline (real_line_of_translation_subset hV hp ht (hsub.trans inter_subset_right))

/-- The genuine coordinate-ring dimension drops by at least one under a
proper closed subvariety of an irreducible complex affine variety. -/
theorem proper_dimension_drop {n : ℕ} {V W : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hW : IsAlgebraic W) (hsub : W ⊂ V) :
    complexDimension W + 1 ≤ complexDimension V := by
  let I := vanishingIdeal V
  let J := vanishingIdeal W
  have hIJ : I ≤ J := vanishingIdeal_anti_mono hsub.1
  have hnot : ¬ J ≤ I := by
    intro hJI
    have hh := le_antisymm hIJ hJI
    have heq : V=W := by
      rw [show V=zeroLocus I from hV.1,show W=zeroLocus J from hW,hh]
    exact hsub.2 heq.subset
  obtain ⟨p,hpJ,hpI⟩ := Set.not_subset.mp hnot
  letI : I.IsPrime := hV.2
  letI : IsDomain (CoordRing n ⧸ I) := Ideal.Quotient.isDomain I
  let q : (CoordRing n ⧸ I) →+* (CoordRing n ⧸ J) := Ideal.Quotient.factor hIJ
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I a,rfl⟩
  have hpn : Ideal.Quotient.mk I p ≠ 0 := fun h => hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpq : q (Ideal.Quotient.mk I p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
  exact ringKrullDim_succ_le_of_surjective q hq (mem_nonZeroDivisors_of_ne_zero hpn) hpq

/-- Actual dimension statement from the first argument of Section 2,
formulated without arithmetic on a bounded dimension approximation. -/
theorem translated_inter_dimension_drop {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    complexDimension (V ∩ translated V (realEmbed t)) + 1 ≤ complexDimension V :=
  proper_dimension_drop hV (inter_algebraic hV.1 (translated_algebraic hV.1 _))
    (translated_inter_proper hV.1 hp hline ht)

end R163.Actual
