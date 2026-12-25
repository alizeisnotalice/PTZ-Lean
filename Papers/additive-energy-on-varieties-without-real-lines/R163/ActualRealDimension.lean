import R163.ActualWallDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Order.Interval.Set.Infinite

/-! Actual real-versus-complex projection dimension comparison via
transcendence degree of genuine coordinate rings and polynomial identity
on real open sets. This is the comparison part of the Barone–Basu bridge,
not the quantitative component count itself. -/
namespace R163.Actual
open Set MvPolynomial Ideal Algebra
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

theorem actual_irred_trdeg {n d : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(d:WithBot ℕ∞)) :
    Algebra.trdeg ℂ (CoordRing n⧸vanishingIdeal V)=(d:Cardinal) := by
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV hd
  let I := vanishingIdeal V
  let A := CoordRing n⧸I
  letI : I.IsPrime := hV.2
  letI : IsDomain A := Ideal.Quotient.isDomain I
  let f := g.toRingHom
  letI : Algebra (CoordRing d) A := f.toAlgebra
  letI : IsScalarTower ℂ (CoordRing d) A := IsScalarTower.of_algebraMap_eq' (by
    ext c
    exact (g.commutes c).symm)
  letI : FaithfulSMul (CoordRing d) A :=
    (faithfulSMul_iff_algebraMap_injective (CoordRing d) A).2 hgi
  letI : Algebra.IsIntegral (CoordRing d) A := ⟨hgint⟩
  have H := trdeg_add_eq ℂ (CoordRing d) (A:=A)
  rw [trdeg_eq_zero (R:=CoordRing d) (A:=A),add_zero,MvPolynomial.trdeg_of_isDomain] at H
  simpa [A,Cardinal.mk_fin] using H.symm

/-- A genuine complex linear image into a higher-dimensional space lies
in the zero set of a nonzero polynomial. -/
theorem actual_irred_image_polynomial {n d s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(d:WithBot ℕ∞))
    (hds : d<s) (π : ComplexCoords n→ₗ[ℂ]ComplexCoords s) :
    ∃ p : CoordRing s,p≠0 ∧ ∀ x∈V,MvPolynomial.eval (π x) p=0 := by
  let I := vanishingIdeal V
  let A := CoordRing n⧸I
  let u := fun i : Fin s=>Ideal.Quotient.mk I (linearComponentPoly π i)
  let f : CoordRing s→ₐ[ℂ]A := MvPolynomial.aeval u
  have hfi : ¬Function.Injective f := by
    intro h
    have hu : AlgebraicIndependent ℂ u := algebraicIndependent_iff_injective_aeval.mpr h
    have H := hu.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,show Algebra.trdeg ℂ A=(d:Cardinal) from actual_irred_trdeg hV hd] at H
    have H' : s≤d := by exact_mod_cast H
    omega
  obtain ⟨p,hp,hzero⟩ : ∃ p : CoordRing s,p≠0 ∧ f p=0 := by
    by_contra h
    apply hfi
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).2
    apply le_antisymm _ bot_le
    intro p hp
    by_contra hn
    exact h ⟨p,hn,hp⟩
  have he : f=(Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval (linearComponentPoly π)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    rw [MvPolynomial.aeval_X]
    rfl
  refine ⟨p,hp,fun x hx=>?_⟩
  rw [he] at hzero
  have hpI : complexLinearPullback π p∈I := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  rw [←complexLinearPullback_eval]
  exact hpI x hx

theorem actual_image_polynomial_of_dim_lt {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V<(s:WithBot ℕ∞))
    (π : ComplexCoords n→ₗ[ℂ]ComplexCoords s) :
    ∃ p : CoordRing s,p≠0 ∧ ∀ x∈V,MvPolynomial.eval (π x) p=0 := by
  classical
  obtain ⟨m,P,d,hcov,hP⟩ := actual_finite_irred_cover hV
  have hds (i : Fin m) : d i<s := by
    have H := (hP i).2.2.trans_lt hd
    rw [(hP i).2.1] at H
    exact_mod_cast H
  choose p hp hval using fun i=>actual_irred_image_polynomial (hP i).1 (hP i).2.1 (hds i) π
  refine ⟨∏ i,p i,Finset.prod_ne_zero_iff.mpr (fun i _=>hp i),fun x hx=>?_⟩
  rw [hcov] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hval i x hi)

/-- A true complex polynomial vanishing on a nonempty real open set is
zero: restrict it to each affine complex line from a point of that open
set; infinitely many real line parameters are roots. -/
theorem complexPoly_zero_of_real_open {n : ℕ} (p : CoordRing n) (U : Set (RealCoords n))
    (hU : IsOpen U) (hne : U.Nonempty) (hp : ∀ x∈U,MvPolynomial.eval (realEmbed x) p=0) :
    p=0 := by
  obtain ⟨a,ha⟩ := hne
  apply complexPoly_eq_zero_of_real_eval
  intro y
  let f := fun t : ℝ=>a+t•(y-a)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hpre := hf.isOpen_preimage U hU
  have h0 : (0:ℝ)∈f ⁻¹' U := by simpa [f] using ha
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hpre 0 h0
  let q := linePoly (realEmbed a) (realEmbed (y-a)) p
  have hroots : {t : ℂ | q.IsRoot t}.Infinite := by
    apply ((Set.Ioo_infinite (show -ε<ε by linarith)).image Complex.ofReal_injective.injOn).mono
    rintro t ⟨r,hr,rfl⟩
    have hfr : f r∈U := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact hr)
    change q.eval (r:ℂ)=0
    rw [linePoly_eval,←show realEmbed (f r)=realEmbed a+(r:ℂ)•realEmbed (y-a) from by
      ext i; simp [f,realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]]
    exact hp _ hfr
  have hq := q.eq_zero_of_infinite_isRoot hroots
  have H := congrArg (Polynomial.eval (1:ℂ)) hq
  rw [linePoly_eval,Polynomial.eval_zero] at H
  have he : realEmbed a+(1:ℂ)•realEmbed (y-a)=realEmbed y := by
    ext i
    simp [realEmbed,Pi.add_apply,Pi.sub_apply]
  rwa [he] at H

/-- The actual real dimension <= complex dimension statement in its
projection-interior form, even for a non-real-defined reducible locus. -/
theorem actual_real_projection_empty_interior {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V<(s:WithBot ℕ∞))
    (π : RealCoords n→ₗ[ℝ]RealCoords s) (πC : ComplexCoords n→ₗ[ℂ]ComplexCoords s)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) :
    interior (π '' realPart V)=∅ := by
  obtain ⟨p,hp,hzero⟩ := actual_image_polynomial_of_dim_lt hV hd πC
  by_contra h
  apply hp
  apply complexPoly_zero_of_real_open p _ isOpen_interior (Set.nonempty_iff_ne_empty.mpr h)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := interior_subset hz
  rw [←hπ]
  exact hzero (realEmbed x) hx

def realLinearMatrix {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s) : Fin s→RealCoords n :=
  fun i j=>π (Pi.single j 1) i

theorem realLinearMatrix_projection_eq {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s) :
    realMatrixProjection (realLinearMatrix π)=π := by
  classical
  apply LinearMap.ext
  intro x
  have hx : (∑ j : Fin n,x j • (Pi.single j (1:ℝ):RealCoords n))=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hjn; simp [Ne.symm hjn]
    · simp
  funext i
  have H := congrArg (fun x=>π x i) hx
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  change (∑ j : Fin n,π (Pi.single j 1) i*x j)=π x i
  simpa only [mul_comm] using H

/-- All actual linear projections, in particular all coordinate
projections, to dimension above the bound have empty interior. -/
def ProjectionDimensionLE {n : ℕ} (S : Set (RealCoords n)) (d : ℕ) : Prop :=
  ∀ s : ℕ,d<s → ∀ π : RealCoords n→ₗ[ℝ]RealCoords s,interior (π '' S)=∅

theorem actual_real_dimension_le_complex {n d : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V≤(d:WithBot ℕ∞)) :
    ProjectionDimensionLE (realPart V) d := by
  intro s hs π
  let M := realLinearMatrix π
  have hπ : realMatrixProjection M=π := realLinearMatrix_projection_eq π
  have hlt : complexDimension V<(s:WithBot ℕ∞) :=
    hd.trans_lt (by exact_mod_cast hs)
  exact actual_real_projection_empty_interior hV hlt π (complexMatrixProjection M)
    (fun x=>by rw [←hπ]; exact matrixProjection_real_compatible M x)

theorem dim_lt_nat_of_add_one_le {a : WithBot ℕ∞} {k : ℕ} (h : a+1≤(k:WithBot ℕ∞)) :
    a<(k:WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have H : (⊤:ℕ∞)+1≤(k:ℕ∞) := by exact_mod_cast h
      simp at H
    | coe a =>
      have H : a+1≤k := by exact_mod_cast h
      exact_mod_cast (show a<k by omega)

/-- Exact real dimension receiver needed for all translated intersections
in the paper's component count, without assuming a model dimension. -/
theorem actual_real_dimension_of_add_one_le {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hk : 1≤k) (hd : complexDimension V+1≤(k:WithBot ℕ∞)) :
    ProjectionDimensionLE (realPart V) (k-1) := by
  intro s hs π
  let M := realLinearMatrix π
  have hπ : realMatrixProjection M=π := realLinearMatrix_projection_eq π
  have hlt : complexDimension V<(s:WithBot ℕ∞) :=
    (dim_lt_nat_of_add_one_le hd).trans_le (by exact_mod_cast (show k≤s by omega))
  exact actual_real_projection_empty_interior hV hlt π (complexMatrixProjection M)
    (fun x=>by rw [←hπ]; exact matrixProjection_real_compatible M x)

end
end R163.Actual
