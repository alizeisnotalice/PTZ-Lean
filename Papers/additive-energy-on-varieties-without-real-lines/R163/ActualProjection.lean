import R163.ActualMain
import R163.ActualLinearNoether
import R163.ActualDimension

/-! The full real-compatible linear projection bridge for actual
irreducible algebraic sets. Integrality provides finite fibers and
lying-over gives surjectivity. Exact dimension is the proved Krull
dimension theorem, and the original affine degree budget controls
each finite fiber. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def complexMatrixProjection {n s : ℕ} (M : Fin s→RealCoords n) :
    ComplexCoords n →ₗ[ℂ] ComplexCoords s where
  toFun x i := ∑ j : Fin n,(M i j:ℂ)*x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; ring

def realMatrixProjection {n s : ℕ} (M : Fin s→RealCoords n) :
    RealCoords n →ₗ[ℝ] RealCoords s where
  toFun x i := ∑ j : Fin n,M i j*x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; ring

theorem matrixProjection_real_compatible {n s : ℕ} (M : Fin s→RealCoords n) (x : RealCoords n) :
    complexMatrixProjection M (realEmbed x)=realEmbed (realMatrixProjection M x) := by
  funext i
  change (∑ j : Fin n,(M i j:ℂ)*(x j:ℂ))=((∑ j : Fin n,M i j*x j :ℝ):ℂ)
  push_cast
  rfl

def evaluationOnVariety {n : ℕ} (V : Set (ComplexCoords n)) (x : ComplexCoords n) (hx : x∈V) :
    (CoordRing n ⧸ vanishingIdeal V) →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval x) (fun p hp=>hp x hx)

theorem evaluationOnVariety_mk {n : ℕ} {V : Set (ComplexCoords n)} {x : ComplexCoords n} (hx : x∈V) (p : CoordRing n) :
    evaluationOnVariety V x hx (Ideal.Quotient.mk (vanishingIdeal V) p)=MvPolynomial.eval x p := rfl

theorem normalization_eval {n s : ℕ} {V : Set (ComplexCoords n)}
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ vanishingIdeal V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    {x : ComplexCoords n} (hx : x∈V) :
    (evaluationOnVariety V x hx).comp g.toRingHom=MvPolynomial.eval (complexMatrixProjection M x) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change evaluationOnVariety V x hx (g (MvPolynomial.C a))=_
    rw [MvPolynomial.algHom_C]
    change evaluationOnVariety V x hx (Ideal.Quotient.mk _ (MvPolynomial.C a))=_
    rw [evaluationOnVariety_mk,MvPolynomial.eval_C,MvPolynomial.eval_C]
  · intro i
    change evaluationOnVariety V x hx (g (MvPolynomial.X i))=_
    rw [hg,evaluationOnVariety_mk,realLinearForm_eval,MvPolynomial.eval_X]
    rfl

theorem linearNormalization_finite_fibers {n s : ℕ} {V : Set (ComplexCoords n)}
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ vanishingIdeal V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (z : ComplexCoords s) :
    (V∩(complexMatrixProjection M) ⁻¹' {z}).Finite := by
  classical
  choose p hpm hp using fun i : Fin n=>hi (Ideal.Quotient.mk (vanishingIdeal V) (MvPolynomial.X i))
  let P : Fin n→Polynomial ℂ := fun i=>(p i).map (MvPolynomial.eval z)
  have hP : ∀ i,(P i).Monic := fun i=>(hpm i).map _
  have hfinite : (univ.pi (fun i=>{r : ℂ | Polynomial.IsRoot (P i) r})).Finite :=
    Set.Finite.pi fun i=>Polynomial.finite_setOf_isRoot (hP i).ne_zero
  apply hfinite.subset
  intro x hx
  apply Set.mem_pi.mpr
  intro i hi
  let e := evaluationOnVariety V x hx.1
  have he := normalization_eval g M hg hx.1
  have hxe : e (Ideal.Quotient.mk (vanishingIdeal V) (MvPolynomial.X i))=x i := by
    rw [evaluationOnVariety_mk,MvPolynomial.eval_X]
  have h := congrArg e (hp i)
  rw [map_zero] at h
  have hcomp : e.comp g.toRingHom=MvPolynomial.eval z := by
    rw [he,show complexMatrixProjection M x=z from hx.2]
  change Polynomial.eval (x i) (P i)=0
  dsimp only [P]
  rw [Polynomial.eval_map,←hcomp,←hxe,←Polynomial.eval₂_map,Polynomial.eval₂_hom,Polynomial.eval_map]
  exact h

theorem linearNormalization_surjective {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V)
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ vanishingIdeal V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (hj : Function.Injective g) :
    (complexMatrixProjection M) '' V=univ := by
  apply eq_univ_of_forall
  intro z
  let I := vanishingIdeal V
  let f := g.toRingHom
  letI := f.toAlgebra
  letI : Algebra.IsIntegral (CoordRing s) (CoordRing n ⧸ I) := ⟨hi⟩
  let m := vanishingIdeal ({z}:Set (ComplexCoords s))
  letI : m.IsMaximal := vanishingIdeal_singleton_isMaximal
  have hk : RingHom.ker f ≤ m := by rw [(RingHom.injective_iff_ker_eq_bot f).1 hj]; exact bot_le
  obtain ⟨Q,hQ,hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m (show RingHom.ker (algebraMap (CoordRing s) (CoordRing n⧸I)) ≤ m from hk)
  letI : Q.IsMaximal := hQ
  let Q' := Ideal.comap (Ideal.Quotient.mk I) Q
  have hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x,hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton Q').1 hQ'
  have hxV : x∈V := by
    rw [hV]
    intro p hp
    have hpQ : p∈Q' := by change Ideal.Quotient.mk I p∈Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact Q.zero_mem
    rw [hx,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpQ
    exact hpQ
  refine ⟨x,hxV,?_⟩
  funext i
  have hmem : MvPolynomial.X i-MvPolynomial.C (z i)∈m := by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hmem' : f (MvPolynomial.X i-MvPolynomial.C (z i))∈Q := by
    change MvPolynomial.X i-MvPolynomial.C (z i)∈Ideal.comap f Q
    change Ideal.comap f Q=m at hQc
    rwa [hQc]
  have hconst : g (MvPolynomial.C (z i))=Ideal.Quotient.mk I (MvPolynomial.C (z i)) := by
    rw [MvPolynomial.algHom_C]
    rfl
  have hmem'' : realLinearForm (M i)-MvPolynomial.C (z i)∈Q' := by
    change Ideal.Quotient.mk I _∈Q
    change g (MvPolynomial.X i-MvPolynomial.C (z i))∈Q at hmem'
    rw [map_sub,hg,hconst,←map_sub] at hmem'
    exact hmem'
  rw [hx,MvPolynomial.mem_vanishingIdeal_singleton_iff,map_sub,realLinearForm_eval,MvPolynomial.eval_C,sub_eq_zero] at hmem''
  exact hmem''

/-- Full geometry bridge used by R163. The exact dimension of the actual
complex coordinate quotient determines the target, and each fiber has
at most B complex points by the affine degree budget. -/
theorem actual_realProjectionBridge (n : ℕ) : RealProjectionBridge n := by
  intro k B V hV hp hl
  let I := vanishingIdeal V
  have hi : I≠⊤ := hV.1.2.ne_top
  obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := exists_real_linear_integral_inj I hi
  have hd := actual_integral_injective_dimension g.toRingHom hgint hgi
  rw [actual_polynomial_krullDim] at hd
  change complexDimension V=(s:WithBot ℕ∞) at hd
  have he : k=s := by
    rw [hV.2.1] at hd
    exact_mod_cast hd
  subst s
  let π := LinearMap.toContinuousLinearMap (realMatrixProjection M)
  let πC := complexMatrixProjection M
  refine ⟨π,πC,matrixProjection_real_compatible M,
    linearNormalization_surjective hV.1.1 g M hM hgint hgi,?_⟩
  intro z
  have hf := linearNormalization_finite_fibers g M hM hgint z
  exact ⟨hf,hV.2.2.2 πC z hf⟩

end
end R163.Actual

namespace R163.Actual
/-- Remaining geometry after the full projection has been discharged.
No projection assumption is retained by the new main wrappers. -/
structure RemainingGeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  partition : PolynomialPartitionBridge n C
  equations : LowDegreeEquationBridge n
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingGeometryBridges.completeProjection {n : ℕ} (G : RemainingGeometryBridges n) :
    GeometryBridges n :=
  ⟨G.C,G.C_pos,G.bezout,actual_realProjectionBridge n,G.partition,G.equations,G.wall,G.components⟩

end R163.Actual
