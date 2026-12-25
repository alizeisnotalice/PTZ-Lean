import R411.ActualSymbolConjugacy
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma actualChartDirection_zero_apply {d : ℕ} (y : DVec d) :
    actualChartDirection y 0=1 := by simp [actualChartDirection]
lemma actualChartDirection_succ_apply {d : ℕ} (y : DVec d) (j : Fin d) :
    actualChartDirection y j.succ=y j := by simp [actualChartDirection]

/-- Affine independence of the actual d-simplex vertices implies linear
independence of their lifted d+1-dimensional chart directions. -/
theorem actualLiftedSimplex_independent {d : ℕ} (z : Fin (d+1)→DVec d)
    (hz : AffineIndependent ℝ z) : LinearIndependent ℝ (fun i=>actualChartDirection (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 := congrArg (EuclideanSpace.proj (0:Fin (d+1))) ha
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at h0
  change (∑ i,a i*actualChartDirection (z i) 0)=0 at h0
  simp only [actualChartDirection_zero_apply,mul_one] at h0
  have h1 : ∑ i,a i•z i=0 := by
    ext j
    have H := congrArg (EuclideanSpace.proj j.succ) ha
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at H
    change (∑ i,a i*actualChartDirection (z i) j.succ)=0 at H
    simp only [actualChartDirection_succ_apply] at H
    change (EuclideanSpace.proj j) (∑ i,a i•z i)=0
    rw [map_sum]
    simpa only [map_smul,smul_eq_mul] using H
  intro i
  exact hz.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ i)

def actualSimplexBasis {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    Basis (Fin (d+1)) ℝ (DVec (d+1)) :=
  Basis.mk (actualLiftedSimplex_independent z hz)
    ((actualLiftedSimplex_independent z hz).span_eq_top_of_card_eq_finrank
      (by simp [finrank_euclideanSpace_fin])).ge

lemma actualSimplexBasis_apply {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (i : Fin (d+1)) : actualSimplexBasis z hz i=actualChartDirection (z i) := by
  unfold actualSimplexBasis
  exact Basis.mk_apply _ _ _

def actualSimplexMatrix {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    ActualLinearChange (d+1) :=
  (EuclideanSpace.equiv (Fin (d+1)) ℝ).trans
    ((actualSimplexBasis z hz).equivFun.symm.toContinuousLinearEquiv)

lemma actualSimplexMatrix_basis {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (i : Fin (d+1)) : actualSimplexMatrix z hz (EuclideanSpace.single i 1)=actualChartDirection (z i) := by
  change (actualSimplexBasis z hz).equivFun.symm (fun j=>EuclideanSpace.single i (1:ℝ) j)=_
  rw [show (fun j=>EuclideanSpace.single i (1:ℝ) j)=Pi.single i 1 by funext j; simp [EuclideanSpace.single_apply,Pi.single_apply],
    Basis.equivFun_symm_single,actualSimplexBasis_apply]

def actualSimplexCoordinates {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    ActualLinearChange (d+1) := actualAdjointChange (actualSimplexMatrix z hz)

/-- The actual invertible frequency map has exactly the lifted-vertex
pairings as coordinates, not just a formal invertibility assumption. -/
lemma actualSimplexCoordinates_apply {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (ξ : DVec (d+1)) (i : Fin (d+1)) :
    actualSimplexCoordinates z hz ξ i=actualChartEval ξ (z i) := by
  have H := ContinuousLinearMap.adjoint_inner_left (actualSimplexMatrix z hz : DVec (d+1)→L[ℝ]DVec (d+1))
    (EuclideanSpace.single i 1) ξ
  change inner ℝ (actualSimplexCoordinates z hz ξ) (EuclideanSpace.single i 1) =
    inner ℝ ξ (actualSimplexMatrix z hz (EuclideanSpace.single i 1)) at H
  rw [actualSimplexMatrix_basis,EuclideanSpace.inner_single_right,← actualChartEval_eq_inner] at H
  simpa using H

def actualMarcinkiewiczSymbol {n : ℕ} (A : ℝ) (m : (Fin n→ℝ)→ℂ)
    (hm : ActualMarcinkiewiczCondition n A m) : ActualSymbol n where
  m ξ := m (fun i=>ξ i)
  C := A
  measurable := hm.1.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  bound ξ := hm.2.1 _

/-- The specific external local theorem needed in the paper, expressed
on actual completed L² multipliers and the actual C^n/distinct-derivative
hypothesis. It remains an external input, not an axiom or claimed proof. -/
def ActualHonzikLocalBound (n : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ {Q : Type} [Fintype Q]
    (A : ℝ) (m : Q→(Fin n→ℝ)→ℂ) (hm : ∀ a,ActualMarcinkiewiczCondition n A (m a))
    (u : ActualL2 n),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (actualMarcinkiewiczSymbol A (m a) (hm a)) u x‖ₑ)≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖

/-- Actual local Mikhlin family bound from precisely the external Honzík
local Marcinkiewicz theorem. The proof includes the true simplex
coordinate construction, determinant-normalized physical conjugacy,
and actual derivative hypotheses. Uniform in simplex shape. -/
theorem actualSimplexLocalFamily_from_Honzik {d : ℕ} (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
    (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := hHon
  refine ⟨C,hC,?_⟩
  intro Q inst z hz lam hlam hsum A hA m hm u
  let f (a : Q) := actualSimplexLocal (lam a) (m a)
  have hM (a : Q) : ActualMarcinkiewiczCondition (d+1) A (f a) :=
    actualSimplexLocal_Marcinkiewicz (hlam a) (hsum a) (hm a)
  let s (a : Q) := actualMarcinkiewiczSymbol A (f a) (hM a)
  let B := actualSimplexCoordinates z hz
  have H := actual_symbol_family_coordinate_bound_L2 B s
    (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2)) (by
      have hL : 0≤Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0≤(Fintype.card Q:ℝ) by positivity])
      exact mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hL _))
    (hLocal A f hM) u
  have hEq (a : Q) : actualFourierMultiplier (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u =
      actualFourierMultiplier (actualPulledSymbol B (s a)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change actualSimplexLocal (lam a) (m a) (fun i=>actualChartEval ξ (z i)) =
      actualSimplexLocal (lam a) (m a) (fun i=>B ξ i)
    unfold B
    simp_rw [actualSimplexCoordinates_apply]
  simp_rw [hEq]
  exact H

end
end R411
