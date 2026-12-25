import R163.ActualPartitionSigns

/-! Guth–Katz polynomial partitioning in the exact finite-point form used by
R163, from the one remaining topological premise FiniteOddZero. The actual
finite points, real degree, connected cells and dimension-only constants
are not modeled. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_dimension_le_ambient {n k : ℕ} {V : Set (ComplexCoords n)}
    (hd : complexDimension V=(k:WithBot ℕ∞)) : k≤n := by
  have H := ringKrullDim_le_of_surjective (Ideal.Quotient.mk (vanishingIdeal V)) Ideal.Quotient.mk_surjective
  rw [actual_polynomial_krullDim] at H
  change complexDimension V≤(n:WithBot ℕ∞) at H
  rw [hd] at H
  exact_mod_cast H

/-- True all-degree selection for each actual finite real point set. -/
theorem actual_polynomial_partition_from_bisectors (H : FinitePolynomialBisect)
    {k D : ℕ} (hk : 0<k) (hD : 0<D) (A : Finset (RealCoords k)) :
    ∃ q : RealPoly k,q≠0 ∧ q.totalDegree≤D ∧
      ∀ z,MvPolynomial.eval z q≠0→
        ((A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)).card:ℝ)
        ≤ ((4*k^2:ℕ):ℝ)^k*(A.card:ℝ)/(D:ℝ)^k := by
  classical
  have hDpos : 0<(D:ℝ)^k := by positivity
  by_cases hc : D<2*k^2
  · refine ⟨1,one_ne_zero,by simp,fun z hz=>?_⟩
    apply (le_div_iff₀ hDpos).2
    have hcard : ((A.filter fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y (1:RealPoly k)≠0} z).card:ℝ)≤A.card := by
      exact_mod_cast Finset.card_filter_le A _
    have hpow : (D:ℝ)^k≤((4*k^2:ℕ):ℝ)^k := by
      exact_mod_cast Nat.pow_le_pow_left (show D≤4*k^2 by omega) k
    calc
      _ ≤ (A.card:ℝ)*(D:ℝ)^k := mul_le_mul_of_nonneg_right hcard hDpos.le
      _ ≤ (A.card:ℝ)*((4*k^2:ℕ):ℝ)^k := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := mul_comm _ _
  · let L := Nat.findGreatest (fun l=>2*k^2*2^l≤D) D
    have hL : 2*k^2*2^L≤D := Nat.findGreatest_spec (P:=fun l=>2*k^2*2^l≤D) (m:=0) (n:=D) (by omega) (by simpa using le_of_not_gt hc)
    have h2L : 2^L≤D := by
      have h1 : 1≤2*k^2 := Nat.succ_le_iff.mpr (by positivity)
      exact (show 2^L≤2*k^2*2^L by simpa using Nat.mul_le_mul_right (2^L) h1).trans hL
    have hL1 : L+1≤D := (Nat.lt_pow_self (n:=L) (a:=2) (by decide)).trans_le h2L
    have hhigh : D<2*k^2*2^(L+1) := by
      by_contra HH
      have hh : 2*k^2*2^(L+1)≤D := le_of_not_gt HH
      have hm := Nat.le_findGreatest (P:=fun l=>2*k^2*2^l≤D) (m:=L+1) (n:=D) hL1 hh
      change L+1≤L at hm
      omega
    have he : 2*k^2*2^(L+1)=4*k^2*2^L := by rw [pow_succ 2 L]; ring
    have hDupper : D≤4*k^2*2^L := le_of_lt (hhigh.trans_eq he)
    obtain ⟨P,hP,hbal⟩ := actual_sign_partition_iteration H hk A (k*L)
    let q := ∏ i,P i
    have hq : q≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(hP i).1)
    have hqd : q.totalDegree≤D := (actual_sign_partition_degree hk L P (fun i=>(hP i).2)).trans hL
    refine ⟨q,hq,hqd,fun z hz=>?_⟩
    let F := A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)
    let s := fun i=> decide (0<MvPolynomial.eval z (P i))
    have hcard : F.card≤(polynomialSignCell A P s).card :=
      Finset.card_le_card (actual_component_subset_signCell A P z hz)
    have hsize : 2^(k*L)*F.card≤A.card := (Nat.mul_le_mul_left _ hcard).trans (hbal s)
    have hsizeR : (2:ℝ)^(k*L)*(F.card:ℝ)≤A.card := by exact_mod_cast hsize
    have hpow : (D:ℝ)^k≤((4*k^2:ℕ):ℝ)^k*(2:ℝ)^(k*L) := by
      have H := Nat.pow_le_pow_left hDupper k
      rw [mul_pow,←pow_mul,mul_comm L k] at H
      exact_mod_cast H
    change (F.card:ℝ)≤_
    apply (le_div_iff₀ hDpos).2
    calc
      _ ≤ (F.card:ℝ)*(((4*k^2:ℕ):ℝ)^k*(2:ℝ)^(k*L)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((4*k^2:ℕ):ℝ)^k*((2:ℝ)^(k*L)*(F.card:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsizeR (by positivity)

def partitionConstant (n : ℕ) : ℝ := ((4*(n+1)^2:ℕ):ℝ)^n

theorem partitionConstant_pos (n : ℕ) : 0<partitionConstant n := by unfold partitionConstant; positivity

theorem partitionConstant_mono_dim {k n : ℕ} (hk : k≤n) :
    ((4*k^2:ℕ):ℝ)^k≤partitionConstant n := by
  have hb : 4*k^2≤4*(n+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hA := Nat.pow_le_pow_left hb k
  have hp : 0<4*(n+1)^2 := by positivity
  have hB := Nat.pow_le_pow_right hp hk
  unfold partitionConstant
  exact_mod_cast hA.trans hB

/-- Exact named R163 polynomial partition statement, derived only from
the standard odd-map zero theorem. Uniform C_n and literal degree D. -/
theorem actual_polynomialPartitionBridge_of_odd_zero (H : FiniteOddZero) (n : ℕ) :
    PolynomialPartitionBridge n (partitionConstant n) := by
  classical
  intro k B D V hV A hk hD
  have hkn := actual_dimension_le_ambient hV.2.1
  obtain ⟨q,hq,hd,hbal⟩ := actual_polynomial_partition_from_bisectors
    (actual_polynomial_bisector_of_odd_zero H) (show 0<k by omega) (show 0<D by omega) A
  refine ⟨q,hq,hd,fun z hz=>(hbal z hz).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (partitionConstant_mono_dim hkn) (by positivity)) (by positivity)

end
end R163.Actual

namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

theorem actual_partition_constant_mono {n : ℕ} {C C' : ℝ}
    (hCC : C≤C') (h : PolynomialPartitionBridge n C) : PolynomialPartitionBridge n C' := by
  intro k B D V hV A hk hD
  obtain ⟨q,hq,hd,hbal⟩ := h k B D V hV A hk hD
  refine ⟨q,hq,hd,fun z hz=>(hbal z hz).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity)

theorem actual_component_constant_mono {n : ℕ} {C C' : ℝ}
    (hCC : C≤C') (h : ComponentCountBridge n C) : ComponentCountBridge n C' := by
  intro k B D W hk hB hD hW hd F hF hFE π q hq t
  obtain ⟨hf,hb⟩ := h k B D W hk hB hD hW hd F hF hFE π q hq t
  refine ⟨hf,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity)

/-- Remaining foundation premises after deriving actual polynomial
partition from the standard topological odd-map theorem, and after the
actual wall dimension and finite decomposition are proved separately.
Wall degree and the Barone–Basu component bound are still not discharged. -/
structure RemainingFoundations (n : ℕ) where
  oddZero : FiniteOddZero
  C : ℝ
  C_pos : 0<C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

def RemainingFoundations.completeHigher {n : ℕ} (G : RemainingFoundations n) :
    RemainingHigherGeometryBridges n :=
  ⟨max (partitionConstant n) G.C,
    G.C_pos.trans_le (le_max_right _ _),
    actual_partition_constant_mono (le_max_left _ _) (actual_polynomialPartitionBridge_of_odd_zero G.oddZero n),
    G.wall,actual_component_constant_mono (le_max_right _ _) G.components⟩

theorem actual_energy_epsilon_foundations (n : ℕ) (G : RemainingFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_remaining n G.completeHigher k ε hε

theorem actual_energy_log_foundations (n : ℕ) (G : RemainingFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_remaining n G.completeHigher k B hk hB

end
end R163.Actual
