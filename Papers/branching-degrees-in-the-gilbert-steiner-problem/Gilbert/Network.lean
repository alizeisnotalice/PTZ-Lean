import Mathlib

/-! A network is a finite oriented simple graph on geometric vertices, with
strictly positive edge masses. Its boundary is an actual finitely supported signed
atomic measure. No restriction to tree topologies, or to stars, is imposed on competitors. -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
structure Network (d : ℕ) where
  n : ℕ
  tail : Fin n → Space d
  head : Fin n → Space d
  mass : Fin n → ℝ
  positive : ∀ j, 0 < mass j
  loopless : ∀ j, tail j ≠ head j
  simple : ∀ i j, (tail i = tail j ∧ head i = head j ∨ tail i = head j ∧ head i = tail j) → i = j

namespace Network
variable {d : ℕ} (G : Network d)
def boundary : Space d →₀ ℝ := ∑ j, (Finsupp.single (G.head j) (G.mass j) - Finsupp.single (G.tail j) (G.mass j))

def cost (p : ℝ) : ℝ := ∑ j, G.mass j ^ p * ‖G.head j - G.tail j‖

def IsOptimal (p : ℝ) : Prop := ∀ G' : Network d, G'.boundary = G.boundary → G.cost p ≤ G'.cost p

def degree (v : Space d) : ℕ := by classical exact (Finset.univ.filter (fun j => G.tail j = v ∨ G.head j = v)).card

def IsBranch (v : Space d) : Prop := G.boundary v = 0 ∧ 3 ≤ G.degree v

def IsOnlySource (v : Space d) : Prop := G.boundary v < 0 ∧ ∀ x, x ≠ v → 0 ≤ G.boundary x

def IsSingleSourceStar (z v : Space d) : Prop :=
  G.IsOnlySource z ∧ G.IsBranch v ∧ z ≠ v ∧ (∃ j, G.tail j = z ∧ G.head j = v) ∧
    ∀ j, (G.tail j = z ∧ G.head j = v) ∨ (G.tail j = v ∧ G.head j ≠ z)

def outgoingMasses (v : Space d) : Finset ℝ := by classical exact
  ((Finset.univ.filter fun j => G.tail j = v).image G.mass)

def restricted (v : Space d) (H : Option ℕ) (R : Option ℝ) : Prop :=
  (∀ h ∈ H, (G.outgoingMasses v).card ≤ h) ∧
  ∀ r ∈ R, ∀ m ∈ G.outgoingMasses v, ∀ m' ∈ G.outgoingMasses v, m ≤ r * m'

lemma cost_nonneg (p : ℝ) : 0 ≤ G.cost p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (G.positive j).le _) (norm_nonneg _)

/-- Pairing any scalar potential with the true atomic boundary telescopes along all edges. -/
theorem test_boundary (φ : Space d → ℝ) :
    Finsupp.linearCombination ℝ φ G.boundary =
    ∑ j, G.mass j * (φ (G.head j) - φ (G.tail j)) := by
  simp [boundary, map_sum, Finsupp.linearCombination_single, smul_eq_mul, mul_sub]

end Network

/-! A forest routed from one source has edge-by-edge sink sets. The condition below
uses the incidence/divergence of each indicator unit flow, not an inequality or
assumption of global optimality. -/
structure Routing {d : ℕ} (G : Network d) (k : ℕ) (z : Space d)
    (x : Fin k → Space d) (m : Fin k → ℝ) where
  downstream : Fin G.n → Finset (Fin k)
  flow : ∀ j, G.mass j = ∑ i ∈ downstream j, m i
  incidence : ∀ i, (∑ j : Fin G.n, if i ∈ downstream j then
    (Finsupp.single (G.head j) (1 : ℝ) - Finsupp.single (G.tail j) (1 : ℝ)) else 0) =
    Finsupp.single (x i) 1 - Finsupp.single z 1

namespace Routing
variable {d k : ℕ} {G : Network d} {z : Space d} {x : Fin k → Space d} {m : Fin k → ℝ}
theorem potential_identity (r : Routing G k z x m) (i : Fin k) (φ : Space d → ℝ) :
    (∑ j : Fin G.n, if i ∈ r.downstream j then φ (G.head j) - φ (G.tail j) else 0) =
    φ (x i) - φ z := by
  have h := congrArg (Finsupp.linearCombination ℝ φ) (r.incidence i)
  simpa [map_sum, apply_ite, Finsupp.linearCombination_single] using h

/-- The vector-flow calibration lower bound, for arbitrary finite routed competitors. -/
theorem calibration (r : Routing G k z x m) (e : Fin k → Space d) (p : ℝ)
    (subset_test : ∀ I : Finset (Fin k), ‖∑ i ∈ I, m i ^ p • e i‖ ≤ (∑ i ∈ I, m i) ^ p) :
    ∑ i, m i ^ p * ⟪e i, x i - z⟫ ≤ G.cost p := by
  classical
  have piece (i : Fin k) : m i ^ p * ⟪e i, x i - z⟫ =
      ∑ j : Fin G.n, if i ∈ r.downstream j then m i ^ p * ⟪e i, G.head j - G.tail j⟫ else 0 := by
    simpa only [inner_sub_right, mul_sub, sub_mul] using (r.potential_identity i (fun v => m i ^ p * ⟪e i, v⟫)).symm
  rw [Finset.sum_congr rfl (fun i _ => piece i), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ = ⟪∑ i ∈ r.downstream j, m i ^ p • e i, G.head j - G.tail j⟫ := by rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ ‖∑ i ∈ r.downstream j, m i ^ p • e i‖ * ‖G.head j - G.tail j‖ := real_inner_le_norm _ _
    _ ≤ _ := by rw [r.flow j]; exact mul_le_mul_of_nonneg_right (subset_test _) (norm_nonneg _)

end Routing
end GS
