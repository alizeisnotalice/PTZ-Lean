import Gilbert.TreeCuts
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d k : ℕ} (G : Network d) (z : Space d) (x : Fin k → Space d) (m : Fin k → ℝ)

def sinkBoundary : Space d →₀ ℝ :=
  ∑ i, m i • (Finsupp.single (x i) 1-Finsupp.single z 1)

/-- Kernel of the cycle-to-calibration construction: no hidden hypothesis of
optimality, path uniqueness, or integral splitting. A finite independent graph
with the stated divergence has a genuine unsplit, edge-by-edge sink routing. -/
noncomputable def routing_of_injective (inj : G.IncidenceInjective)
    (hz : G.IsOnlySource z) (hx : ∀ i,0<G.boundary (x i)) (hbound : G.boundary = sinkBoundary z x m) :
    Routing G k z x m := by
  classical
  have paths : ∀ i, ∃ w : Fin G.n→ℝ,(∀ j,0≤w j) ∧ G.divergence w=Finsupp.single (x i) 1-Finsupp.single z 1 :=
    fun i => G.reachable_sink hz (hx i)
  choose w wn hw using paths
  have integ (i : Fin k) := G.unit_integral inj (w i) (wn i) (hw i)
  let S (j : Fin G.n) := Finset.univ.filter (fun i => w i j=1)
  have hdiv : G.divergence (fun j => ∑ i,m i*w i j) = G.divergence G.mass := by
    rw [G.original_divergence,hbound]
    unfold divergence sinkBoundary
    simp only [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [←Finset.smul_sum]; change m i • G.divergence (w i) = _; rw [hw]
  have flows := G.divergence_of_same inj _ _ hdiv
  refine ⟨S,?_,?_⟩
  · intro j
    have := congrFun flows j
    rw [←this,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    rcases integ i j with h|h <;> simp [h]
  · intro i
    rw [←hw]
    unfold divergence
    apply Finset.sum_congr rfl; intro j _
    rcases integ i j with h|h <;> simp [S,h,delta]
end GS.Network
