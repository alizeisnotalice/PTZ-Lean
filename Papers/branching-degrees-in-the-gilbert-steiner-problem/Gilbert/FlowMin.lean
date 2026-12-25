import Gilbert.TreeRouting
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Set
namespace GS.Network
variable {d : ℕ} (G : Network d)
def edgeLength (j : Fin G.n) : ℝ := ‖G.head j-G.tail j‖
lemma edgeLength_pos (j : Fin G.n) : 0<G.edgeLength j := norm_pos_iff.mpr (sub_ne_zero.mpr (G.loopless j).symm)
def weightedCost (p : ℝ) (w : Fin G.n → ℝ) := ∑ j,w j^p * G.edgeLength j
lemma weightedCost_mass (p : ℝ) : G.weightedCost p G.mass = G.cost p := rfl
lemma cont_cost {p : ℝ} (hp : 0<p) : Continuous (G.weightedCost p) := by
  unfold weightedCost
  apply continuous_finset_sum
  intro i _
  exact (Real.continuous_rpow_const hp.le |>.comp (continuous_apply i)).mul continuous_const

lemma closed_divergence : IsClosed {w : Fin G.n → ℝ | G.divergence w=G.boundary} := by
  classical
  have id : {w : Fin G.n → ℝ | G.divergence w=G.boundary} =
      ⋂ x : Space d, {w : Fin G.n → ℝ | (G.divergence w) x=G.boundary x} := by
    ext w; simp only [Set.mem_setOf_eq,Set.mem_iInter,Finsupp.ext_iff]
  rw [id]; apply isClosed_iInter; intro x; apply isClosed_eq _ continuous_const
  simp only [divergence,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)

/-- For any one competitor, minimize just over its own nonnegative edge loads,
with exactly the same boundary. This needs no a priori existence of a globally
optimal geometric network. Compactness comes from a cost sublevel and the true
positive euclidean lengths of the finitely many edges. -/
theorem exists_load_minimizer {p : ℝ} (hp : 0<p) :
    ∃ w : Fin G.n → ℝ, (∀ j,0≤w j) ∧ G.divergence w=G.boundary ∧
      ∀ u : Fin G.n → ℝ, (∀ j,0≤u j) → G.divergence u=G.boundary → G.weightedCost p w ≤ G.weightedCost p u := by
  classical
  let A := Set.Ici (0 : Fin G.n→ℝ) ∩ {w | G.divergence w=G.boundary} ∩ {w | G.weightedCost p w ≤ G.cost p}
  have closed : IsClosed A := (isClosed_Ici.inter G.closed_divergence).inter (isClosed_le (G.cont_cost hp) continuous_const)
  let M (j : Fin G.n) := (G.cost p/G.edgeLength j)^(1/p)
  have incl : A ⊆ Set.Icc 0 M := by
    intro w hw
    obtain ⟨⟨wn,div⟩,cost⟩ := hw
    refine ⟨wn,fun j => ?_⟩
    have q : w j^p*G.edgeLength j ≤ G.weightedCost p w := Finset.single_le_sum
      (fun i _ => mul_nonneg (Real.rpow_nonneg (wn i) _) (G.edgeLength_pos i).le) (Finset.mem_univ j)
    have h := (le_div_iff₀ (G.edgeLength_pos j)).mpr (q.trans cost)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (wn j) _) h (le_of_lt (one_div_pos.mpr hp))
    rwa [←Real.rpow_mul (wn j),mul_one_div_cancel hp.ne',Real.rpow_one] at h'
  have hcompact := isCompact_Icc.of_isClosed_subset closed incl
  have hmass : G.mass∈A := ⟨⟨(fun i => (G.positive i).le),G.original_divergence⟩,(G.weightedCost_mass p).le⟩
  obtain ⟨w,⟨⟨wn,wb⟩,wc⟩,hw⟩ := hcompact.exists_isMinOn ⟨_,hmass⟩ (G.cont_cost hp).continuousOn
  refine ⟨w,wn,wb,?_⟩
  intro u un ub
  by_cases h : G.weightedCost p u≤G.cost p
  · exact hw ⟨⟨un,ub⟩,h⟩
  · exact wc.trans (le_of_not_ge h)
end GS.Network
