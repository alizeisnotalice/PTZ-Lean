import R411.LevelSquareEnvelope
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Prefix intersection is computed in the original common Fourier frame;
the level masks themselves need not be nested. -/
def hierarchyPrefix {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j) : ∀ j,I j→Set (DVec n)
  | 0, _ => univ
  | j+1, i =>P (j+1) i∩hierarchyPrefix P par j (par j i)

lemma hierarchyPrefix_measurable {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (j : ℕ) (i : I j) :
    MeasurableSet (hierarchyPrefix P par j i) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih => exact (hP (j+1) i).inter (ih (par j i))

lemma hierarchyPrefix_subset {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hroot : ∀ i,P 0 i=univ) (j : ℕ) (i : I j) : hierarchyPrefix P par j i⊆P j i := by
  cases j with
  | zero => rw [hroot]; exact subset_univ _
  | succ j=>exact Set.inter_subset_left

def hierarchyInput {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I j) : ActualL2 n :=
  actualFourierProjection (hierarchyPrefix P par j i) (hierarchyPrefix_measurable P par hP j i) u

def hierarchyEdge {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) : ActualL2 n :=
  actualFourierProjection (hierarchyPrefix P par j (par j i)\P (j+1) i)
    ((hierarchyPrefix_measurable P par hP j _).diff (hP (j+1) i)) u

lemma hierarchyInput_succ {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) :
    hierarchyInput P par hP u (j+1) i =
      actualFourierProjection (P (j+1) i) (hP (j+1) i) (hierarchyInput P par hP u j (par j i)) := by
  unfold hierarchyInput
  rw [actualFourierProjection_inter]
  rfl

lemma hierarchyEdge_eq_sub {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) :
    hierarchyEdge P par hP u j i =
      hierarchyInput P par hP u j (par j i)-hierarchyInput P par hP u (j+1) i := by
  unfold hierarchyEdge hierarchyInput
  exact (actualProjection_sub_inter (hierarchyPrefix P par j (par j i)) (P (j+1) i) (hierarchyPrefix_measurable P par hP j _) (hP (j+1) i) u).symm

lemma hierarchy_pathInput {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n)
    (path : ∀ j,I j) (hpath : ∀ j,par j (path (j+1))=path j) (j : ℕ) :
    pathInput (fun k=>actualFourierProjection (P k (path k)) (hP k (path k))) u j =
      hierarchyInput P par hP u j (path j) := by
  induction j with
  | zero => exact (actualFourierProjection_univ u).symm
  | succ j ih =>
    rw [pathInput,ih,hierarchyInput_succ,hpath j]

lemma hierarchy_pathResidual {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n)
    (path : ∀ j,I j) (hpath : ∀ j,par j (path (j+1))=path j) (j : ℕ) :
    pathResidual (fun k=>actualFourierProjection (P k (path k)) (hP k (path k))) u j =
      hierarchyEdge P par hP u j (path (j+1)) := by
  unfold pathResidual
  rw [hierarchy_pathInput P par hP u path hpath j,
    hierarchyEdge_eq_sub,hierarchyInput_succ,hpath j]

/-- Physical directional Hilbert family receiver from a real hierarchy of
level masks, coherent paths and a representative at each edge. The sole
geometric locality assumption is actual frequency sign equality away from
each child mask. No assumed maximal-family estimate enters. -/
theorem actual_hilbert_hierarchy_L2 {n : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (v : V→DVec n) (w : ∀ j,I j→DVec n)
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (hroot : ∀ i,P 0 i=univ)
    (path : V→∀ j,I j) (hpath : ∀ a j,par j (path a (j+1))=path a j)
    (hleaf : ∀ a,P D (path a D)=∅)
    (hloc : ∀ a j, j<D → ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉P (j+1) (path a (j+1)) →
      (actualHilbertSymbol (v a)).m ξ=(actualHilbertSymbol (w (j+1) (path a (j+1)))).m ξ)
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : V,‖actualFourierMultiplier (actualHilbertSymbol (v a)) u x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖)^2) := by
  let g (j : ℕ) (i : I (j+1)) := actualFourierMultiplier (actualHilbertSymbol (w (j+1) i))
      (hierarchyEdge P par hP u j i)
  let T (a : V) := actualFourierMultiplier (actualHilbertSymbol (v a)) u
  let pick (a : V) (j : ℕ) := path a (j+1)
  let B (j : ℕ) := Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖
  have hPath (a : V) : T a=∑ j∈Finset.range D,g j (pick a j) := by
    let Q (j : ℕ) := P j (path a j)
    let m (j : ℕ) := if j≤D then actualHilbertSymbol (w j (path a j)) else actualHilbertSymbol (v a)
    have hQ : ∀ j,MeasurableSet (Q j) := fun j=>hP j _
    have hloc' (j : ℕ) : ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉Q (j+1) →
      (actualHilbertSymbol (v a)).m ξ=(m (j+1)).m ξ := by
      by_cases hj : j<D
      · simpa only [m,if_pos (by omega : j+1≤D)] using hloc a j hj
      · simp [m,show ¬j+1≤D by omega]
    have H := actual_physical_telescope (actualHilbertSymbol (v a)) Q hQ m hloc' u hD (hleaf a)
    change actualFourierMultiplier (actualHilbertSymbol (v a)) u=_
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [m,if_pos (by have := Finset.mem_range.mp hj; omega : j+1≤D)]
    change actualFourierMultiplier (actualHilbertSymbol (w (j+1) (path a (j+1))))
      (pathResidual (fun k=>actualFourierProjection (P k (path a k)) (hP k (path a k))) u j)=_
    rw [hierarchy_pathResidual P par hP u (path a) (hpath a) j]
  have hE (j : ℕ) (hj : j<D) : (∑ i : I (j+1),‖g j i‖^2)≤(B j)^2 := by
    calc
      _ ≤ ∑ i : I (j+1),‖hierarchyEdge P par hP u j i‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have H := actualFourierMultiplier_norm_le (actualHilbertSymbol (w (j+1) i)) (hierarchyEdge P par hP u j i)
        change ‖g j i‖≤1*‖hierarchyEdge P par hP u j i‖ at H
        rw [one_mul] at H
        gcongr
      _ ≤ ((b*L j:ℕ):ℝ)*‖u‖^2 :=
        actual_prefix_edge_energy (P j) (hierarchyPrefix P par j) (hP j)
          (hierarchyPrefix_measurable P par hP j) (hierarchyPrefix_subset P par hroot j)
          (P (j+1)) (hP (j+1)) (par j) (L j) b (hcross j hj) (hbranch j hj) u
      _ = _ := by unfold B; rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact actual_level_max_bound (I:=fun j=>I (j+1)) D T g pick hPath B (fun j=>by unfold B; positivity) hE

end
end R411
