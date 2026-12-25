import R411.ChanGlobalRefine
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def chanRootA (d:ℕ) (i:Fin (d+3)) : DVec d :=
  if h:i.val < d then EuclideanSpace.single ⟨i.val,h⟩ 1 else
    (WithLp.equiv 2 _).symm (fun _=> -1)
def chanRootC (d:ℕ) (i:Fin (d+3)) : ℝ :=
  if i.val < d then 3 else 3*d

lemma chanRoot_mem_iff (d:ℕ) (x:DVec d) :
    x∈geometryPolytope (chanRootA d) (chanRootC d) ↔
      (∀ j:Fin d,-3 ≤ x j) ∧ (∑ j,x j) ≤ 3*(d:ℝ) := by
  constructor
  · intro h
    constructor
    · intro j
      have H:=h (⟨j.val,by omega⟩ : Fin (d+3))
      simp [chanRootA,chanRootC,j.isLt,EuclideanSpace.inner_single_left] at H
      linarith
    · have H:=h (⟨d,by omega⟩ : Fin (d+3))
      simp [chanRootA,chanRootC,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_neg_distrib] at H
      linarith
  · rintro ⟨hC,hS⟩ i
    by_cases hi:i.val < d
    · simp [chanRootA,chanRootC,hi,EuclideanSpace.inner_single_left]
      linarith [hC ⟨i.val,hi⟩]
    · simp [chanRootA,chanRootC,hi,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_neg_distrib]
      linarith

lemma chanRootA_nonzero {d:ℕ} (hd:0 < d) (j:Fin (d+3)) : chanRootA d j≠0 := by
  unfold chanRootA
  split_ifs with h
  · intro H
    have E := congrArg (fun x:DVec d=>x ⟨j.val,h⟩) H
    simp [EuclideanSpace.single_apply] at E
  · intro H
    have E := congrArg (fun x:DVec d=>x ⟨0,hd⟩) H
    norm_num at E

lemma chanRoot_contains_bounded {d:ℕ} (x:DVec d) (hx:∀ j,|x j| ≤ 2) :
    x∈geometryPolytope (chanRootA d) (chanRootC d) := by
  apply (chanRoot_mem_iff d x).mpr
  constructor
  · intro j
    linarith [(abs_le.mp (hx j)).1]
  · have H : (∑ j:Fin d,x j) ≤ ∑ j:Fin d,(2:ℝ) :=
      Finset.sum_le_sum (fun j _=>(abs_le.mp (hx j)).2)
    simp [nsmul_eq_mul] at H
    linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma chanRoot_interior (d:ℕ) :
    (interior (geometryPolytope (chanRootA d) (chanRootC d))).Nonempty := by
  have hSub : Metric.ball (0:DVec d) 1⊆geometryPolytope (chanRootA d) (chanRootC d) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact chanRoot_contains_bounded x (fun j=>(honzikCoordinate_norm_le x j).trans (by linarith))
  exact ⟨0,interior_maximal hSub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩

lemma chanRoot_bounded {d:ℕ} (hd:0 < d) :
    ∃ R:ℝ,∀ x∈geometryPolytope (chanRootA d) (chanRootC d),‖x‖ ≤ R := by
  refine ⟨Real.sqrt ((d:ℝ)*(6*(d:ℝ))^2),?_⟩
  intro x hx
  obtain ⟨hL,hU⟩:=(chanRoot_mem_iff d x).mp hx
  have hdR:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hAbs (j:Fin d):|x j| ≤ 6*(d:ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith [hL j]
    · have H:(∑ k∈(Finset.univ:Finset (Fin d)).erase j,(-3:ℝ)) ≤ 
          ∑ k∈(Finset.univ:Finset (Fin d)).erase j,x k :=
        Finset.sum_le_sum (fun k _=>hL k)
      have hE:=Finset.sum_erase_add (Finset.univ:Finset (Fin d)) (fun k=>x k) (Finset.mem_univ j)
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_sub hd,Nat.cast_one] at H
      linarith
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j:Fin d,(6*(d:ℝ))^2 := Finset.sum_le_sum (fun j _=>by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hAbs j) 2)
    _=_ := by simp [nsmul_eq_mul]

def chanRootPartition {d:ℕ} (hd:0 < d) {Q:Type} [Fintype Q] [Nonempty Q]
    (y:Q→DVec d) (hy:∀ a j,|y a j| ≤ 2) : ChanPartitionCells d (d+3) Q y where
  I:=Unit
  instI:=inferInstance
  a:=fun _=>chanRootA d
  c:=fun _=>chanRootC d
  hA:=fun _=>chanRootA_nonzero hd
  hInt:=fun _=>chanRoot_interior d
  hBound:=fun _=>chanRoot_bounded hd
  path:=fun _=>()
  hSurj:=fun i=>⟨Classical.choice inferInstance,Subsingleton.elim _ _⟩
  hMem:=fun a=>chanRoot_contains_bounded _ (hy a)
  hDisj:=fun i j h=>False.elim (h (Subsingleton.elim _ _))

end
end R411
