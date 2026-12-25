import Gilbert.Split
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace GS.Network
variable {d : ℕ} (G : Network d)

/-- Weighted *outward* unit vector of an edge incident to v, or zero otherwise. -/
def pull (p : ℝ) (v : Space d) (j : Fin G.n) : Space d := by
  classical exact if G.tail j = v then (G.mass j^p / ‖G.head j-G.tail j‖) • (G.head j-G.tail j)
    else if G.head j = v then -(G.mass j^p / ‖G.head j-G.tail j‖) • (G.head j-G.tail j) else 0

def totalPull (p : ℝ) (v : Space d) (I : Finset (Fin G.n)) : Space d := ∑ j ∈ I, G.pull p v j

theorem movedOn_deriv (I : Finset (Fin G.n)) (v u x : Space d) (j : Fin G.n) :
    HasDerivAt (fun t : ℝ => moveOn I v (v+t • u) j x)
      (if j ∈ I then pointSpeed v u x else 0) 0 := by
  by_cases h : j ∈ I
  · simpa [moveOn,h] using moved_deriv v u x
  · simpa [moveOn,h] using hasDerivAt_const (0:ℝ) x

theorem split_deriv (I : Finset (Fin G.n)) (v u : Space d) (p : ℝ) :
    HasDerivAt (fun t : ℝ => G.splitBaseCost I v (v+t • u) p) (-⟪G.totalPull p v I,u⟫) 0 := by
  classical
  have at0 (j : Fin G.n) (x : Space d) : moveOn I v (v+(0:ℝ) • u) j x = x := by
    by_cases h : j ∈ I <;> by_cases hx : x=v <;> simp [moveOn,movedPoint,h,hx]
  have per (j : Fin G.n) : HasDerivAt
      (fun t : ℝ => G.mass j ^ p * ‖moveOn I v (v+t • u) j (G.head j) - moveOn I v (v+t • u) j (G.tail j)‖)
      (if j ∈ I then -⟪G.pull p v j, u⟫ else 0) 0 := by
    have diff := (G.movedOn_deriv I v u (G.head j) j).sub (G.movedOn_deriv I v u (G.tail j) j)
    have hn : moveOn I v (v+(0:ℝ) • u) j (G.head j) - moveOn I v (v+(0:ℝ) • u) j (G.tail j) ≠ 0 := by
      rw [at0,at0,sub_ne_zero]; exact (G.loopless j).symm
    have hh := (norm_path_deriv diff hn).const_mul (G.mass j ^ p)
    simp only [at0] at hh
    convert hh using 1
    by_cases hj : j ∈ I <;> by_cases ht : G.tail j = v <;> by_cases hd : G.head j = v <;>
      first | exact ((G.loopless j) (ht.trans hd.symm)).elim
            | simp only [pull,pointSpeed,if_pos,if_neg,hj,ht,hd,ite_true,ite_false,zero_sub,sub_zero,sub_self,inner_zero_right,inner_zero_left,neg_zero,zero_div,mul_zero,real_inner_smul_left,inner_neg_right] <;> ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => per j)
  convert hsum using 1
  simp only [totalPull,sum_inner, ← Finset.sum_neg_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem split_directional (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) (u : Space d) :
    ⟪G.totalPull p v I, u⟫ ≤ |G.netIn I v| ^ p * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  let c := |G.netIn I v| ^ p * ‖u‖
  let F (t : ℝ) := G.splitBaseCost I v (v+t • u) p + t*c
  have hd : HasDerivAt F (-⟪G.totalPull p v I,u⟫ + c) 0 := by
    exact (G.split_deriv I v u p).add (by simpa using (hasDerivAt_id (0:ℝ)).mul_const c)
  have hmin : ∀ᶠ t : ℝ in 𝓝[>] 0, F 0 ≤ F t := by
    filter_upwards [G.fresh_ray v u hu, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t h ht
    change 0 < t at ht
    have rel := G.split_cost I v (v+t • u) h.1 h.2 p opt
    change G.cost p ≤ G.splitBaseCost I v (v+t • u) p + |G.netIn I v|^p*‖v+t • u-v‖ at rel
    simpa [F,c,splitBaseSelf,add_sub_cancel_left,norm_smul, abs_of_pos ht, Real.norm_eq_abs,mul_left_comm,mul_assoc] using rel
  have hh : 0 ≤ -⟪G.totalPull p v I,u⟫ + c := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [hmin, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t h ht
    simpa only [zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr h)
  change ⟪G.totalPull p v I,u⟫ ≤ c
  linarith

/-- Equation (2.1) of the paper, for arbitrary subsets of incident edges, at any
vertex of any optimal finite graph, including terminal vertices. -/
theorem split_test (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
    ‖G.totalPull p v I‖ ≤ |G.netIn I v| ^ p := by
  have h := G.split_directional p opt v I (G.totalPull p v I)
  rw [real_inner_self_eq_norm_sq] at h
  have pos := Real.rpow_nonneg (abs_nonneg (G.netIn I v)) p
  nlinarith [sq_nonneg (‖G.totalPull p v I‖ - |G.netIn I v|^p)]

end GS.Network
