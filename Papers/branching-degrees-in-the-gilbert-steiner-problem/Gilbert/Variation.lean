import Gilbert.Network
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace GS.Network
variable {d : ℕ} (G : Network d)

def rename (f : Space d ≃ Space d) : Network d where
  n := G.n
  tail := fun j => f (G.tail j)
  head := fun j => f (G.head j)
  mass := G.mass
  positive := G.positive
  loopless j := fun eq => G.loopless j (f.injective eq)
  simple i j h := G.simple i j (by simpa using h)

theorem boundary_rename (f : Space d ≃ Space d) (x : Space d) :
    (G.rename f).boundary x = G.boundary (f.symm x) := by
  classical
  simp [boundary, rename, Finsupp.finset_sum_apply, Finsupp.single_apply,
    Equiv.apply_eq_iff_eq_symm_apply]

theorem swap_preserves_boundary {v w : Space d} (hv : G.boundary v = 0) (hw : G.boundary w = 0) :
    (G.rename (Equiv.swap v w)).boundary = G.boundary := by
  classical
  ext x
  rw [boundary_rename]
  by_cases hx : x = v
  · subst x; simpa using hw.trans hv.symm
  by_cases hy : x = w
  · subst x; simpa using hv.trans hw.symm
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- Replace v by w at every endpoint, permitting w=v. At a nearby generic w
this is the actual cost of the network under the vertex-swap competitor. -/
def movedPoint (v w x : Space d) : Space d := by classical exact if x = v then w else x

def localCost (p : ℝ) (v w : Space d) : ℝ :=
  ∑ j, G.mass j ^ p * ‖movedPoint v w (G.head j) - movedPoint v w (G.tail j)‖

theorem localCost_self (p : ℝ) (v : Space d) : G.localCost p v v = G.cost p := by
  classical
  have mv (x : Space d) : movedPoint v v x = x := by by_cases h : x = v <;> simp [movedPoint,h]
  simp [localCost, cost, mv]

theorem localCost_min (p : ℝ) (v : Space d) (ho : G.IsOptimal p) (hv : G.boundary v = 0) :
    IsLocalMin (G.localCost p v) v := by
  classical
  change ∀ᶠ w in 𝓝 v, G.localCost p v v ≤ G.localCost p v w
  have f (x : Space d) : ∀ᶠ w in 𝓝 v, (Equiv.swap v w) x = movedPoint v w x := by
    by_cases hx : x = v
    · simp [hx, movedPoint]
    filter_upwards [eventually_ne_nhds (Ne.symm hx)] with w hw
    simp [hx, movedPoint, Equiv.swap_apply_of_ne_of_ne hx (Ne.symm hw)]
  have out : ∀ᶠ w in 𝓝 v, G.boundary w = 0 := by
    have hclosed : IsClosed (G.boundary.support : Set (Space d)) := G.boundary.support.finite_toSet.isClosed
    have ev : ∀ᶠ w in 𝓝 v, w ∉ G.boundary.support := hclosed.isOpen_compl.mem_nhds (Finsupp.notMem_support_iff.mpr hv)
    exact ev.mono (fun _ h => Finsupp.notMem_support_iff.mp h)
  filter_upwards [out, Filter.eventually_all.mpr (fun j => f (G.head j)),
    Filter.eventually_all.mpr (fun j => f (G.tail j))] with w hw hh ht
  have h := ho (G.rename (Equiv.swap v w)) (G.swap_preserves_boundary hv hw)
  rw [localCost_self]
  simpa only [cost, rename, hh, ht, localCost] using h

/-- Differentiation of the true edge length, not the squared length. -/
theorem norm_path_deriv {f : ℝ → Space d} {u : Space d} {t : ℝ}
    (hf : HasDerivAt f u t) (hn : f t ≠ 0) :
    HasDerivAt (fun y => ‖f y‖) (⟪f t, u⟫ / ‖f t‖) t := by
  have hn' : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 hn')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp; ring

def pointSpeed (v dir x : Space d) : Space d := by classical exact if x = v then dir else 0

theorem moved_deriv (v dir x : Space d) :
    HasDerivAt (fun t : ℝ => movedPoint v (v+t • dir) x) (pointSpeed v dir x) 0 := by
  classical
  by_cases hx : x = v
  · simpa [movedPoint,pointSpeed,hx] using
      ((hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const dir))
  · simpa [movedPoint,pointSpeed,hx] using (hasDerivAt_const (0 : ℝ) x)

theorem balance_directional (p : ℝ) {v : Space d} (ho : G.IsOptimal p)
    (hv : G.boundary v = 0) (dir : Space d) :
    (∑ j, G.mass j ^ p * (⟪G.head j - G.tail j,
        pointSpeed v dir (G.head j) - pointSpeed v dir (G.tail j)⟫ / ‖G.head j - G.tail j‖)) = 0 := by
  classical
  have moved0 (x : Space d) : movedPoint v (v+(0:ℝ) • dir) x = x := by
    by_cases h : x = v <;> simp [movedPoint,h]
  have hder j := (moved_deriv v dir (G.head j)).sub (moved_deriv v dir (G.tail j))
  have he (j : Fin G.n) := norm_path_deriv (hder j) (by
    simpa only [moved0, ne_eq, sub_eq_zero] using (G.loopless j).symm)
  simp only [moved0] at he
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => (he j).const_mul (G.mass j ^ p))
  have hmin := G.localCost_min p v ho hv
  have hc : ContinuousAt (fun t : ℝ => v + t • dir) 0 := by fun_prop
  have hpath : IsLocalMin (fun t : ℝ => G.localCost p v (v+t • dir)) 0 := by
    have hc' : Tendsto (fun t : ℝ => v+t • dir) (𝓝 0) (𝓝 v) := by simpa using hc.tendsto
    change ∀ᶠ t : ℝ in 𝓝 0, G.localCost p v (v+0 • dir) ≤ _
    simpa only [zero_smul, add_zero] using hc'.eventually (show ∀ᶠ w in 𝓝 v, G.localCost p v v ≤ G.localCost p v w from hmin)
  exact hpath.hasDerivAt_eq_zero hsum
end GS.Network
