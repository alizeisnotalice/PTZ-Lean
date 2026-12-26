import R324.ActualShortDisjointLp
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
theorem actual_shortError_abs_variation_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){q:ℝ}(hq:2≤q):
    (finiteVariationPower (fun i=>radialShortError K f (r i) x) q)^(2/q)≤
      5*∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteVariationSquared_family_bound a hq
  intro W hW
  apply finiteBlock_path_square_budget a k hk S hS (fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)
    (fun i=>radialShortError_abs_one hmK hmf (hr0 i) x) _ W hW
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_short_physical_shell_abs_square hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
theorem actual_shortError_abs_jump_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞)≤
      5*∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteBlock_jump_bound a k hk S hS (fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)
    (fun i=>radialShortError_abs_one hmK hmf (hr0 i) x) _ hlam
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_short_physical_shell_abs_square hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324
