import R324.ActualDyadicTailIdentity
import R324.ActualBlockErrorJump
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_physical_short_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,(2:ℝ)^j≤u i)(hV:∀i∈S,v i≤(2:ℝ)^(j+1))(hUV:∀i∈S,u i≤v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (u i) (v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hR2:(2:ℝ)^(j+1)=2*R:=by unfold R;rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
  let U:=fun i=>u i/R
  let V:=fun i=>v i/R
  have hD:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (U i) (V i)):=by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1:R*t∈Set.Ioc (u i) (v i):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht.2⟩
    have h2:R*t∈Set.Ioc (u k) (v k):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht'.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht'.2⟩
    exact Set.disjoint_left.mp (hDis hi hk hik) h1 h2
  have hh:=actual_short_euclidean_shell_bound hmK hmf j x S U V
    (fun i hi=>(le_div_iff₀ hR).2 (by simpa using hU i hi))
    (fun i hi=>(div_le_iff₀ hR).2 ((hV i hi).trans_eq hR2))
    (fun i hi=>div_le_div_of_nonneg_right (hUV i hi) hR.le) hD
  have he:∀t:ℝ,R*(t/R)=t:=fun t=>by field_simp
  change ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*U i) (R*V i) x‖^2)≤_ at hh
  simpa only [U,V,he] using hh

def radialShortError (K:Circle→ℂ)(f:Plane→ℂ)(r:ℝ)(x:Plane):ℂ:=
  euclideanPlaneAnnulus K f ((2:ℝ)^(dyadicFloor r)) r x

lemma radialShortError_one {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    {r:ℝ}(hr:0<r)(x:Plane):
    ENNReal.ofReal (‖radialShortError K f r x‖^2)≤spatialCircularEnergy K ((2:ℝ)^(dyadicFloor r)) f x:=by
  have hB:=dyadicFloor_bounds hr
  simpa [radialShortError] using actual_physical_short_shell_bound hmK hmf (dyadicFloor r) x ({()}:Finset Unit)
    (fun _=>(2:ℝ)^(dyadicFloor r)) (fun _=>r) (fun _ _=>le_rfl) (fun _ _=>hB.2.le)
    (fun _ _=>hB.1) (by intro i hi j hj hn;exact False.elim (hn (Subsingleton.elim _ _)))

theorem actual_shortError_jump_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞)≤
      5*∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteBlock_jump_bound a k hk S hS (fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x)
    (fun i=>radialShortError_one hmK hmf (hr0 i) x) _ hlam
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
  exact actual_physical_short_shell_bound hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324
