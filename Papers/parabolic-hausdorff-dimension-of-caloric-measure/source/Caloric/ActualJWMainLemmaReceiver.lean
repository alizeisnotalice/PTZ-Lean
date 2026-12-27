import Caloric.ActualJWTwoCircleComparison
/-! Both original Main Lemma 1.3 comparison conclusions, reduced to
the actual local killed-disk Green/capacity estimates. The global
bounds genuinely follow by the previously established two-circle
stopped Wiener argument, with explicit finite poles. In particular
no global mass comparison or pole-at-infinity limit is a premise.
Source-only, pending the local analytic kernel inequalities. -/
noncomputable section
open scoped ENNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Metric MeasureTheory

theorem jw_small_far_disjoint {K G:Set (Spatial 2)}{r R:ℝ}
    (hrR:r<R)(hK:K⊆ball 0 r)(hG:G⊆(closedBall 0 R)ᶜ):Disjoint K G:=by
  apply Set.disjoint_left.mpr
  intro x hxK hxG
  exact hG hxG (Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp (hK hxK)).le.trans hrR.le))

/-- Comparison for the selected obstacle itself, from local
absorption comparison and local outer-circle return dominance. -/
theorem jw_actual_selected_mass_comparison
    {K B G:Set (Spatial 2)}(hK:IsClosed K)(hB:IsClosed B)(hG:IsClosed G)
    {r R:ℝ}(hr:0<r)(hrR:r<R)
    (hKsmall:K⊆ball 0 r)(hBsmall:B⊆ball 0 r)(hGfar:G⊆(closedBall 0 R)ᶜ)
    {c η:ℝ}(hc:0≤c)(hη:0<η)(hη1:η≤1)
    (hReturn:∀x∈sphere (0:Spatial 2) r,
      (harmonicMeasure (jwInsideDomain K R) x).restrict (sphere 0 R)≤
      (harmonicMeasure (jwInsideDomain B R) x).restrict (sphere 0 R))
    (hAbsorb:∀x∈sphere (0:Spatial 2) r,
      η≤jwHitProb (jwInsideDomain K R) K x)
    (hLocal:∀x∈sphere (0:Spatial 2) r,
      c*jwHitProb (jwInsideDomain K R) K x≤jwHitProb (jwInsideDomain B R) B x):
    ∀y∈jwOutsideDomain G r,
      c*jwHitProb (jwGlobalDomain K G) K y≤jwHitProb (jwGlobalDomain B G) B y:=by
  have hdK:=jw_small_far_disjoint hrR hKsmall hGfar
  have hdB:=jw_small_far_disjoint hrR hBsmall hGfar
  have h:=jw_actual_two_circle_comparison hK hB hG hK.measurableSet hB.measurableSet
    hr hrR hKsmall hBsmall hGfar hc (by norm_num:0≤(1:ℝ)) hη hη1 hReturn hAbsorb
    (fun x hx=>by simpa using hLocal x hx)
    (fun y hy=>by simp [hdK.eq_bot,hdB.eq_bot,jwHitProb])
  simpa using h

/-- Any unchanged Borel part of the exterior obstacle gains
harmonic measure. The same local exit-kernel dominance proves
this simultaneously for every such E. -/
theorem jw_actual_unchanged_mass_comparison
    {K B G E:Set (Spatial 2)}(hK:IsClosed K)(hB:IsClosed B)(hG:IsClosed G)
    (hE:MeasurableSet E)(hEG:E⊆G)
    {r R:ℝ}(hr:0<r)(hrR:r<R)
    (hKsmall:K⊆ball 0 r)(hBsmall:B⊆ball 0 r)(hGfar:G⊆(closedBall 0 R)ᶜ)
    {η:ℝ}(hη:0<η)(hη1:η≤1)
    (hReturn:∀x∈sphere (0:Spatial 2) r,
      (harmonicMeasure (jwInsideDomain K R) x).restrict (sphere 0 R)≤
      (harmonicMeasure (jwInsideDomain B R) x).restrict (sphere 0 R))
    (hAbsorb:∀x∈sphere (0:Spatial 2) r,
      η≤jwHitProb (jwInsideDomain K R) K x):
    ∀y∈jwOutsideDomain G r,
      jwHitProb (jwGlobalDomain K G) E y≤jwHitProb (jwGlobalDomain B G) E y:=by
  have hdK:Disjoint E K:=(jw_small_far_disjoint hrR hKsmall hGfar).symm.mono_left hEG
  have hdB:Disjoint E B:=(jw_small_far_disjoint hrR hBsmall hGfar).symm.mono_left hEG
  have h:=jw_actual_two_circle_comparison hK hB hG hE hE
    hr hrR hKsmall hBsmall hGfar (by norm_num:0≤(1:ℝ)) (by norm_num:0≤(1:ℝ))
    hη hη1 hReturn hAbsorb
    (fun x hx=>by simp [hdK.eq_bot,hdB.eq_bot,jwHitProb])
    (fun y hy=>le_rfl)
  simpa using h

#print axioms jw_actual_selected_mass_comparison
#print axioms jw_actual_unchanged_mass_comparison
end Caloric.Actual
