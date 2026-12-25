import R136.BVUpperFiniteDensity
import R136.BVDenseSuperlevels
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- A genuine finite-perimeter dense family of thresholds, all of whose
actual traces are jointly defined Hausdorff-almost everywhere. -/
theorem actualBV_dense_level_traces_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a<b→∃ i:RationalInterval,a<t i ∧ t i<b) ∧
      ∀ᵐ x ∂μH[(n:ℝ)],∀ i:RationalInterval,
        strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
        strongApproxValue (superlevelIndicator u (t i)) x 1 ∨
        ∃ e:BVSpace (n+1),‖e‖=1 ∧ Tendsto (fun r:ℝ=>
          posBallAvg (stepError (superlevelIndicator u (t i)) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  have H(i:RationalInterval):∃ t:ℝ,(i.1.1:ℝ)<t ∧ t<(i.1.2:ℝ) ∧
      Nonempty (PolarGradient univ (superlevelIndicator u t)):=
    actualBV_goodLevel_in_interval hu G (by exact_mod_cast i.2)
  choose t ht1 ht2 hG using H
  refine ⟨t,?_,?_⟩
  · intro a b hab
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hab
    obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hq2
    let i:RationalInterval:=⟨(q,r),by exact_mod_cast hr1⟩
    exact ⟨i,hq1.trans (ht1 i),(ht2 i).trans hr2⟩
  apply ae_all_iff.mpr
  intro i
  let E:Set (BVSpace (n+1)):={x|t i<u x}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have he:superlevelIndicator u (t i)=setIndicator E:=by
    funext x
    unfold superlevelIndicator setIndicator E
    by_cases hx:t i<u x <;> simp [hx]
  obtain ⟨Gi⟩:=hG i
  rw [he] at Gi ⊢
  exact actual_perimeter_traces_hausdorff_ae hn hE Gi

end
end R136
