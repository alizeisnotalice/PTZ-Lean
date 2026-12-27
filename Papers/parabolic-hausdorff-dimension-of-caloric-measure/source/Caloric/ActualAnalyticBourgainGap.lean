import Caloric.ActualBourgainGap
import Caloric.ActualSourceAnalyticBounded

/-! Actual analytic regular-nearly-everywhere class for the printed
corollary. The supremum is taken over genuine analytic PWB representing
measures with their true essential-boundary embedding, rather than
assuming that all stochastic measures in all unbounded domains have
already been identified with analytic PWB measures. The actual
bounded witness from Theorem 2 belongs to this class and yields the
strict upper bound for the optimal gap. The harmonic planar comparison
is a distinct Jones--Wolff obligation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Filter Metric

def bgAnalyticEligible {n:ℕ} (Ω:Set (SpaceTime n)):Prop :=
  ∃F:Set (SpaceTime n),bgAnalyticallyHeatPolar F ∧
    ∀q:bgEssentialBoundary Ω,q.val∉F→bgAnalyticRegularAt Ω q

def bgAnalyticDimension (n:ℕ):ℝ≥0∞ :=
  sSup {d|∃Ω:Set (SpaceTime n),∃z∈Ω,IsOpen Ω ∧ IsConnected Ω∧
    bgAnalyticEligible Ω∧∃ν:Measure (bgEssentialBoundary Ω),
      bgPWBRepresents Ω z ν∧
      d=upperMeasureDim (Measure.map Subtype.val ν)}

def bgAnalyticBourgainGap (n:ℕ):ℝ :=
  (n:ℝ)+2-(bgAnalyticDimension n).toReal

theorem bgAnalyticDimension_le (n:ℕ)(hn:0<n):
    bgAnalyticDimension n≤(n:ℝ≥0∞)+2:=by
  apply sSup_le
  rintro d ⟨Ω,z,hz,hΩ,hConn,hClass,ν,hRep,rfl⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat] using actual_upperDim_le_ambient hn (Measure.map Subtype.val ν)

theorem bgAnalyticDimension_finite (n:ℕ)(hn:0<n):
    bgAnalyticDimension n≠∞:=
  ne_top_of_le_ne_top (by simp) (bgAnalyticDimension_le n hn)

/-- Strict gap for the actual analytic BG class, from the completely
checked literal bounded construction, in every positive spatial
dimension. This is the strict caloric side of the printed n=1,2
corollary. -/
theorem bgAnalyticBourgainGap_strict (n:ℕ)(hn:0<n):
    bgAnalyticBourgainGap n<1-1/26000:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨Ω,F,hΩ,hConn,hz,hBox,hRefl,hF,hFront,hDim,hPolar,hAll,hRep,hAdj,hReg,hAdjReg⟩:=
    actual_source_theorem_two_analytic k
  let z:SpaceTime (k+1):=(0,timeMake 0)
  let ν:=actualEssentialExitMeasure Ω z
  have hElig:bgAnalyticEligible Ω:=⟨F,hPolar,hReg⟩
  have hNuRep:bgPWBRepresents Ω z ν:=(hRep z hz).1
  have hPush:Measure.map Subtype.val ν=caloricMeasure (wienerMeasure (k+1)) .backward Ω z:=
    (hRep z hz).2.1
  let μ:=caloricMeasure (wienerMeasure (k+1)) .backward Ω z
  have hμMass:μ univ=1:=by
    change caloricMeasure (wienerMeasure (k+1)) .backward Ω z univ=1
    rw [caloricMeasure_total _ hΩ z]
    have hSet:finiteExitSet .backward Ω z=univ:=by
      apply Set.eq_univ_of_forall
      intro p
      exact ne_top_of_le_ne_top (by norm_num : (2:ℝ≥0∞)≠∞) ((hAll .backward z hz).1 p)
    rw [hSet,measure_univ]
  have hμ:μ≠0:=by
    intro h
    simp [h] at hμMass
  have hCarrier:upperMeasureDim μ≤bgAnalyticDimension (k+1):=by
    apply le_sSup
    exact ⟨Ω,z,hz,hΩ,hConn,hElig,ν,hNuRep,congrArg upperMeasureDim hPush.symm⟩
  have hLower:= (hAll .backward z hz).2.1
  have hlt:ENNReal.ofReal (((k+1:ℕ):ℝ)+1+1/26000)<bgAnalyticDimension (k+1):=
    hLower.trans_le ((lowerDim_le_upperDim hμ).trans hCarrier)
  have hReal:((k+1:ℕ):ℝ)+1+1/26000<(bgAnalyticDimension (k+1)).toReal:=by
    have h:=(ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (bgAnalyticDimension_finite (k+1) (by omega))).mpr hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  unfold bgAnalyticBourgainGap
  linarith

/-- The literal strict comparison of the analytic caloric gap with
the actual one-dimensional Brownian harmonic gap. The latter is
proved independently for all open spatial domains. The purely
analytic harmonic-Perron identification is a separate bridge. -/
theorem bgAnalytic_gap_comparison_one :
    bgAnalyticBourgainGap 1<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 1∧harmonicGap 1=1:=by
  refine ⟨bgAnalyticBourgainGap_strict 1 (by norm_num),?_,harmonicGap_one⟩
  rw [harmonicGap_one]
  norm_num

#print axioms bgAnalyticDimension_le
#print axioms bgAnalyticBourgainGap_strict
#print axioms bgAnalytic_gap_comparison_one
end Caloric.Actual
