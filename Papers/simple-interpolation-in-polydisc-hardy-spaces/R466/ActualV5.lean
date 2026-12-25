import R466.ActualNegativeTransfer
import R466.ActualHarmonicRegularity
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- The Version 5 main geometric, analytic and harmonic conclusions. For the
harmonic Hardy class only actual separate disk mean-value harmonicity and the
finite radial norm are required; joint continuity is a proved consequence. -/
def HardyCarlesonConclusionsV5 {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Prop:=
  (∃ C:ℝ≥0∞,C≠∞∧∀ U:Set (Fin d→Torus1),IsOpen U→
    hardyAtomicMeasure z (actualTentSet U)≤C*torusMeasure d U) ∧
  (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f) ∧
  (∀ s:ℝ,1<s→∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,SeparateDiskHarmonic f→hardyPowerIntegral d s f≠∞→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f)

theorem conclusions_full_separate_harmonic {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ)
    (h:HardyCarlesonConclusions z):HardyCarlesonConclusionsV5 z:=by
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs
  obtain ⟨C,hC,H⟩:=h.2.2 s hs
  exact ⟨C,hC,fun f hf hfinite=>H f (separate_harmonic_finite_norm_is_polydiscHarmonic f hf s hs hfinite)⟩

/-- Version 5 Theorem 1.1: true finite/countable sequence of distinct nodes;
actual simple interpolation of all l^p data (not assumed bounded trace),
all open-set S(U) incl. zero coordinates, each analytic H^s s>0, each
separately harmonic h^s s>1, and true bounded onto trace at exponent p. -/
theorem R466_V5_theorem_1_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hSI:SimplyInterpolating (p:=p) z):
    HardyCarlesonConclusionsV5 z∧UniversallyInterpolating (p:=p) z:=by
  obtain ⟨H,hUI⟩:=R466_theorem_1_1 hd hp z hz hinj hSI
  exact ⟨conclusions_full_separate_harmonic z H,hUI⟩

/-- Version 5 Proposition 5.1, exact arbitrary positive-moment or fraction of
sign costs on all finite nonempty subsets. All geometric and embedding
conclusions follow, but infinite trace surjectivity is not asserted. -/
theorem R466_V5_proposition_5_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    HardyCarlesonConclusionsV5 z:=
  conclusions_full_separate_harmonic z (R466_proposition_5_1 hd hp z hz hinj hTests)

/-- Concrete full-circle witness: zero-coordinate nodes are retained in S(T^d)
under the exact Version 5 convention. -/
def fullCircleArc : CircleArc where
  carrier:=univ
  center:=0
  radius:=1
  radius_pos:=by norm_num
  measurable_carrier:=MeasurableSet.univ
  ball_subset:=subset_univ _
  subset_closedBall:=by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have H:=AddCircle.norm_le_half_period (p:=(1:ℝ)) (x:=x) (by norm_num)
    norm_num at H
    linarith

theorem actualTentSet_univ (d:ℕ):actualTentSet (d:=d) univ=polydisc d 1:=by
  ext w
  constructor
  · exact fun hw=>hw.1
  · intro hw
    exact ⟨hw,fun _=>fullCircleArc,subset_univ _,fun j=>Or.inl rfl⟩

end
end R466
