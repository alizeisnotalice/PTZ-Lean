import R493.BFMask
namespace R493
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal
noncomputable section

/-- Required actual multiplier theorem. This is a proposition, not a
postulated axiom; the independent amplifier worker proves it. The final
support guarantee is for every actual L² input (sufficient equivalent
version of BF finite measure support property). -/
def BFAmplifier (d : ℕ) (cA : ℝ) : Prop :=
    ∀ (y e : DVec d) (r delta : ℝ) (n : ℕ), 0 < r→0 < delta→delta < 1/16→0 < n→
    ∃ w : BoundedFunction d,
      (∀ x ∉ Metric.ball (capCenter y e r) ((1/2+2*delta)*r), ‖w.fn x‖ ≤ 1) ∧
      (∀ x ∈ Metric.ball (capCenter y e r) ((1/2+delta)*r),
        Real.exp (cA*(n:ℝ)*Real.sqrt delta)/2 ≤ ‖w.fn x‖) ∧
      (∀ x,‖w.fn x‖ ≤ (4:ℝ)^n) ∧
      ∀ (S : Set (DVec d)) (R : ℝ) (f : ActualL2 d),0 ≤ R→
        FreqSupport f (bufferedSet S R)→
        FreqSupport (boundedMul w f) (bufferedSet S (R+(n:ℝ)/((1/2+2*delta)*r)))

end
end R493
