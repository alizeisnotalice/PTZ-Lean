import R210.ActualWholeSpaceTheorem
import R210.ActualPropFullLp
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 2300000

/-- Both actual estimates in Lemma 2.1, for the original translated
rotating cutoff and its Hilbert-cut version, with the index convention
0,...,M. The C¹ compactly supported cutoff hypothesis is stronger than
the required smooth real even cutoff assumption. -/
theorem paper_R210_lemma_2_1 (β γ:Cutoff):
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      (∀ (lam mu u v:ℝ), 0 < lam → 0 < mu →∀ H (θ:ℕ→ℝ),Monotone θ→
        (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
        Integrable (fun x=>translatedMax β γ lam mu u v H θ f M x^2)∧
          (∫ x,translatedMax β γ lam mu u v H θ f M x^2)≤
          (C*(1+|u|+|v|)*Real.log (2+(M:ℝ))*‖f‖)^2) ∧
      (∀ (lam mu:ℝ), 0 < lam → 0 < mu →∀ H (θ:ℕ→ℝ),Monotone θ→
        (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
        Integrable (fun x=>convMax β γ lam mu H θ f M x^2)∧
          (∫ x,convMax β γ lam mu H θ f M x^2)≤
          (D*Real.log (2+(M:ℝ))*‖f‖)^2):=by
  obtain ⟨C,hC,HC⟩:=actual_rotating_max β γ
  obtain ⟨D,hD,HD⟩:=actual_rotating_convolution_max β γ
  exact ⟨C,D,hC,hD,HC,HD⟩

/-- A smooth symbol supported in any actual centered rectangle has compact
support in the Euclidean plane, hence gives a genuine Schwartz spectrum.
Thus the spectrum formulation of Proposition 3.1 includes every smooth
localized multiplier from the manuscript. -/
lemma rectangle_support_compact {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu) (θ r:ℝ) (c:Plane)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0):HasCompactSupport a:=by
  let R:=‖c‖+|r| *(lam+mu)
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) R)
  intro ξ hx
  apply h
  intro hrect
  change |tac θ (ξ-c)|≤r*lam∧|coord θ (ξ-c)|≤r*mu at hrect
  have H:=coord_tac_sq θ (ξ-c)
  have hsum:‖ξ-c‖≤|coord θ (ξ-c)|+|tac θ (ξ-c)|:=by
    nlinarith [norm_nonneg (ξ-c),abs_nonneg (coord θ (ξ-c)),abs_nonneg (tac θ (ξ-c)),
      sq_abs (coord θ (ξ-c)),sq_abs (tac θ (ξ-c)),mul_nonneg (abs_nonneg (coord θ (ξ-c))) (abs_nonneg (tac θ (ξ-c)))]
  have H1:|tac θ (ξ-c)|≤|r| *lam:=hrect.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hl.le)
  have H2:|coord θ (ξ-c)|≤|r| *mu:=hrect.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm.le)
  have H3:‖ξ-c‖≤|r| *(lam+mu):=by linarith [hsum,H1,H2,mul_add |r| lam mu]
  have H4:‖ξ‖≤‖ξ-c‖+‖c‖:=by
    have H' := norm_add_le (ξ-c) c
    rwa [sub_add_cancel] at H'
  exact hx (by rw [mem_closedBall,dist_zero_right];unfold R;linarith)

def smoothRectangleSpectrum {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu)
    (θ r:ℝ) (c:Plane) (haf:ContDiff ℝ (↑(⊤:ℕ∞)) a)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0):Spectrum:=
  spectrumOfSchwartz (R493.actualSchwartzOfCompact a haf (rectangle_support_compact hl hm θ r c h))

lemma smoothRectangleSpectrum_apply {a:Plane→ℂ} {lam mu:ℝ} (hl : 0 < lam) (hm : 0 < mu)
    (θ r:ℝ) (c:Plane) (haf:ContDiff ℝ (↑(⊤:ℕ∞)) a)
    (h:∀ ξ,ξ-c∉rectangle lam mu θ r→a ξ=0) (ξ:Plane):
    smoothRectangleSpectrum hl hm θ r c haf h ξ=a ξ:=rfl

end
end R210.Actual
