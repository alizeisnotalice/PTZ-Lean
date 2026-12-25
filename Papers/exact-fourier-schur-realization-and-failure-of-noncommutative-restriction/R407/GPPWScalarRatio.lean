import R407.GPPWScale
namespace R407
noncomputable section

/-- Algebraic receiver of the two regimes of scalar resolvent Lp energies.
The actual integrals furnishing these bounds are separately proved. -/
theorem gppw_scalar_ratio_lt_two
    (E : ℝ→ℂ→ℝ) (W:ℝ) (hW:0<W)
    (hmono:∀ {p r ε:ℝ},0<p→p≤r→0<ε→ε<1/2→
      E p ((1-ε:ℝ):ℂ)≤W+E r ((1-ε:ℝ):ℂ))
    (hUpper:∀ {r ε:ℝ},3/2<r→0<ε→ε<1/2→
      E r ((1-ε:ℝ):ℂ) ≤ ((16:ℝ)^r/(2*r-3))*ε^(3-2*r))
    (hLower:∀ {p ε:ℝ},0<p→0<ε→ε<1/2→
      (4:ℝ)^(-p)/16*ε^(1-p) ≤ E p (Complex.I*((1-ε:ℝ):ℂ)))
    {p C:ℝ} (hp:1<p) (hp2:p<2) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*E p ((1-ε:ℝ):ℂ) < E p (Complex.I*((1-ε:ℝ):ℂ)) := by
  let r:= (max (3/2:ℝ) p + (p+2)/2)/2
  have hmid : max (3/2:ℝ) p < (p+2)/2 := max_lt (by linarith) (by linarith)
  have hr1 : 3/2<r := (le_max_left (3/2:ℝ) p).trans_lt (by unfold r; linarith)
  have hpr : p≤r := (le_max_right (3/2:ℝ) p).trans (by unfold r; linarith)
  have hr2 : r<(p+2)/2 := by unfold r; linarith
  let A:=W+(16:ℝ)^r/(2*r-3)
  let B:=(4:ℝ)^(-p)/16
  have hA:0<A := add_pos hW (div_pos (by positivity) (by linarith))
  have hB:0<B := by unfold B; positivity
  have ha:0<p+2-2*r := by linarith
  have hrec:=gppw_ratio_from_scale (p:=p) (β:=1-p) hC hA.le hB ha
    (fun ε=>E p ((1-ε:ℝ):ℂ))
    (fun ε=>E p (Complex.I*((1-ε:ℝ):ℂ)))
  apply hrec
  · intro ε he he2
    have hU:=hUpper hr1 he he2
    have hE:=hmono (show 0<p by linarith) hpr he he2
    have hpow : 1≤ε^(3-2*r) := by
      rw [←Real.rpow_zero ε]
      exact Real.rpow_le_rpow_of_exponent_ge he (by linarith) (by linarith)
    rw [show 1-p+(p+2-2*r)=3-2*r by ring]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right hpow hW.le]
  · intro ε he he2
    exact hLower (show 0<p by linarith) he he2

theorem gppw_scalar_ratio_gt_two
    (E : ℝ→ℂ→ℝ)
    (hUpper:∀ {p ε:ℝ},1<p→0<ε→ε<1/2→
      E p (-Complex.I*((1-ε:ℝ):ℂ)) ≤ (2*(8:ℝ)^p/(p-1))*ε^(1-p))
    (hLower:∀ {p ε:ℝ},0<p→0<ε→ε<1/2→
      (3:ℝ)^(-p)/128*ε^(3-2*p) ≤ E p ((1-ε:ℝ):ℂ))
    {p C:ℝ} (hp:2<p) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*E p (-Complex.I*((1-ε:ℝ):ℂ)) < E p ((1-ε:ℝ):ℂ) := by
  let A:=2*(8:ℝ)^p/(p-1)
  let B:=(3:ℝ)^(-p)/128
  have hA:0<A := by unfold A; exact div_pos (by positivity) (by linarith)
  have hB:0<B := by unfold B; positivity
  apply gppw_ratio_from_scale (p:=p) (β:=3-2*p) hC hA.le hB (show 0<p-2 by linarith)
    (fun ε=>E p (-Complex.I*((1-ε:ℝ):ℂ)))
    (fun ε=>E p ((1-ε:ℝ):ℂ))
  · intro ε he he2
    rw [show 3-2*p+(p-2)=1-p by ring]
    exact hUpper (show 1<p by linarith) he he2
  · intro ε he he2
    exact hLower (show 0<p by linarith) he he2

#print axioms gppw_scalar_ratio_lt_two
#print axioms gppw_scalar_ratio_gt_two
end
end R407
