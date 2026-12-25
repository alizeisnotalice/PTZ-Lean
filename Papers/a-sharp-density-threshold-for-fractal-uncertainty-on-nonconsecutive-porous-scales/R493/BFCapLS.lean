import R493.BFSlabLS
import R493.BFMask
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def slabConstant (ν : ℝ) : ℝ := LS.expC (ν/4)*(1+6*Real.pi)
lemma slabConstant_pos (ν : ℝ) (hν : 0 < ν) : 0 < slabConstant ν := by
  unfold slabConstant LS.expC LS.extrapK
  positivity

/-- The actual cap-sampling LS estimate, now supplied by the proven
complex one-cell estimate, global Fubini, and genuine slab Fourier
derivative budgets. -/
theorem capSampling_norm {d : ℕ} (S : Set (DVec d)) (ν ℓ : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hℓ : 0 < ℓ) (hPor : LinePorous S ν ℓ)
    (y e : DVec d) (he : ‖e‖=1) (r delta : ℝ) (hr : 0 < r) (hδ : 0 < delta) (hδ' : delta < 1/16)
    (v : ActualL2 d) :
    let E := capOuter y e r delta
    let h := maskL2 E (capOuter_measurable y e r delta) v
    ‖h‖ ≤ Real.exp (slabConstant ν*(1+delta*r*ℓ))*
      regionNorm (capSamplingSet S ν ℓ) (actualFourierL2 d h) := by
  dsimp only
  let E := capOuter y e r delta
  let hE := capOuter_measurable y e r delta
  let h := maskL2 E hE v
  let a := y+r•e
  let R := 3*delta*r
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hfin : volume E≠⊤ := by
    have hsub : E ⊆ Metric.closedBall (capCenter y e r) ((1/2+2*delta)*r) :=
      fun x hx=>Metric.ball_subset_closedBall hx.1
    exact ne_top_of_le_ne_top ((isCompact_closedBall _ _).measure_ne_top) (measure_mono hsub)
  have hI : Integrable (⇑h:DVec d→ℂ) volume := maskL2_integrable E hE hfin v
  have h2 := Lp.memLp h
  have hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R := by
    filter_upwards [maskL2_ae E hE v] with x hx
    intro hn
    have hxE : x ∈ E := by
      by_contra hne
      change h x=E.indicator (⇑v) x at hx
      rw [Set.indicator_of_notMem hne] at hx
      exact hn hx
    exact capOuter_slab y e he hr hδ hδ' hxE
  have hLS := slabSampling_energy S ν ℓ hν hν' hℓ hPor a e he R hR hI h2 hs
  let Ω := capSamplingSet S ν ℓ
  have hEq : h2.toLp (⇑h)=h := by
    apply Lp.ext
    exact h2.coeFn_toLp
  have H := fupForward_ae hI h2
  rw [hEq] at H
  have heq : (∫ ξ in Ω,‖𝓕 (⇑h) ξ‖^2)=(regionNorm Ω (actualFourierL2 d h))^2 := by
    rw [regionNorm_sq_integral]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae H] with ξ hξ
    rw [hξ]
  rw [normSq_integral_eq h,heq] at hLS
  have hconst : LS.expC (ν/4)*(1+ℓ*(2*Real.pi*R)) ≤ slabConstant ν*(1+delta*r*ℓ) := by
    let C := LS.expC (ν/4)
    have hC : 0 ≤ C := by dsimp [C,LS.expC,LS.extrapK]; positivity
    change C*(1+ℓ*(2*Real.pi*(3*delta*r))) ≤ C*(1+6*Real.pi)*(1+delta*r*ℓ)
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith only [Real.pi_pos, mul_nonneg (mul_nonneg hδ.le hr.le) hℓ.le]
  have hsq : ‖h‖^2≤Real.exp (slabConstant ν*(1+delta*r*ℓ))*(regionNorm Ω (actualFourierL2 d h))^2 :=
    hLS.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hconst) (sq_nonneg _))
  have hh := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg h),Real.sqrt_mul (Real.exp_nonneg _),
    Real.sqrt_sq (show 0 ≤ regionNorm Ω (actualFourierL2 d h) from Real.sqrt_nonneg _)] at hh
  have hp : 1≤Real.exp (slabConstant ν*(1+delta*r*ℓ)) := Real.one_le_exp
    (mul_nonneg (slabConstant_pos ν hν).le (by positivity))
  have hl : Real.sqrt (Real.exp (slabConstant ν*(1+delta*r*ℓ))) ≤ Real.exp (slabConstant ν*(1+delta*r*ℓ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Real.exp_nonneg _,?_⟩
    nlinarith [mul_nonneg (Real.exp_nonneg (slabConstant ν*(1+delta*r*ℓ))) (sub_nonneg.mpr hp)]
  exact hh.trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))

/-- Combine cap sampling and complementary Fourier cancellation.
Only the pointwise amplifier and the proved actual broadened support
are premises; all integrals and norms are the actual ones. -/
theorem capWeighted_receiver {d : ℕ} (S : Set (DVec d)) (ν ℓ : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hℓ : 0 < ℓ) (hPor : LinePorous S ν ℓ)
    (y e : DVec d) (he : ‖e‖=1) (r delta : ℝ) (hr : 0 < r) (hδ : 0 < delta) (hδ' : delta < 1/16)
    (g : ActualL2 d) (w : BoundedFunction d) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (hIn : ∀ x ∈ Metric.ball (capCenter y e r) ((1/2+delta)*r),A ≤ ‖w.fn x‖)
    (hOut : ∀ x ∉ Metric.ball (capCenter y e r) ((1/2+2*delta)*r),‖w.fn x‖ ≤ 1)
    (hAll : ∀ x,‖w.fn x‖ ≤ B)
    (hFreq : FreqSupport (boundedMul w g) (bufferedSet S (ν*ℓ/2))) :
    A*regionNorm (capInner y e r delta) g ≤
      Real.exp (slabConstant ν*(1+delta*r*ℓ))*(B*regionNorm (Metric.ball y r) g+‖g‖) := by
  let v := boundedMul w g
  let E := capOuter y e r delta
  let E' := capInner y e r delta
  let Ω := capSamplingSet S ν ℓ
  have hE := capOuter_measurable y e r delta
  have hΩ := capSamplingSet_measurable S ν ℓ
  let h := maskL2 E hE v
  have hmask : ‖h‖=regionNorm E v := maskL2_norm E hE v
  have hsample := capSampling_norm S ν ℓ hν hν' hℓ hPor y e he r delta hr hδ hδ' v
  change ‖h‖ ≤ Real.exp _*regionNorm Ω (actualFourierL2 d h) at hsample
  have hcancel := mask_fourier_complement E Ω hE hΩ v hFreq
  have hupper := capComplement_upper y e r delta w g B hB hOut hAll
  have hlower := boundedMul_region_lower w g E' (capInner_measurable y e r delta) A hA.le
      (fun x hx=>hIn x hx.1)
  have hmono := regionNorm_mono (capInner_subset_outer y e hr hδ) v
  calc
    _ ≤ regionNorm E' v := hlower
    _ ≤ regionNorm E v := hmono
    _ = ‖h‖ := hmask.symm
    _ ≤ _ := hsample
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcancel.trans hupper) (Real.exp_nonneg _)

end
end R493
