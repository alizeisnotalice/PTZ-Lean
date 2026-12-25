import R493.BFMoments
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def directionalFourier {d : ℕ} (h : DVec d→ℂ) (a e : DVec d) (k : ℕ) (ξ : DVec d) : ℂ :=
  centeredFourier (momentInput h a e k) a ξ

lemma directionalFourier_zero {d : ℕ} (h : DVec d→ℂ) (a e ξ : DVec d) :
    directionalFourier h a e 0 ξ=centeredFourier h a ξ := by
  unfold directionalFourier
  have heq : momentInput h a e 0=h := by funext x; simp [momentInput]
  rw [heq]

lemma directionalFourier_continuous {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h)
    (a e : DVec d) (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R)
    (k : ℕ) : Continuous (directionalFourier h a e k) :=
  centeredFourier_continuous _ _ (momentInput_integrable hI a e R hR hs k)

lemma directionalFourier_energy {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h) (h2 : MemLp h 2 volume)
    (a e : DVec d) (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R)
    (k : ℕ) :
    Integrable (fun ξ=>‖directionalFourier h a e k ξ‖^2) volume ∧
      (∫ ξ,‖directionalFourier h a e k ξ‖^2) ≤ (2*Real.pi*R)^(2*k)*(∫ x,‖h x‖^2) := by
  have he := centeredFourier_normSq_integral (momentInput h a e k) a
    (momentInput_integrable hI a e R hR hs k) (momentInput_memLp h2 a e R hR hs k)
  refine ⟨he.1,?_⟩
  change (∫ ξ,‖centeredFourier (momentInput h a e k) a ξ‖^2) ≤ _
  rw [he.2,←integral_const_mul]
  have h2m : Integrable (fun x=>‖momentInput h a e k x‖^2) volume := by
    have hi := (momentInput_memLp h2 a e R hR hs k).integrable_norm_rpow (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)
    simpa using hi
  have h2I : Integrable (fun x=>‖h x‖^2) volume := by
    have hi := h2.integrable_norm_rpow (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)
    simpa using hi
  apply integral_mono_ae h2m (h2I.const_mul _)
  filter_upwards [momentInput_bound a e R hR hs k] with x hx
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hx
  rw [mul_pow,←pow_mul] at hsq
  simpa [Nat.mul_comm] using hsq

lemma directionalFourier_iteratedDeriv {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h)
    (a e base : DVec d) (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) :
    ∀ k : ℕ,iteratedDeriv k (fun t : ℝ=>centeredFourier h a (base+t•e))=
      fun t : ℝ=>directionalFourier h a e k (base+t•e) := by
  intro k
  induction k with
  | zero =>
    funext t
    simp [directionalFourier_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact (centeredFourier_fiber_deriv hI a e base R hR hs k t).deriv

lemma directionalFourier_fiber_smooth {d : ℕ} {h : DVec d→ℂ} (hI : Integrable h)
    (a e base : DVec d) (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) :
    ContDiff ℝ ∞ (fun t : ℝ=>centeredFourier h a (base+t•e)) := by
  have H : ∀ n k : ℕ,ContDiff ℝ n (fun t : ℝ=>directionalFourier h a e k (base+t•e)) := by
    intro n
    induction n with
    | zero =>
      intro k
      exact contDiff_zero.mpr ((directionalFourier_continuous hI a e R hR hs k).comp (by fun_prop))
    | succ n ih =>
      intro k
      have hder : deriv (fun t : ℝ=>directionalFourier h a e k (base+t•e))=
          fun t : ℝ=>directionalFourier h a e (k+1) (base+t•e) := by
        funext t
        exact (centeredFourier_fiber_deriv hI a e base R hR hs k t).deriv
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun t=>(centeredFourier_fiber_deriv hI a e base R hR hs k t).differentiableAt,?_,?_⟩
      · simp
      · rw [hder]
        exact ih (k+1)
  apply contDiff_infty.mpr
  intro n
  simpa only [directionalFourier_zero] using H n 0

/-- Exact Fubini along translated line segments, integrating bases over
the entire ambient space. Avoids choosing an orthogonal complement or
requiring Fourier support separately on each line. -/
lemma lineAverage_integrable {d : ℕ} (u : DVec d→ℝ) (hu : Integrable u volume)
    (hm : Measurable u) (e : DVec d) (I : Set ℝ) (hI : volume I≠⊤) :
    Integrable (fun x=>∫ t in I,u (x+t•e)) volume ∧
      (∫ x,∫ t in I,u (x+t•e))=(volume I).toReal*(∫ x,u x) := by
  let μ : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hI⟩
  let F (p : DVec d×ℝ) : ℝ := u (p.1+p.2•e)
  have hFm : Measurable F := hm.comp (by fun_prop)
  have hF : Integrable F (volume.prod μ) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun t=>hu.comp_add_right (t•e),?_⟩
    have heq : (fun t : ℝ=>∫ x,‖F (x,t)‖)=fun _=>∫ x,‖u x‖ := by
      funext t
      exact integral_add_right_eq_self (fun x=>‖u x‖) (t•e)
    rw [heq]
    exact integrable_const _
  refine ⟨hF.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=fun x t=>u (x+t•e)) hF]
  simp_rw [integral_add_right_eq_self]
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]

end
end R493
