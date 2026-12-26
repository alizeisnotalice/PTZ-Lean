import AcuteSets.ExpMomentCompare
import AcuteSets.DensityMoments

noncomputable section
namespace AcuteSets
open MeasureTheory Set
open scoped ENNReal

/-- For an even actual unit-variance probability density, its weighted
second-moment integral over the positive half-line vanishes. -/
theorem density_half_weight_zero {g : ℝ→ℝ} (heven : ∀ t, g (-t)=g t)
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume)
    (hint : ∫ x, g x=1) (hvar : ∫ x, x^2*g x=1) :
    ∫ x : ℝ in Ioi 0, (x^2-1)*g x=0 := by
  let F := fun x : ℝ => (x^2-1)*g x
  have heq : F=fun x=>x^2*g x-g x := by funext x; dsimp [F]; ring
  have hFi : Integrable F volume := by rw [heq]; exact hi2.sub hi
  have htot : ∫ x, F x=0 := by rw [heq,integral_sub hi2 hi,hvar,hint,sub_self]
  have hsym (x : ℝ) : F (-x)=F x := by dsimp [F]; rw [heven]; ring
  have hh := integral_comp_neg_Iic 0 F
  simp_rw [hsym,neg_zero] at hh
  have hc := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hFi
  rw [compl_Ioi,hh,htot] at hc
  linarith

/-- The exact exponential lower envelope of the unit-variance marginal,
proved from true multiplicative log-concavity, even decreasing law and
actual variance/normalization integrals. This is the scalar analytic
heart of Lemma 2.1 (the cell-slice packing transfer remains separate). -/
theorem marginal_exponential_lower {g : ℝ→ℝ} (hg : ∀ t, 0≤g t) (hlog : LogConcaveDensity g)
    (heven : ∀ t, g (-t)=g t) (hmono : AntitoneOn g (Ici (0:ℝ)))
    (hi : Integrable g volume) (hi2 : Integrable (fun x=>x^2*g x) volume)
    (hint : ∫ x, g x=1) (hvar : ∫ x, x^2*g x=1) :
    ∀ u, 0≤u → u≤1 → g 0*Real.exp (-(Real.sqrt 2)*u)≤g u := by
  intro u hu hu1
  rcases eq_or_lt_of_le hu with he|hu0
  · rw [←he,mul_zero,Real.exp_zero,mul_one]
  have hG : 0<g 0 := density_positive_unit_interval hg heven hmono hi hi2 hint hvar le_rfl zero_le_one
  have hgu : 0<g u := density_positive_unit_interval hg heven hmono hi hi2 hint hvar hu hu1
  by_contra! hfail
  let α := Real.log (g 0/g u)/u
  have hexp : Real.exp (Real.sqrt 2*u)*g u<g 0 := by
    have hh := mul_lt_mul_of_pos_left hfail (Real.exp_pos (Real.sqrt 2*u))
    have heq : Real.exp (Real.sqrt 2*u)*(g 0*Real.exp (-(Real.sqrt 2)*u))=g 0 := by
      rw [show -(Real.sqrt 2)*u=-(Real.sqrt 2*u) by ring,Real.exp_neg]
      field_simp [(Real.exp_pos (Real.sqrt 2*u)).ne']
    rwa [heq] at hh
  have hlog' : Real.sqrt 2*u < Real.log (g 0/g u) :=
    (Real.lt_log_iff_exp_lt (div_pos hG hgu)).mpr ((lt_div_iff₀ hgu).mpr hexp)
  have hα : Real.sqrt 2<α := (lt_div_iff₀ hu0).mpr hlog'
  let R := fun x : ℝ=>(g 0)⁻¹*g x*Real.exp (α*x)
  have hR (x : ℝ) : 0≤R x := mul_nonneg (mul_nonneg (inv_nonneg.mpr hG.le) (hg x)) (Real.exp_nonneg _)
  have hRlog : LogConcaveDensity R := logconcave_exp_tilt hg hlog (inv_pos.mpr hG) α
  have hR0 : R 0=1 := by dsimp [R]; rw [mul_zero,Real.exp_zero,mul_one,inv_mul_cancel₀ hG.ne']
  have hRu : R u=1 := by
    have heq : α*u=Real.log (g 0/g u) := by dsimp [α]; field_simp [hu0.ne']
    dsimp [R]
    rw [heq,Real.exp_log (div_pos hG hgu)]
    field_simp [hG.ne',hgu.ne']
  obtain ⟨hdown,hup⟩ := ratio_crossing hR hRlog hu0 hR0 hRu
  have hdec := ratio_decreasing_after hR hRlog hu0 hR0 hRu
  let γ := R 1
  have hγ : 0≤γ := hR 1
  have hγ1 : γ≤1 := hup 1 hu1
  let f := fun x : ℝ=>(g 0)⁻¹*g x
  have hex (x : ℝ) : R x*Real.exp (-(α*x))=f x := by
    dsimp [R,f]
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have h1 (x : ℝ) (hx : 0<x) (hxu : x≤u) : Real.exp (-(α*x))≤f x := by
    have hh := mul_le_mul_of_nonneg_right (hdown x hx.le hxu) (Real.exp_nonneg (-(α*x)))
    rwa [one_mul,hex] at hh
  have h2 (x : ℝ) (hxu : u<x) (hx1 : x≤1) : γ*Real.exp (-(α*x))≤f x := by
    have hh := mul_le_mul_of_nonneg_right (hdec x 1 hxu.le hx1) (Real.exp_nonneg (-(α*x)))
    rwa [hex] at hh
  have h3 (x : ℝ) (hx : 1<x) : f x≤γ*Real.exp (-(α*x)) := by
    have hh := mul_le_mul_of_nonneg_right (hdec 1 x hu1 hx.le) (Real.exp_nonneg (-(α*x)))
    rwa [hex] at hh
  have hF : Integrable (fun x : ℝ=>(x^2-1)*g x) volume := by
    have he : (fun x : ℝ=>(x^2-1)*g x)=(fun x=>x^2*g x)-g := by
      funext x; simp; ring
    rw [he]
    exact hi2.sub hi
  have heq : (fun x : ℝ=>(x^2-1)*f x)=(fun x => (g 0)⁻¹*((x^2-1)*g x)) := by
    funext x; dsimp [f]; ring
  have hfi : IntegrableOn (fun x : ℝ=>(x^2-1)*f x) (Ioi 0) := by
    rw [heq]
    exact (hF.const_mul _).integrableOn
  have hzero : ∫ x : ℝ in Ioi 0, (x^2-1)*f x=0 := by
    rw [heq,integral_const_mul,density_half_weight_zero heven hi hi2 hint hvar,mul_zero]
  exact one_crossing_moment_contradiction hα hu0 hu1 hγ hγ1 hfi hzero h1 h2 h3

end AcuteSets
