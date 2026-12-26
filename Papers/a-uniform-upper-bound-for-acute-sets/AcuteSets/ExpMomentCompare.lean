import AcuteSets.DensityOneCrossing

noncomputable section
namespace AcuteSets
open MeasureTheory Set Filter
open scoped ENNReal

def expWeight (α x : ℝ) : ℝ := (x^2-1)*Real.exp (-(α*x))

theorem expWeight_integrable {α : ℝ} (hα : 0<α) :
    IntegrableOn (expWeight α) (Ioi 0) volume := by
  have hi0 : IntegrableOn (fun x : ℝ=>Real.exp (-(α*x))) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ=>Real.exp (-x)) 0 hα).mpr
      (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa using h
  have hi2 : IntegrableOn (fun x : ℝ=>x^2*Real.exp (-(α*x))) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s:=3) (by norm_num)
    have h' : IntegrableOn (fun x : ℝ=>Real.exp (-x)*x^2) (Ioi 0) := by
      simpa [show (3:ℝ)-1=2 by norm_num,Real.rpow_natCast] using h
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ=>Real.exp (-x)*x^2) 0 hα).mpr
      (by simpa using h')
    have hm := hcomp.const_mul (α^2)⁻¹
    have heq : (fun x : ℝ=>x^2*Real.exp (-(α*x))) =
        (fun x : ℝ=>(α^2)⁻¹*(Real.exp (-(α*x))*(α*x)^2)) := by
      funext x; field_simp [hα.ne'] <;> ring
    rw [heq]
    exact hm
  have h := hi2.sub hi0
  have he : expWeight α = ((fun x : ℝ=>x^2*Real.exp (-(α*x))) - fun x=>Real.exp (-(α*x))) := by
    funext x; simp [expWeight]; ring
  rw [he]
  exact h

/-- The full exponential weighted moment is strictly negative beyond
α=√2. -/
theorem expWeight_total_negative {α : ℝ} (hα : Real.sqrt 2<α) :
    ∫ x : ℝ in Ioi 0, expWeight α x<0 := by
  have ha : 0<α := (Real.sqrt_nonneg _).trans_lt hα
  rw [show (∫ x : ℝ in Ioi 0, expWeight α x)=2/α^3-1/α from exp_weight_total ha]
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ha.le).mpr hα
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hsq
  have hEq : 2/α^3-1/α=(2-α^2)/α^3 := by field_simp [ha.ne'] <;> ring
  rw [hEq]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hsq) (pow_pos ha _)

/-- Every positive-length prefix up to 1 has strictly negative weighted
moment; the proof uses the positive measure of an ordinary open interval. -/
theorem expWeight_prefix_negative {α u : ℝ} (hα : 0<α) (hu : 0<u) (hu1 : u≤1) :
    ∫ x in Ioc 0 u, expWeight α x<0 := by
  have hi : IntegrableOn (expWeight α) (Ioc 0 u) volume := (expWeight_integrable hα).mono_set Ioc_subset_Ioi_self
  have hnonneg : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 u)] fun x=> -expWeight α x := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc 0 u), 0 ≤ -(expWeight α x)
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun x hx => by
      change 0≤-(expWeight α x)
      unfold expWeight
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by simpa using (sq_le_sq₀ hx.1.le zero_le_one).2 (hx.2.trans hu1))) (Real.exp_nonneg _))
  have hs : Ioo (0:ℝ) u⊆Function.support (fun x=> -expWeight α x)∩Ioc 0 u := by
    intro x hx
    have hsq : x^2<1 := by simpa using (sq_lt_sq₀ hx.1.le zero_le_one).2 (hx.2.trans_le hu1)
    have hh : expWeight α x<0 := mul_neg_of_neg_of_pos (sub_neg.mpr hsq) (Real.exp_pos _)
    exact ⟨(neg_pos.mpr hh).ne',hx.1,hx.2.le⟩
  have hpos := (isOpen_Ioo.measure_pos (volume : Measure ℝ) (nonempty_Ioo.mpr hu)).trans_le (measure_mono hs)
  have hh := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi.neg).mpr hpos
  rw [integral_neg] at hh
  linarith

/-- Scalar one-crossing contradiction used in the manuscript. The actual
weighted variance integral cannot vanish when the normalized density
has the three indicated exponential comparisons and α>√2. -/
theorem one_crossing_moment_contradiction {g : ℝ→ℝ} {α u γ : ℝ}
    (hα : Real.sqrt 2<α) (hu : 0<u) (hu1 : u≤1) (hγ : 0≤γ) (hγ1 : γ≤1)
    (hgi : IntegrableOn (fun x : ℝ=>(x^2-1)*g x) (Ioi 0) volume)
    (hzero : ∫ x : ℝ in Ioi 0, (x^2-1)*g x=0)
    (h1 : ∀ x, 0<x → x≤u → Real.exp (-(α*x))≤g x)
    (h2 : ∀ x, u<x → x≤1 → γ*Real.exp (-(α*x))≤g x)
    (h3 : ∀ x, 1<x → g x≤γ*Real.exp (-(α*x))) : False := by
  have ha : 0<α := (Real.sqrt_nonneg _).trans_lt hα
  let E := expWeight α
  let P := Ioc (0:ℝ) u
  let K := fun x : ℝ=>γ*E x+(1-γ)*P.indicator E x
  have hi := expWeight_integrable ha
  have hpi : IntegrableOn E P := hi.mono_set Ioc_subset_Ioi_self
  have hind : Integrable (P.indicator E) ((volume : Measure ℝ).restrict (Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    change Integrable E (((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioc 0 u))
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact hpi
  have hKi : IntegrableOn K (Ioi 0) := (hi.const_mul γ).add (hind.const_mul (1-γ))
  have hle : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), (x^2-1)*g x≤K x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro x hx
    by_cases hxu : x≤u
    · have hm : x∈P := ⟨hx,hxu⟩
      have hsq : x^2≤1 := by simpa using (sq_le_sq₀ hx.le zero_le_one).2 (hxu.trans hu1)
      have hh := mul_le_mul_of_nonpos_left (h1 x hx hxu) (sub_nonpos.mpr hsq)
      dsimp [K]
      rw [indicator_of_mem hm]
      change (x^2-1)*g x≤γ*expWeight α x+(1-γ)*expWeight α x
      rw [show γ*expWeight α x+(1-γ)*expWeight α x=expWeight α x by ring]
      exact hh
    · have hxu' : u<x := lt_of_not_ge hxu
      have hm : x∉P := fun h=>hxu h.2
      dsimp [K]
      rw [indicator_of_notMem hm,mul_zero,add_zero]
      by_cases hx1 : x≤1
      · have hsq : x^2≤1 := by simpa using (sq_le_sq₀ hx.le zero_le_one).2 hx1
        have hh := mul_le_mul_of_nonpos_left (h2 x hxu' hx1) (sub_nonpos.mpr hsq)
        unfold E expWeight
        nlinarith
      · have hx1' := lt_of_not_ge hx1
        have hsq : 1<x^2 := by nlinarith
        have hh := mul_le_mul_of_nonneg_left (h3 x hx1') (sub_nonneg.mpr hsq.le)
        unfold E expWeight
        nlinarith
  have hI := integral_mono_ae hgi hKi hle
  rw [hzero] at hI
  have hKneg : ∫ x in Ioi 0, K x<0 := by
    dsimp [K]
    rw [integral_add (hi.const_mul γ) (hind.const_mul (1-γ)),integral_const_mul,integral_const_mul,
      integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    have hfull := expWeight_total_negative hα
    have hpref := expWeight_prefix_negative ha hu hu1
    by_cases hz : γ=0
    · simp [hz,hpref,E,P]
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne hγ (Ne.symm hz)) hfull)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ1) hpref.le)
  exact not_lt_of_ge hI hKneg

end AcuteSets
