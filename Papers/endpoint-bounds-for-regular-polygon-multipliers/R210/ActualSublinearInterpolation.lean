import R210.ActualLayerInterpolation
namespace R210.Actual
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Chebyshev for an actual measurable nonnegative real function on an
arbitrary measure space, in the exact second-power form used below. -/
lemma cheb_square {β:Type*} [MeasurableSpace β] (ν:Measure β) {g:β→ℝ}
    (hg:Measurable g) {t:ℝ} (ht:0≤t):
    ν {y|t < g y}*ENNReal.ofReal (t^2)≤∫⁻ y,ENNReal.ofReal (g y^2) ∂ν:=by
  have hS:MeasurableSet {y|t < g y}:=measurableSet_lt measurable_const hg
  calc
    _ = ∫⁻ y in {y|t < g y},ENNReal.ofReal (t^2) ∂ν:=by rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
    _ = ∫⁻ y,{y|t < g y}.indicator (fun _=>ENNReal.ofReal (t^2)) y ∂ν:=(lintegral_indicator hS _).symm
    _ ≤ _:=by
      apply lintegral_mono
      intro y
      by_cases hy:t < g y
      · rw [indicator_of_mem (show y∈{y|t<g y} from hy)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht hy.le 2)
      · rw [indicator_of_notMem (show y∉{y|t<g y} from hy)];positivity

/-- True Marcinkiewicz interpolation in the L²–L∞ case, specialized to
L⁴. This accepts the independently proved actual endpoint inequalities
of a concrete sublinear map; no interpolation theorem is a premise. -/
theorem fourth_power_sublinear {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) (S:(α→ℂ)→β→ℝ)
    {A B:ℝ} (hA:0≤A) (hB:0 < B)
    (hM:∀ f,Measurable f→MemLp f 2 μ→Measurable (S f))
    (h0:∀ f,Measurable f→MemLp f 2 μ→∀ x,0≤S f x)
    (hadd:∀ f g,Measurable f→Measurable g→MemLp f 2 μ→MemLp g 2 μ→∀ x,S (f+g) x≤S f x+S g x)
    (h2:∀ f,Measurable f→MemLp f 2 μ→(∫⁻ y,ENNReal.ofReal (S f y^2) ∂ν)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂μ))
    (hTop:∀ f,Measurable f→MemLp f 2 μ→∀ a:ℝ,(∀ x,‖f x‖≤a)→∀ y,S f y≤B*a)
    (f:α→ℂ) (hf:Measurable f) (hf2:MemLp f 2 μ):
    (∫⁻ y,ENNReal.ofReal (S f y^4) ∂ν)≤ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^4) ∂μ):=by
  apply fourth_power_from_tail μ ν hf.norm (hM f hf hf2) (fun x=>norm_nonneg _) (h0 f hf hf2) hA hB.le
  intro t ht
  let D:Set α:={x|t < 2*B*‖f x‖}
  have hD:MeasurableSet D:=measurableSet_lt measurable_const (measurable_const.mul hf.norm)
  let hi:=D.indicator f
  let lo:=Dᶜ.indicator f
  have hhi:Measurable hi:=hf.indicator hD
  have hlo:Measurable lo:=hf.indicator hD.compl
  have hhi2:MemLp hi 2 μ:=hf2.indicator hD
  have hlo2:MemLp lo 2 μ:=hf2.indicator hD.compl
  have he:hi+lo=f:=by
    funext x
    by_cases hx:x∈D
    · simp [hi,lo,hx]
    · simp [hi,lo,hx]
  have hloBound:∀ x,‖lo x‖≤t/(2*B):=by
    intro x
    by_cases hx:x∈D
    · change ‖Dᶜ.indicator f x‖≤_
      rw [indicator_of_notMem (show x∉Dᶜ by simp [hx])];simp;positivity
    · change ‖Dᶜ.indicator f x‖≤_
      rw [indicator_of_mem (show x∈Dᶜ from hx)]
      apply (le_div_iff₀ (by positivity :0<2*B)).mpr
      have H:2*B*‖f x‖≤t:=le_of_not_gt hx
      nlinarith
  have Hlo:∀ y,S lo y≤t/2:=by
    intro y
    exact (hTop lo hlo hlo2 (t/(2*B)) hloBound y).trans_eq (by field_simp [hB.ne'];ring)
  have hSub:{y|t < S f y}⊆{y|t/2<S hi y}:=by
    intro y hy
    change t < S f y at hy
    have H:=hadd hi lo hhi hlo hhi2 hlo2 y
    rw [he] at H
    change t/2<S hi y
    linarith [Hlo y]
  have Hcheb:=cheb_square ν (hM hi hhi hhi2) (show 0≤t/2 by positivity)
  have H1:ν {y|t < S f y}*ENNReal.ofReal ((t/2)^2)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖hi x‖^2) ∂μ):=
    ((mul_le_mul_right' (measure_mono hSub) _).trans Hcheb).trans (h2 hi hhi hhi2)
  have HD:(∫⁻ x,ENNReal.ofReal (‖hi x‖^2) ∂μ)=(μ.withDensity (fun x=>ENNReal.ofReal (‖f x‖^2))) D:=by
    rw [withDensity_apply _ hD,←lintegral_indicator hD]
    apply lintegral_congr
    intro x
    by_cases hx:x∈D <;> simp [hi,hx]
  rw [HD] at H1
  have hT:ENNReal.ofReal t^2=4*ENNReal.ofReal ((t/2)^2):=by
    rw [←ENNReal.ofReal_pow ht.le,←show ENNReal.ofReal (4:ℝ)=(4:ℝ≥0∞) by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1;ring
  rw [hT]
  calc
    _ = 4*(ν {y|t < S f y}*ENNReal.ofReal ((t/2)^2)):=by ring
    _ ≤ 4*(ENNReal.ofReal (A^2)*(μ.withDensity (fun x=>ENNReal.ofReal (‖f x‖^2))) D):=mul_le_mul_left' H1 _
    _ = _:=by rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))];norm_num;ring
end
end R210.Actual
