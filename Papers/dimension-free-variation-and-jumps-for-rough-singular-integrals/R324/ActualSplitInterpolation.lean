import R324.ActualBalancedInterpolation
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
theorem actual_split_interpolation (T U:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hmU:∀f,BoundedData μ f→Measurable (U f))(hposU:∀f,BoundedData μ f→∀x,0≤U f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(U f x+U g x))
    {r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^r) ∂μ)≤Cr*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^s) ∂μ)≤Cs*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  refine actual_strong_from_two_truncated_tails hf.1.norm (hm _ hf) (fun x=>norm_nonneg _) (hpos _ hf)
     hr hrp hps hp ha _ _ ?_
  intro t ht
  let E: Set X:={x|a*t<‖f x‖}
  have hmE:MeasurableSet E:=measurableSet_lt measurable_const hf.1.norm
  let L:=E.indicator f
  let S:=Eᶜ.indicator f
  have hL:=hf.indicator hmE
  have hS':=hf.indicator hmE.compl
  have he:f=L+S:=by
    funext x
    change f x=E.indicator f x+Eᶜ.indicator f x
    by_cases hx:x∈E <;> simp [hx]
  have hh:{x|t<T f x}⊆{x|t/4<U L x}∪{x|t/4<U S x}:=by
    intro x hx
    by_contra hn
    have h1:¬t/4<U L x:=fun h=>hn (Or.inl h)
    have h2:¬t/4<U S x:=fun h=>hn (Or.inr h)
    have h3:=hSub L S hL hS' x
    rw [←he] at h3
    change t<T f x at hx
    linarith
  refine (measure_mono hh).trans ((measure_union_le _ _).trans ?_)
  have hhL:= (actual_power_markov (hmU _ hL) (hposU _ hL) (r:=r) ht hr).trans
    (mul_le_mul_left' (hR _ hL) _)
  have hhS:= (actual_power_markov (hmU _ hS') (hposU _ hS') (r:=s) ht (by linarith)).trans
    (mul_le_mul_left' (hS _ hS') _)
  unfold L at hhL
  unfold S at hhS
  rw [power_indicator_lintegral hf.1 hmE hr] at hhL
  rw [power_indicator_lintegral hf.1 hmE.compl (by linarith:0<s)] at hhS
  have hE':Eᶜ={x|‖f x‖≤a*t}:=by ext x; simp [E,not_lt]
  rw [hE'] at hhS
  unfold L S
  rw [hE']
  refine (add_le_add hhL hhS).trans_eq ?_
  unfold E
  ring
end
end R324
