import R324.ActualTwoTailInterpolation
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
def BoundedData (μ:Measure X)(f:X→ℂ):Prop:=
  Measurable f ∧ Integrable f μ ∧ ∃M:ℝ,0≤M∧∀x,‖f x‖≤M
lemma BoundedData.indicator {f:X→ℂ}(hf:BoundedData μ f){E:Set X}(hE:MeasurableSet E):
    BoundedData μ (E.indicator f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨hm.indicator hE,hi.indicator hE,M,hM,fun x=>?_⟩
  by_cases hx:x∈E
  · simpa [Set.indicator_of_mem hx] using hB x
  · simpa [Set.indicator_of_notMem hx] using hM
lemma power_indicator_lintegral {f:X→ℂ}(hm:Measurable f){E:Set X}(hE:MeasurableSet E){r:ℝ}(hr:0<r):
    (∫⁻x,ENNReal.ofReal (‖E.indicator f x‖^r) ∂μ)=∫⁻x in E,ENNReal.ofReal (‖f x‖^r) ∂μ:=by
  rw [←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈E <;> simp [hx,Real.zero_rpow hr.ne']
lemma actual_power_markov {F:X→ℝ}(hm:Measurable F)(hF:∀x,0≤F x){t r:ℝ}(ht:0<t)(hr:0<r):
    μ {x|t/4<F x}≤ENNReal.ofReal (4^r)*ENNReal.ofReal (t^(-r))*(∫⁻x,ENNReal.ofReal ((F x)^r) ∂μ):=by
  have ht4:0<t/4:=by positivity
  let z:=ENNReal.ofReal ((t/4)^r)
  have hz:z≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht4 _))
  have hzt:z≠⊤:=ENNReal.ofReal_ne_top
  have hM:=meas_ge_le_lintegral_div (μ:=μ) ((hm.pow_const r).ennreal_ofReal.aemeasurable) hz hzt
  refine (measure_mono (show {x|t/4<F x}⊆{x|z≤ENNReal.ofReal (F x^r)} from ?_)).trans (hM.trans_eq ?_)
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht4.le (le_of_lt hx) hr.le)
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  unfold z
  rw [←ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht4 _),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [Real.div_rpow ht.le (by norm_num:0≤(4:ℝ)),Real.rpow_neg ht.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht r),ne_of_gt (Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) r)]
/-- Actual sublinear interpolation on bounded integrable data. The coarse
    factor 2 allows operators built from finite Euclidean square sums. -/
theorem actual_sublinear_interpolation (T:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(T f x+T g x))
    {r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^r) ∂μ)≤Cr*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^s) ∂μ)≤Cs*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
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
  have hh:{x|t<T f x}⊆{x|t/4<T L x}∪{x|t/4<T S x}:=by
    intro x hx
    by_contra hn
    have h1:¬t/4<T L x:=fun h=>hn (Or.inl h)
    have h2:¬t/4<T S x:=fun h=>hn (Or.inr h)
    have h3:=hSub L S hL hS' x
    rw [←he] at h3
    change t<T f x at hx
    linarith
  refine (measure_mono hh).trans ((measure_union_le _ _).trans ?_)
  have hhL:= (actual_power_markov (hm _ hL) (hpos _ hL) (r:=r) ht hr).trans
    (mul_le_mul_left' (hR _ hL) _)
  have hhS:= (actual_power_markov (hm _ hS') (hpos _ hS') (r:=s) ht (by linarith)).trans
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
