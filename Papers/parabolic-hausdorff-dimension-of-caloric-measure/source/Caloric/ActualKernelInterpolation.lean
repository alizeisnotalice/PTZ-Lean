import Caloric.ActualKernelJensen

/-! Exact positive-kernel interpolation from admissible L1 and Lp
input powers, using two genuine Hölder applications. No Riesz–Thorin
premise, and no need to assume a uniform conditional future-clock bound. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Function Real

variable {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem actual_geometric_holder (μ:Measure α)
    {F G:α→ℝ≥0∞} (hF:Measurable F) (hG:Measurable G)
    {a b:ℝ} (ha:0<a) (hb:0<b) (hab:a+b=1) :
    (∫⁻ x,F x^a*G x^b ∂μ)≤(∫⁻ x,F x ∂μ)^a*(∫⁻ x,G x ∂μ)^b := by
  have hpq : (1/a:ℝ).HolderConjugate (1/b) := by
    refine {inv_add_inv_eq_inv:=?_,left_pos:=by positivity,right_pos:=by positivity}
    simpa [one_div] using hab
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hF.pow_const a).aemeasurable (hG.pow_const b).aemeasurable
  change (∫⁻ x,F x^a*G x^b ∂μ)≤
    (∫⁻ x,(F x^a)^(1/a:ℝ) ∂μ)^(1/(1/a:ℝ))*
      (∫⁻ x,(G x^b)^(1/b:ℝ) ∂μ)^(1/(1/b:ℝ)) at h
  have h1 : a*(1/a)=1 := by field_simp [ha.ne']
  have h2 : b*(1/b)=1 := by field_simp [hb.ne']
  simp_rw [←ENNReal.rpow_mul,h1,h2,ENNReal.rpow_one,one_div_one_div] at h
  exact h

theorem actual_weighted_geometric_holder (μ:Measure α)
    {K F G:α→ℝ≥0∞} (hK:Measurable K) (hF:Measurable F) (hG:Measurable G)
    {a b:ℝ} (ha:0<a) (hb:0<b) (hab:a+b=1) :
    (∫⁻ x,K x*(F x^a*G x^b) ∂μ)≤
      (∫⁻ x,K x*F x ∂μ)^a*(∫⁻ x,K x*G x ∂μ)^b := by
  let ν := μ.withDensity K
  have h := actual_geometric_holder ν hF hG ha hb hab
  unfold ν at h
  let W:α→ℝ≥0∞:=(fun x=>F x^a)*(fun x=>G x^b)
  have hW:Measurable W:=(hF.pow_const a).mul (hG.pow_const b)
  change (∫⁻x,W x∂μ.withDensity K)≤(∫⁻x,F x∂μ.withDensity K)^a*(∫⁻x,G x∂μ.withDensity K)^b at h
  rw [lintegral_withDensity_eq_lintegral_mul μ hK hW,
    lintegral_withDensity_eq_lintegral_mul μ hK hF,
    lintegral_withDensity_eq_lintegral_mul μ hK hG] at h
  exact h

theorem actual_positive_kernel_two_holder (μ:Measure α) [SFinite μ] (ν:Measure β)
    {K:α→β→ℝ≥0∞} (hK:Measurable (uncurry K))
    {p q a:ℝ} (hp:1<p) (hq:1<q) (ha:0<a) (ha1:a<1)
    (hEq:1/q=a+(1-a)/p) {f:α→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻ t,(kernelAction μ K f t)^q ∂ν)≤
      (∫⁻ t,kernelAction μ K (fun s=>f s^q) t ∂ν)^(q*a)*
      (∫⁻ t,(kernelAction μ K (fun s=>f s^(q/p)) t)^p ∂ν)^(q*(1-a)/p) := by
  let b:=1-a
  have hb : 0<b := by unfold b;linarith
  have hab : a+b=1 := by unfold b;ring
  have hqq : 0<q := zero_lt_one.trans hq
  have hpp : 0<p := zero_lt_one.trans hp
  have hqp : 0<q/p := div_pos hqq hpp
  have hAB : q*a+(q/p)*b=1 := by
    have h := congrArg (fun z:ℝ=>q*z) hEq
    unfold b
    field_simp [hpp.ne',hqq.ne'] at h ⊢
    nlinarith
  have hMe (t:β) : Measurable (fun s=>K s t) :=
    hK.comp (measurable_id.prodMk measurable_const)
  let U (t:β) := kernelAction μ K (fun s=>f s^q) t
  let V (t:β) := kernelAction μ K (fun s=>f s^(q/p)) t
  have hU : Measurable U := kernelAction_measurable μ hK (hf.pow_const q)
  have hV : Measurable V := kernelAction_measurable μ hK (hf.pow_const (q/p))
  have hPt (s:α) : f s=(f s^q)^a*(f s^(q/p))^b := by
    rw [←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      ←ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hqq.le ha.le) (mul_nonneg hqp.le hb.le),
      hAB,ENNReal.rpow_one]
  have h1 (t:β) : kernelAction μ K f t≤U t^a*V t^b := by
    unfold kernelAction U V
    have he:(fun s=>K s t*f s)=(fun s=>K s t*((f s^q)^a*(f s^(q/p))^b)):=by
      funext s
      exact congrArg (fun z=>K s t*z) (hPt s)
    rw [he]
    exact actual_weighted_geometric_holder μ (hMe t) (hf.pow_const _) (hf.pow_const _) ha hb hab
  have h2 (t:β) : (kernelAction μ K f t)^q≤U t^(q*a)*(V t^p)^(q*b/p) := by
    have h := ENNReal.rpow_le_rpow (h1 t) hqq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqq.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
    rw [←ENNReal.rpow_mul,show p*(q*b/p)=b*q by field_simp [hpp.ne'] <;> ring,
      show q*a=a*q by ring]
    exact h
  have hA : 0<q*a := by positivity
  have hB : 0<q*b/p := by positivity
  have hAB' : q*a+q*b/p=1 := by
    rw [show q*b/p=(q/p)*b by ring]
    exact hAB
  apply (lintegral_mono h2).trans
  exact actual_geometric_holder ν hU (hV.pow_const _) hA hB hAB'

theorem actual_positive_kernel_interpolation (μ:Measure α) [SFinite μ] (ν:Measure β)
    {K:α→β→ℝ≥0∞} (hK:Measurable (uncurry K)) {p q a:ℝ}
    (hp:1<p) (hq:1<q) (ha:0<a) (ha1:a<1) (hEq:1/q=a+(1-a)/p)
    {f:α→ℝ≥0∞} (hf:Measurable f) {B1 Bp:ℝ≥0∞}
    (hL1:(∫⁻ t,kernelAction μ K (fun s=>f s^q) t ∂ν)≤B1*(∫⁻ s,f s^q ∂μ))
    (hLp:(∫⁻ t,(kernelAction μ K (fun s=>f s^(q/p)) t)^p ∂ν)≤Bp^p*(∫⁻ s,f s^q ∂μ)) :
    (∫⁻ t,(kernelAction μ K f t)^q ∂ν)^(1/q)≤
      B1^a*Bp^(1-a)*(∫⁻ s,f s^q ∂μ)^(1/q) := by
  let E := ∫⁻ s,f s^q ∂μ
  let b := 1-a
  have hb : 0<b := by unfold b;linarith
  have hqq : 0<q := zero_lt_one.trans hq
  have hpp : 0<p := zero_lt_one.trans hp
  have hA : 0<q*a := by positivity
  have hB : 0<q*b/p := by positivity
  have hAB : q*a+q*b/p=1 := by
    have h := congrArg (fun z:ℝ=>q*z) hEq
    unfold b
    field_simp [hpp.ne',hqq.ne'] at h ⊢
    nlinarith
  have hH := actual_positive_kernel_two_holder μ ν hK hp hq ha ha1 hEq hf
  change _≤_*(∫⁻ t,(kernelAction μ K (fun s=>f s^(q/p)) t)^p ∂ν)^(q*b/p) at hH
  have hI : (∫⁻ t,(kernelAction μ K f t)^q ∂ν)≤
      (B1*E)^(q*a)*(Bp^p*E)^(q*b/p) :=
    hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow hL1 hA.le) (ENNReal.rpow_le_rpow hLp hB.le))
  apply (ENNReal.rpow_le_rpow hI (by positivity : 0≤1/q)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hA.le,ENNReal.mul_rpow_of_nonneg _ _ hB.le,
    ←ENNReal.rpow_mul,show p*(q*b/p)=q*b by field_simp [hpp.ne'] <;> ring]
  have he : B1^(q*a)*E^(q*a)*(Bp^(q*b)*E^(q*b/p))=
      (B1^(q*a)*Bp^(q*b))*E := by
    calc
      _=(B1^(q*a)*Bp^(q*b))*(E^(q*a)*E^(q*b/p)) := by ac_rfl
      _=_ := by rw [←ENNReal.rpow_add_of_nonneg _ _ hA.le hB.le,hAB,ENNReal.rpow_one]
  rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/q),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/q),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show q*a*(1/q)=a by field_simp [hqq.ne'] <;> ring,
    show q*b*(1/q)=b by field_simp [hqq.ne'] <;> ring]

/-- Exact harmonic interpolation identity in the paper p=3/2. -/
lemma paper_interpolation_alpha {q:ℝ} (hq:1<q) (hq':q<3/2) :
    let a:=3/q-2
    0<a ∧ a<1 ∧ 1/q=a+(1-a)/(3/2:ℝ) := by
  dsimp
  have hq0 : 0<q := by linarith
  refine ⟨sub_pos.2 ((lt_div_iff₀ hq0).2 (by linarith)),
    (sub_lt_iff_lt_add).2 ((div_lt_iff₀ hq0).2 (by linarith)),?_⟩
  field_simp [hq0.ne'] <;> ring

end Caloric.Actual
