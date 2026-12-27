import R256.ActualMaskedJensen

/-! W6's actual weighted conditional bilinear estimate for a single
adapted sparse node (p≥2), with bounded nonnegative pairing inputs.
The finite density and ordinary integrability assumptions are displayed.
The last Doob/duality and weight exhaustion are separate. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_weighted_condExp_bdd (μ : @Measure Ω m0) (hm : m ≤ m0)
    (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (hwp : ∀ x,0<w x)
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    (F : Ω→ℝ) {T:ℝ} (hF : Integrable F (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    ∀ᵐ x ∂μ,0≤(μ.withDensity (fun x=>(w x:ℝ≥0∞)))[F|m] x ∧
      (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[F|m] x≤T := by
  let ν := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  have h1 := condExp_nonneg (μ:=ν) (m:=m) (Eventually.of_forall hFn)
  have h2 := condExp_mono (μ:=ν) (m:=m) hF (integrable_const T) (Eventually.of_forall hFb)
  rw [condExp_const hm T] at h2
  have h3 := (ae_withDensity_iff hw.coe_nnreal_ennreal).1 (h1.and h2)
  exact h3.mono (fun x H=>H (ne_of_gt (by exact_mod_cast hwp x)))

theorem actual_sparse_weighted_node (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (A E : Set Ω) (hA : MeasurableSet[m] A) (hE : MeasurableSet[m0] E)
    (hEA : E⊆A)
    (hbudget : ∀ D : Set Ω,MeasurableSet[m] D→(1/2:ℝ≥0∞)*μ (D∩A)≤μ (D∩E))
    (σ w : Ω→ℝ≥0) (hσ : Measurable[m0] σ) (hw : Measurable[m0] w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hpow : Integrable (fun x=>(σ x:ℝ)^(2-p)) μ)
    (hAp : ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|m] x*(μ[fun x=>(σ x:ℝ)|m] x)^(p-1)≤Q)
    (F G : Ω→ℝ) (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (hFb : ∀ x,F x≤T) (hGb : ∀ x,G x≤T) :
    IntegrableOn (fun x=>μ[fun x=>(σ x:ℝ)*F x|m] x*μ[fun x=>(w x:ℝ)*G x|m] x) A μ ∧
    (∫ x in A,μ[fun x=>(σ x:ℝ)*F x|m] x*μ[fun x=>(w x:ℝ)*G x|m] x ∂μ)≤
      (2:ℝ)^(p-1)*Q*(∫ x in E,(μ.withDensity (fun x=>(σ x:ℝ≥0∞)))[F|m] x*
        (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[G|m] x*(σ x:ℝ)^(2-p) ∂μ) := by
  let S := μ[fun x=>(σ x:ℝ)|m]
  let W := μ[fun x=>(w x:ℝ)|m]
  let F' := (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))[F|m]
  let G' := (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[G|m]
  let U := fun x=>F' x*G' x
  let L := μ[fun x=>(σ x:ℝ)*F x|m]
  let R := μ[fun x=>(w x:ℝ)*G x|m]
  let Y := μ[E.indicator (fun x=>(σ x:ℝ)^(2-p))|m]
  let q := (2:ℝ)-p
  let C := (2:ℝ)^(p-1)*Q
  have hq : q≤0 := by dsimp [q]; linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hS : ∀ᵐ x ∂μ,0<S x := by
    have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ
      (fun x=>(σ x:ℝ)) (fun x=>by exact_mod_cast hσp x) hσi
    simpa [indicator_univ,condExp_const hm (1:ℝ),S] using H
  have hW : ∀ᵐ x ∂μ,0<W x := by
    have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ
      (fun x=>(w x:ℝ)) (fun x=>by exact_mod_cast hwp x) hwi
    simpa [indicator_univ,condExp_const hm (1:ℝ),W] using H
  have hF' := actual_weighted_condExp_bdd μ hm σ hσ hσp F hF hFn hFb
  have hG' := actual_weighted_condExp_bdd μ hm w hw hwp G hG hGn hGb
  have hUn : ∀ᵐ x ∂μ,0≤U x ∧ U x≤T*T := by
    filter_upwards [hF',hG'] with x hx hy
    exact ⟨mul_nonneg hx.1 hy.1,mul_le_mul hx.2 hy.2 hy.1 hT⟩
  have hUi : StronglyMeasurable[m] U := stronglyMeasurable_condExp.mul stronglyMeasurable_condExp
  have hY := actual_sparse_negpow_half μ hm E hE (fun x=>(σ x:ℝ))
      (fun x=>by exact_mod_cast hσp x) hσi (q:=q) hq hpow
  have hB := actual_condExp_half_of_budget μ hm A E hA hE hbudget
  have hL := actual_condExp_density_prod μ hm σ hσ hσi F hF
  have hR := actual_condExp_density_prod μ hm w hw hwi G hG
  have hnode : ∀ᵐ x ∂μ,x∈A→L x*R x≤C*U x*Y x := by
    filter_upwards [hS,hW,hUn,hL,hR,hAp,hY,hB] with x hs hw' hu hl hr hap hy hb hx
    have hpowS : S x^(p-1)*S x^q=S x := by
      rw [←Real.rpow_add hs,show p-1+q=1 by dsimp [q]; ring,Real.rpow_one]
    have hAp' := mul_le_mul_of_nonneg_right hap (Real.rpow_nonneg hs.le q)
    change W x*S x^(p-1)*S x^q≤Q*S x^q at hAp'
    rw [mul_assoc,hpowS] at hAp'
    have hy' := hy (hb hx)
    change ((1/2:ℝ)^(1-q))*S x^q≤Y x at hy'
    have hinv : (2:ℝ)^(p-1)*(1/2:ℝ)^(1-q)=1 := by
      rw [show 1-q=p-1 by dsimp [q]; ring,Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2),
        Real.one_rpow,mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _))]
    have hy'' := mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (p-1))
    rw [←mul_assoc,hinv,one_mul] at hy''
    change L x=S x*F' x at hl
    change R x=W x*G' x at hr
    calc
      _ = W x*S x*U x := by rw [hl,hr]; dsimp [U]; ring
      _ ≤ Q*S x^q*U x := mul_le_mul_of_nonneg_right hAp' hu.1
      _ ≤ Q*((2:ℝ)^(p-1)*Y x)*U x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy'' hQ) hu.1
      _ = _ := by dsimp [C]; ring
  let U' := A.indicator U
  have hU'm : StronglyMeasurable[m] U' := hUi.indicator hA
  have hU'b : ∀ᵐ x ∂μ,‖U' x‖≤T*T := by
    filter_upwards [hUn] with x hx
    by_cases h : x∈A
    · simpa [U',h,Real.norm_of_nonneg hx.1] using hx.2
    · simp [U',h,mul_nonneg hT hT]
  have hYint : Integrable Y μ := integrable_condExp
  have hprod : Integrable (fun x=>U' x*Y x) μ :=
    hYint.bdd_mul' (hU'm.mono hm).aestronglyMeasurable hU'b
  have hprod' : Integrable (fun x=>U' x*E.indicator (fun x=>(σ x:ℝ)^q) x) μ :=
    (hpow.indicator hE).bdd_mul' (hU'm.mono hm).aestronglyMeasurable hU'b
  have hLRn : ∀ᵐ x ∂μ,0≤L x*R x := by
    filter_upwards [hL,hR,hS,hW,hF',hG'] with x hl hr hs hw' hf' hg'
    change L x=S x*F' x at hl
    change R x=W x*G' x at hr
    rw [hl,hr]
    exact mul_nonneg (mul_nonneg hs.le hf'.1) (mul_nonneg hw'.le hg'.1)
  have hdom : ∀ᵐ x ∂μ,‖A.indicator (fun x=>L x*R x) x‖≤C*(U' x*Y x) := by
    filter_upwards [hnode,hLRn] with x h hx
    by_cases hA' : x∈A
    · simpa [U',hA',Real.norm_of_nonneg hx,mul_assoc] using h hA'
    · simp [U',hA']
  have hdomI : Integrable (A.indicator (fun x=>L x*R x)) μ := (hprod.const_mul C).mono'
    ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono hm |>.indicator (hm _ hA)).aestronglyMeasurable hdom
  have hpull := condExp_mul_of_stronglyMeasurable_left hU'm hprod' (hpow.indicator hE)
  have hpullI : (∫ x,U' x*Y x ∂μ)=∫ x,U' x*E.indicator (fun x=>(σ x:ℝ)^q) x ∂μ := by
    rw [←integral_condExp (μ:=μ) (f:=fun x=>U' x*E.indicator (fun x=>(σ x:ℝ)^q) x) hm]
    exact integral_congr_ae hpull.symm
  refine ⟨(integrable_indicator_iff (hm _ hA)).mp hdomI,?_⟩
  change (∫ x in A,L x*R x ∂μ)≤C*(∫ x in E,U x*(σ x:ℝ)^q ∂μ)
  rw [←integral_indicator (hm _ hA)]
  calc
    _ ≤ ∫ x,C*(U' x*Y x) ∂μ := integral_mono_ae hdomI (hprod.const_mul C)
      (hdom.mono (fun x H=>(le_abs_self _).trans H))
    _ = _ := by
      rw [integral_const_mul,hpullI,←integral_indicator hE]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x∈E
      · simp [hx,U',hEA hx]
      · simp [hx]

end
end R256.Actual
