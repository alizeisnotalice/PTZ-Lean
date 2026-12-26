import R256.ActualLuxCrossing
import Mathlib.MeasureTheory.Integral.Layercake

/-! Actual good-lambda integration and absorption on a genuine measure
space. The conditional crossing-window probability estimate is an explicit
premise of the application; this lemma itself is the complete
measure-theoretic receiver. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem rpow_scaled_tail_lt {u b p t : ℝ} (hu : 0≤u) (hb : 0<b)
    (hp : 0<p) (ht : 0<t) :
    t<(u/b)^p ↔ b*t^(1/p)<u := by
  have hs : (t^(1/p))^p=t := by
    rw [←Real.rpow_mul ht.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  nth_rewrite 1 [←hs]
  rw [Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht.le _) (div_nonneg hu hb.le) hp,lt_div_iff₀ hb,mul_comm]

theorem rpow_tail_le {u p t : ℝ} (hu : 0≤u) (hp : 0<p) (ht : 0<t) :
    t≤u^p ↔ t^(1/p)≤u := by
  have hs : (t^(1/p))^p=t := by
    rw [←Real.rpow_mul ht.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  nth_rewrite 1 [←hs]
  rw [Real.rpow_le_rpow_iff (Real.rpow_nonneg ht.le _) hu hp]

theorem lintegral_scaled_rpow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω→ℝ) (hU : ∀ x,0≤U x) (hm : Measurable U) (p b : ℝ) (hb : 0<b) :
    ∫⁻ x,ENNReal.ofReal ((U x/b)^p) ∂μ =
      ENNReal.ofReal ((b^p)⁻¹)*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ := by
  rw [←lintegral_const_mul _ (hm.pow_const _).ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (by positivity),Real.div_rpow (hU _) hb.le]
  congr 1
  rw [div_eq_inv_mul]

/-- Distributional good-lambda estimate integrated at all real p>0. The
strict left and first right tails and weak second right tail are preserved
exactly using the corresponding two versions of the layer-cake theorem.
No assumption that the distributions are atomless. -/
theorem actual_goodLambda_integrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Ω→ℝ) (hU : ∀ x,0≤U x) (hV : ∀ x,0≤V x)
    (hUm : Measurable U) (hVm : Measurable V)
    {p δ a : ℝ} (hp : 0<p) (hδ : 0<δ) (ha : 0≤a)
    (hgood : ∀ s>0,μ {x | 2*s<U x}≤μ {x | δ*s<V x}+ENNReal.ofReal a*μ {x | s≤U x}) :
    ENNReal.ofReal (((2:ℝ)^p)⁻¹)*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ ≤
      ENNReal.ofReal ((δ^p)⁻¹)*∫⁻ x,ENNReal.ofReal (V x^p) ∂μ+
        ENNReal.ofReal a*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ := by
  let F := fun x=>(U x/2)^p
  let G := fun x=>(V x/δ)^p
  let J := fun x=>U x^p
  have hFm : Measurable F := (hUm.div_const _).pow_const _
  have hGm : Measurable G := (hVm.div_const _).pow_const _
  have hJm : Measurable J := hUm.pow_const _
  have hFn : 0≤ᵐ[μ] F := Eventually.of_forall (fun x=>Real.rpow_nonneg (div_nonneg (hU _) (by norm_num)) _)
  have hGn : 0≤ᵐ[μ] G := Eventually.of_forall (fun x=>Real.rpow_nonneg (div_nonneg (hV _) hδ.le) _)
  have hJn : 0≤ᵐ[μ] J := Eventually.of_forall (fun x=>Real.rpow_nonneg (hU _) _)
  have htailJ : Measurable (fun t : ℝ=>μ {x | t≤J x}) :=
    (show Antitone (fun t : ℝ=>μ {x | t≤J x}) from fun t s h=>measure_mono (fun x hx=>h.trans hx)).measurable
  have htailG : Measurable (fun t : ℝ=>μ {x | t<G x}) :=
    (show Antitone (fun t : ℝ=>μ {x | t<G x}) from fun t s h=>measure_mono (fun x hx=>h.trans_lt hx)).measurable
  rw [←lintegral_scaled_rpow μ U hU hUm p 2 (by norm_num),
    ←lintegral_scaled_rpow μ V hV hVm p δ hδ]
  change (∫⁻ x,ENNReal.ofReal (F x) ∂μ)≤
    (∫⁻ x,ENNReal.ofReal (G x) ∂μ)+ENNReal.ofReal a*(∫⁻ x,ENNReal.ofReal (J x) ∂μ)
  rw [lintegral_eq_lintegral_meas_lt μ hFn hFm.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ hGn hGm.aemeasurable,
    lintegral_eq_lintegral_meas_le μ hJn hJm.aemeasurable,
    ←lintegral_const_mul _ htailJ,←lintegral_add_left htailG]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  let s := t^(1/p)
  have hs : 0<s := Real.rpow_pos_of_pos ht0 _
  have hF : {x | t<F x}={x | 2*s<U x} := by
    ext x
    exact rpow_scaled_tail_lt (hU x) (by norm_num) hp ht0
  have hG : {x | t<G x}={x | δ*s<V x} := by
    ext x
    exact rpow_scaled_tail_lt (hV x) hδ hp ht0
  have hJ : {x | t≤J x}={x | s≤U x} := by ext x; exact rpow_tail_le (hU x) hp ht0
  rw [hF,hG,hJ]
  exact hgood s hs

/-- Actual absorption at any coefficient smaller than 2^{-p}. Finite
U-moment is the truncation input of the original stopped good-lambda proof;
V may have infinite moment, in which case the bound is automatic. -/
theorem actual_goodLambda_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Ω→ℝ) (hU : ∀ x,0≤U x) (hV : ∀ x,0≤V x)
    (hUm : Measurable U) (hVm : Measurable V)
    {p δ a : ℝ} (hp : 0<p) (hδ : 0<δ) (ha : 0≤a)
    (ha' : a<((2:ℝ)^p)⁻¹)
    (hfinite : (∫⁻ x,ENNReal.ofReal (U x^p) ∂μ)≠⊤)
    (hgood : ∀ s>0,μ {x | 2*s<U x}≤μ {x | δ*s<V x}+ENNReal.ofReal a*μ {x | s≤U x}) :
    ∫⁻ x,ENNReal.ofReal (U x^p) ∂μ ≤
      ENNReal.ofReal (((δ^p)⁻¹)/(((2:ℝ)^p)⁻¹-a))*∫⁻ x,ENNReal.ofReal (V x^p) ∂μ := by
  let X := ∫⁻ x,ENNReal.ofReal (U x^p) ∂μ
  let Y := ∫⁻ x,ENNReal.ofReal (V x^p) ∂μ
  let c := ((2:ℝ)^p)⁻¹
  let d := (δ^p)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hca : 0<c-a := sub_pos.mpr ha'
  have hcoef : 0<d/(c-a) := div_pos hd hca
  change X≤ENNReal.ofReal (d/(c-a))*Y
  by_cases hY : Y=⊤
  · rw [hY,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hcoef))]
    exact le_top
  · have H := actual_goodLambda_integrated μ U V hU hV hUm hVm hp hδ ha hgood
    change ENNReal.ofReal c*X≤ENNReal.ofReal d*Y+ENNReal.ofReal a*X at H
    have HR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite⟩) H
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hd.le,ENNReal.toReal_ofReal ha] at HR
    have HR' : X.toReal≤d/(c-a)*Y.toReal := by
      rw [←mul_div_right_comm]
      exact (le_div_iff₀ hca).2 (by nlinarith)
    have hX : X≠⊤ := hfinite
    rw [←ENNReal.ofReal_toReal hX,←ENNReal.ofReal_toReal hY,←ENNReal.ofReal_mul hcoef.le]
    exact ENNReal.ofReal_le_ofReal HR'

end
end R256.Actual
