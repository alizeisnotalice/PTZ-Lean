import R210.ActualPolygonUpper
import R210.ActualDiskError
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma eLpNorm_power_eq (f:Plane→ℂ) {p:ℝ} (hp:0<p):
    (eLpNorm f (ENNReal.ofReal p) volume)^p=∫⁻ x,‖f x‖ₑ^p:=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul]
  rw [one_div,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]

lemma eLpNorm_pow4_integral {f:Plane→ℂ} (hf:MemLp f 4 volume):
    (eLpNorm f 4 volume)^4=ENNReal.ofReal (∫ x,‖f x‖^4):=by
  have H:=eLpNorm_power_eq f (p:=4) (by norm_num)
  norm_num [ENNReal.rpow_natCast] at H
  rw [H,←lintegral_eq_ofReal_integral_nonneg (square_norm_integrable hf) (fun x=>pow_nonneg (norm_nonneg _) _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simp [←ofReal_norm]

lemma realLpNorm_eq {f:Plane→ℂ} {p:ℝ} (hp:0<p) (hf:MemLp f (ENNReal.ofReal p) volume):
    (eLpNorm f (ENNReal.ofReal p) volume).toReal=(∫ x,‖f x‖^p)^(1/p):=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>Real.rpow_nonneg (norm_nonneg _) _) ((hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable)]
  congr 1
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp [←ofReal_norm]

def spatialTrunc (f:Plane→ℂ) (n:ℕ):Plane→ℂ:=(closedBall (0:Plane) (n:ℝ)).indicator f

lemma spatialTrunc_mem {f:Plane→ℂ} {p:ℝ≥0∞} (hf:MemLp f p volume) (n:ℕ):
    MemLp (spatialTrunc f n) p volume:=hf.indicator measurableSet_closedBall

lemma spatialTrunc_int {f:Plane→ℂ} (hf:MemLp f 2 volume) (n:ℕ):Integrable (spatialTrunc f n):=
  integrable_of_support_ball (spatialTrunc_mem hf n) (fun x hx=>indicator_of_notMem hx _)

lemma spatialTrunc_pointwise (f:Plane→ℂ) (x:Plane):
    ∀ᶠ n:ℕ in atTop, spatialTrunc f n x=f x:=by
  obtain ⟨n,hn⟩:=exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop n] with m hm
  unfold spatialTrunc
  rw [indicator_of_mem (show x∈closedBall (0:Plane) (m:ℝ) from by rw [mem_closedBall,dist_zero_right];exact hn.trans (by exact_mod_cast hm))]

lemma spatialTrunc_sub_norm (f:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖spatialTrunc f n x-f x‖≤‖f x‖:=by
  unfold spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ) <;> simp [h]

theorem spatialTrunc_eLpNorm_tendsto {f:Plane→ℂ} {p:ℝ} (hp:1≤p)
    (hf:MemLp f (ENNReal.ofReal p) volume):
    Tendsto (fun n=>eLpNorm (spatialTrunc f n-f) (ENNReal.ofReal p) volume) atTop (𝓝 0):=by
  have hp0:0<p:=by linarith
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp0.le]
  have H: Tendsto (fun n:ℕ=>∫⁻ x,‖spatialTrunc f n x-f x‖ₑ^p) atTop (𝓝 0):=by
    rw [←lintegral_zero]
    apply tendsto_lintegral_of_dominated_convergence' (fun x=>‖f x‖ₑ^p)
    · intro n;exact (((spatialTrunc_mem hf n).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const _)
    · intro n
      exact Eventually.of_forall fun x=>ENNReal.rpow_le_rpow (by simp only [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (spatialTrunc_sub_norm f n x)) hp0.le
    · rw [←eLpNorm_power_eq f hp0]
      exact (ENNReal.rpow_lt_top_of_nonneg hp0.le hf.eLpNorm_ne_top).ne
    · exact Eventually.of_forall fun x=>tendsto_const_nhds.congr' (by
        filter_upwards [spatialTrunc_pointwise f x] with n hn;rw [hn,sub_self,enorm_zero,ENNReal.zero_rpow_of_pos hp0])
  have H':Tendsto (fun n:ℕ=>(∫⁻ x,‖spatialTrunc f n x-f x‖ₑ^p)^(1/p)) atTop (𝓝 ((0:ℝ≥0∞)^(1/p))):=
    (ENNReal.continuous_rpow_const.tendsto _).comp H
  rw [ENNReal.zero_rpow_of_pos (by positivity:0<1/p)] at H'
  exact H'

theorem spatialTrunc_tendsto_L2 {f:Plane→ℂ} (hf:MemLp f 2 volume):
    Tendsto (fun n=>(spatialTrunc_mem hf n).toLp (spatialTrunc f n)) atTop (𝓝 (hf.toLp f)):=by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (spatialTrunc f) (spatialTrunc_mem hf) f hf]
  simpa using spatialTrunc_eLpNorm_tendsto (p:=2) (by norm_num) (show MemLp f (ENNReal.ofReal 2) volume by simpa using hf)

def TLinear (m:Symbol):L2→ₗ[ℂ]L2 where
  toFun:=T m
  map_add':=T_add m
  map_smul':=by
    intro c f
    apply F.injective
    rw [map_smul,T_fourier,T_fourier,map_smul]
    apply Lp.ext
    filter_upwards [frequency_ae m (c•F f),frequency_ae m (F f),Lp.coeFn_smul c (F f),Lp.coeFn_smul c (frequency m (F f))] with ξ h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h3,h4]
    simp [Pi.smul_apply,smul_eq_mul,h2]
    ring

def TContinuous (m:Symbol):L2→L[ℂ]L2:=
  (TLinear m).mkContinuous m.bounded.choose (T_norm_le m m.bounded.choose_spec)

lemma TContinuous_apply (m:Symbol) (f:L2):TContinuous m f=T m f:=rfl

end
end R210.Actual
