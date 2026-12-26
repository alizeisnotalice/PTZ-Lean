import Directional.SchwartzAxisConvolution
import Directional.ScalarDyadicHeat
import R324.ActualHeatPairSquareLp
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2100000

def dyadicRadius (j:ℤ):PosRadius:=⟨(2:ℝ)^j,by positivity⟩
def dyadicHeatSymbol (s:ℝ):ℂ:=
  ((Real.exp (-2*π^2*s^2)-Real.exp (-8*π^2*s^2)):ℝ)
lemma dyadicHeatSymbol_smooth:ContDiff ℝ ∞ dyadicHeatSymbol:=by
  unfold dyadicHeatSymbol
  apply Complex.ofRealCLM.contDiff.comp
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).sub (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))
lemma dyadicHeatSymbol_ne_zero {s:ℝ}(hs:s≠0):dyadicHeatSymbol s≠0:=by
  unfold dyadicHeatSymbol
  have h:-8*π^2*s^2  <  -2*π^2*s^2:=by nlinarith [mul_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (sq_pos_of_ne_zero hs)]
  exact_mod_cast (sub_pos.mpr (Real.exp_lt_exp.mpr h)).ne'

/-- Smooth compact annular profile; this is an actual symbol,
not a postulated multiplier. -/
structure AnnularSmoothSymbol where
  φ:SchwartzMap ℝ ℂ
  compact:HasCompactSupport (φ:ℝ → ℂ)
  zero_near:∃δ:ℝ,0 < δ∧∀x,|x| ≤ δ → φ x=0

def annularDivider (P:AnnularSmoothSymbol)(x:ℝ):ℂ:=P.φ x/dyadicHeatSymbol x
lemma annularDivider_smooth (P:AnnularSmoothSymbol):ContDiff ℝ ∞ (annularDivider P):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    obtain ⟨δ,hδ,hzero⟩:=P.zero_near
    have he:(fun _ :ℝ=> (0:ℂ))=ᶠ[𝓝 0] annularDivider P:=by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with y hy
      have hy':|y| ≤ δ:=by
        change dist y 0 < δ at hy
        simpa [Real.dist_eq] using hy.le
      simp [annularDivider,hzero y hy']
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  unfold annularDivider
  simp only [div_eq_mul_inv]
  exact P.φ.smooth'.contDiffAt.mul (dyadicHeatSymbol_smooth.contDiffAt.inv (dyadicHeatSymbol_ne_zero hx))
lemma annularDivider_compact (P:AnnularSmoothSymbol):HasCompactSupport (annularDivider P):=by
  apply HasCompactSupport.of_support_subset_isCompact P.compact
  intro x hx
  by_contra h
  have he:P.φ x=0:=Function.notMem_support.mp (fun h' => h (subset_closure h'))
  exact hx (by simp [annularDivider,he])
def annularDividerSchwartz (P:AnnularSmoothSymbol):SchwartzMap ℝ ℂ:=
  smoothCompactSchwartz (annularDivider P) (annularDivider_smooth P) (annularDivider_compact P)
lemma annularDivider_mul (P:AnnularSmoothSymbol)(s:ℝ):
    annularDividerSchwartz P s*dyadicHeatSymbol s=P.φ s:=by
  change annularDivider P s*dyadicHeatSymbol s=P.φ s
  by_cases h:s=0
  · subst s
    obtain ⟨δ,hδ,hzero⟩:=P.zero_near
    simp [annularDivider,hzero 0 (by simpa using hδ.le)]
  unfold annularDivider
  exact div_mul_cancel₀ _ (dyadicHeatSymbol_ne_zero h)

def basicAnnularSymbol:AnnularSmoothSymbol where
  φ:=smoothCompactSchwartz dyadicCutoff dyadicCutoff_smooth dyadicCutoff_compact
  compact:=dyadicCutoff_compact
  zero_near:=⟨1/2,by norm_num,fun x hx=> dyadicCutoff_zero_small hx⟩

def scaledLP (P:AnnularSmoothSymbol)(j:ℤ)(f:ℝ → ℂ):ℝ → ℂ:=
  axisSchwartzConv (dyadicRadius j) (1:ℝ) (schwartzInv P.φ) f

lemma scalarAxis_continuous_of_integrable (r:PosRadius)(K:SchwartzMap ℝ ℂ){f:ℝ → ℂ}
    (hf:Measurable f)(hi:Integrable f):Continuous (axisSchwartzConv r (1:ℝ) K f):=by
  let G:ℝ → ℂ:=fun x=> (r.val⁻¹:ℂ)*K (x/r.val)
  have hmG:Continuous G:=continuous_const.mul (K.continuous.comp (continuous_id.div_const _))
  obtain ⟨M,hM⟩:=K.decay' 0 0
  have hMg:∀x,‖G x‖ ≤ r.val⁻¹*M:=by
    intro x
    unfold G
    rw [norm_mul,←Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr r.property.le)]
    exact mul_le_mul_of_nonneg_left (by simpa using hM (x/r.val)) (inv_nonneg.mpr r.property.le)
  have hG:axisSchwartzConv r (1:ℝ) K f=shiftConvolution volume f id G:=by
    funext x
    unfold shiftConvolution
    rw [axisSchwartzConv_apply]
    simp only [smul_eq_mul,mul_one,id_eq]
    have he:=Measure.integral_comp_mul_left (fun y:ℝ=> K (y/r.val)*f (x-y)) r.val
    have hp:r.val≠0:=r.property.ne'
    simp_rw [mul_div_cancel_left₀ _ hp] at he
    rw [abs_of_pos (inv_pos.mpr r.property),Complex.real_smul] at he
    rw [he]
    rw [←integral_sub_left_eq_self (fun y:ℝ=> f y*G (x-y)) volume x]
    simp only [sub_sub_cancel]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold G
    rw [Complex.ofReal_inv]
    ring
  rw [hG]
  exact shiftConvolution_continuous _ hi measurable_id hmG hMg

lemma scalarHeat_fourier (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scalarHeat v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*ξ^2):ℂ)*𝓕 f ξ:=by
  rw [scalarHeat_eq_shift,actual_shiftConvolution_fourier _ measurable_const (integrable_const _) measurable_id hf hi]
  congr 1
  unfold shiftMultiplier
  simp only [id_eq,one_mul,RCLike.inner_apply',RCLike.conj_to_real]
  simpa only [mul_assoc] using gaussianReal_fourier_phase v ξ
lemma scalarHeatDifference_fourier (j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scalarHeatDifference j f) ξ=dyadicHeatSymbol ((dyadicRadius j).val*ξ)*𝓕 f ξ:=by
  have hSub:∀{g k:ℝ → ℂ},Integrable g → Integrable k → 
      𝓕 (fun x=> g x-k x) ξ=𝓕 g ξ-𝓕 k ξ:=by
    intro g k hg hk
    simp only [Real.fourierIntegral_eq,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hg) ((Real.fourierIntegral_convergent_iff ξ).2 hk)
  unfold scalarHeatDifference
  rw [hSub (scalarHeat_integrable _ hf hi) (scalarHeat_integrable _ hf hi),
    scalarHeat_fourier _ hf hi,scalarHeat_fourier _ hf hi,←sub_mul,dyadicHeatSymbol]
  rw [heatScale_succ_four]
  unfold heatScale dyadicRadius
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow,NNReal.coe_zpow]
  push_cast
  congr 2  <;>  ring

lemma scaledLP_fourier (P:AnnularSmoothSymbol)(j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scaledLP P j f) ξ=P.φ ((dyadicRadius j).val*ξ)*𝓕 f ξ:=by
  unfold scaledLP
  rw [axisSchwartzConv_fourier _ _ _ hf hi,schwartzInv_fourier]
  congr 2
  simp [RCLike.inner_apply',RCLike.conj_to_real]

/-- Actual scalar LP projection is the physical annular kernel applied
to the bona fide Gaussian difference, by exact Fourier identity and
inversion of two continuous integrable outputs. -/
theorem scaledLP_eq_heat (P:AnnularSmoothSymbol)(j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f):
    scaledLP P j f=axisSchwartzConv (dyadicRadius j) (1:ℝ) (schwartzInv (annularDividerSchwartz P)) (scalarHeatDifference j f):=by
  let K:=schwartzInv (annularDividerSchwartz P)
  let G:=scaledLP P j f
  let H:=axisSchwartzConv (dyadicRadius j) (1:ℝ) K (scalarHeatDifference j f)
  have hiD:Integrable (scalarHeatDifference j f):=
    (scalarHeat_integrable _ hf hi).sub (scalarHeat_integrable _ hf hi)
  have hmD:=scalarHeatDifference_measurable j hf
  have hGi:Integrable G:=axisSchwartzConv_integrable _ _ _ hf hi
  have hHi:Integrable H:=axisSchwartzConv_integrable _ _ _ hmD hiD
  have hGc:Continuous G:=scalarAxis_continuous_of_integrable _ _ hf hi
  have hHc:Continuous H:=scalarAxis_continuous_of_integrable _ _ hmD hiD
  have hF:∀ξ:ℝ,𝓕 G ξ=𝓕 H ξ:=by
    intro ξ
    change 𝓕 (scaledLP P j f) ξ=_
    rw [scaledLP_fourier P j hf hi]
    unfold H K
    rw [axisSchwartzConv_fourier _ _ _ hmD hiD,schwartzInv_fourier,scalarHeatDifference_fourier j hf hi]
    simp only [RCLike.inner_apply',RCLike.conj_to_real,one_mul,←mul_assoc]
    rw [annularDivider_mul]
  have hFG:Integrable (𝓕 G):=by
    have he:∀ξ:ℝ,𝓕 G ξ=P.φ ((dyadicRadius j).val*ξ)*𝓕 f ξ:=scaledLP_fourier P j hf hi
    change Integrable (fun ξ:ℝ=>𝓕 G ξ)
    simp_rw [he]
    have hI:Integrable (fun ξ:ℝ=> P.φ ((dyadicRadius j).val*ξ)):=by
      have h:Integrable (P.φ:ℝ→ℂ) volume:=P.φ.integrable
      exact (integrable_comp_mul_left_iff (P.φ:ℝ→ℂ) (dyadicRadius j).property.ne').2 h
    simpa only [mul_comm] using hI.bdd_mul (VectorFourier.fourierIntegral_continuous (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi).aestronglyMeasurable
      ⟨∫x:ℝ,‖f x‖,fun ξ=> VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  have hFH:Integrable (𝓕 H):=by
    rw [←funext hF];exact hFG
  have hEq:=funext hF
  funext x
  change G x=H x
  rw [←hGc.fourier_inversion hGi hFG,←hHc.fourier_inversion hHi hFH,hEq]

end
end Directional
