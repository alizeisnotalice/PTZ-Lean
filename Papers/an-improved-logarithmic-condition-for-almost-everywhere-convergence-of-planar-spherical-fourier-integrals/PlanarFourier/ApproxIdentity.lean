import PlanarFourier.Grid
import R210.ActualL2Convolution
import R210.ActualFourierDerivative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Normed.Group.Tannery

/- Canonical consolidated source component: PlanarFourier.DyadicKernel -/




namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology SchwartzMap
noncomputable section

def ζbump : ContDiffBump (0:E):=⟨1,2,by norm_num,by norm_num⟩

def zeta (R:ℝ)(hR:0<R):𝓢(E,ℂ):=
  R493.actualSchwartzOfCompact (fun ξ=>↑ (ζbump (R⁻¹ • ξ)))
    (Complex.ofRealCLM.contDiff.comp (ζbump.contDiff.comp (by fun_prop)))
    (by
      apply HasCompactSupport.intro (isCompact_closedBall (0:E) (2*R))
      intro x hx
      change (ζbump (R⁻¹•x):ℂ)=0
      rw [ζbump.zero_of_le_dist,Complex.ofReal_zero]
      have hd:2*R<dist x 0:=lt_of_not_ge hx
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
      rw [inv_mul_eq_div]
      rw [le_div_iff₀ hR]
      simpa [dist_zero_right] using hd.le)

lemma zeta_apply (R:ℝ)(hR:0<R)(ξ:E):zeta R hR ξ=↑ (ζbump (R⁻¹•ξ)):=rfl

lemma zeta_one {R:ℝ}(hR:0<R){ξ:E}(hξ:‖ξ‖ ≤ R) : zeta R hR ξ=1:=by
  rw [zeta_apply,ζbump.one_of_mem_closedBall,Complex.ofReal_one]
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_eq_div]
  rw [div_le_iff₀ hR]
  simpa [ζbump] using hξ

lemma zeta_zero {R:ℝ}(hR:0<R){ξ:E}(hξ:2*R ≤ ‖ξ‖) : zeta R hR ξ=0:=by
  rw [zeta_apply,ζbump.zero_of_le_dist,Complex.ofReal_zero]
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_eq_div]
  exact (le_div_iff₀ hR).mpr hξ

lemma zeta_bounds {R:ℝ}(hR:0<R)(ξ:E):
    (zeta R hR ξ).im=0 ∧ 0 ≤ (zeta R hR ξ).re ∧ (zeta R hR ξ).re ≤ 1 := by
  rw [zeta_apply]
  simp [ζbump.nonneg,ζbump.le_one]

def zetaSpectrum (R:ℝ)(hR:0<R):Spectrum:=spectrumOfSchwartz (zeta R hR)

def baseKernel : 𝓢(E,ℂ):=(SchwartzMap.fourierTransformCLE ℂ).symm (zeta 1 zero_lt_one)

lemma baseKernel_is_inverse : (⇑baseKernel : E → ℂ)=𝓕⁻ (⇑ (zeta 1 zero_lt_one)):=by
  rw [baseKernel,SchwartzMap.fourierTransformCLE_symm_apply]

lemma baseKernel_mass : (∫ x,baseKernel x)=1:=by
  have H:SchwartzMap.fourierTransformCLE ℂ baseKernel=zeta 1 zero_lt_one:=
    (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _
  have Hz:=congrArg (fun s:𝓢(E,ℂ)=>s 0) H
  change (𝓕 (⇑baseKernel)) 0=zeta 1 zero_lt_one 0 at Hz
  rw [Real.fourierIntegral_eq'] at Hz
  simpa [inner_zero_right,Complex.exp_zero,one_smul,zeta_one zero_lt_one (by simp : ‖ (0:E)‖≤1)] using Hz

lemma scaledKernel_inverse {R:ℝ}(hR:0<R)(x:E) :
    (zetaSpectrum R hR).inverse x=(R^2:ℝ) • baseKernel (R•x) :=by
  rw [Spectrum.inverse,baseKernel_is_inverse,Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  let H:E → ℂ:=fun ξ=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ (R•x))*Complex.I) • zeta 1 zero_lt_one ξ
  have hscale:=Measure.integral_comp_smul_of_nonneg (volume:Measure E) H R⁻¹
    (hR:=inv_nonneg.mpr hR.le)
  have hdim:Module.finrank ℝ E=2:=by simp [E,R210.Actual.Plane,R493.DVec]
  rw [hdim,inv_pow,inv_inv] at hscale
  unfold H at hscale
  convert hscale using 2
  · funext ξ
    change Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I) • zeta R hR ξ=_
    congr 1
    · rw [real_inner_smul_left,real_inner_smul_right]
      field_simp [hR.ne']
    · simp [zeta_apply]

lemma scaledKernel_mass {R:ℝ}(hR:0<R):(∫ x,(zetaSpectrum R hR).inverse x)=1:=by
  simp_rw [scaledKernel_inverse hR]
  rw [integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg (volume:Measure E) _ R (hR:=hR.le)]
  have hd:Module.finrank ℝ E=2:=by simp [E,R210.Actual.Plane,R493.DVec]
  rw [hd,baseKernel_mass,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),one_smul]

/-- Uniform Schwartz decay of order three, obtained from actual mathlib
Schwartz seminorms, including at the origin. -/
lemma baseKernel_decay : ∃ C:ℝ,0<C ∧ ∀ x, ‖baseKernel x‖≤ C / (1+‖x‖)^3 :=by
  let C0 := (SchwartzMap.seminorm ℝ 0 0) baseKernel
  let C3 := (SchwartzMap.seminorm ℝ 3 0) baseKernel
  refine ⟨8*(1+C0+C3),by positivity,?_⟩
  intro x
  rw [le_div_iff₀ (by positivity)]
  have h0:=SchwartzMap.norm_le_seminorm ℝ baseKernel x
  have h3:=SchwartzMap.norm_pow_mul_le_seminorm ℝ baseKernel 3 x
  change ‖baseKernel x‖≤C0 at h0
  change ‖x‖^3*‖baseKernel x‖≤C3 at h3
  by_cases hx : ‖x‖ ≤ 1
  · have H:(1+‖x‖)^3≤8:=by
      calc
        _ ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left H (norm_nonneg (baseKernel x)),show 0≤C3 by positivity]
  · have H:(1+‖x‖)^3≤8*‖x‖^3:=by
      calc
        _ ≤ (2*‖x‖)^3 := pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge hx]) _
        _ = _ := by ring
    have Hb := mul_le_mul_of_nonneg_left H (norm_nonneg (baseKernel x))
    have hC0 :0≤C0:=by positivity
    linarith [show ‖baseKernel x‖*(8*‖x‖^3)=8*(‖x‖^3*‖baseKernel x‖) by ring]

lemma scaledKernel_decay (C:ℝ)(hC:∀x, ‖baseKernel x‖≤C/(1+‖x‖)^3)
    {R:ℝ}(hR:0<R)(x:E) :
    ‖ (zetaSpectrum R hR).inverse x‖≤C*R^2/(1+R*‖x‖)^3:=by
  rw [scaledKernel_inverse hR,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=mul_le_mul_of_nonneg_left (hC (R•x)) (sq_nonneg R)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR.le] at H
  convert H using 1 <;> ring

def smoothDyadic (f:ActualL2)(j:ℕ)(x:E):ℂ:=
  pointwiseT (zetaSpectrum (2^j) (by positivity)).symbol f x

lemma smoothDyadic_conv (f:ActualL2)(j:ℕ)(x:E):
    smoothDyadic f j x=∫ y,(zetaSpectrum (2^j) (by positivity)).inverse (x-y)*f y:=
  actual_L2_convolution _ f x

def dyadicErrorSymbol (j:ℕ):Symbol:=
  (diskSymbol ((2:ℝ)^j)).sub (zetaSpectrum (2^j) (by positivity)).symbol

lemma dyadicError_support (j:ℕ)(ξ:E)
    (h:ξ ∉ radialBand ((2:ℝ)^j) ((2:ℝ)^(j+1))):dyadicErrorSymbol j ξ=0:=by
  change diskSymbol (2^j) ξ-zeta (2^j) (by positivity) ξ=0
  rw [diskSymbol_at]
  by_cases hξ:‖ξ‖≤ (2:ℝ)^j
  · simp [hξ,zeta_one (by positivity) hξ]
  · have hb:((2:ℝ)^(j+1))<‖ξ‖:=by
      exact lt_of_not_ge (fun hb=>h ⟨lt_of_not_ge hξ,hb⟩)
    rw [if_neg hξ,zeta_zero (by positivity) (by simpa [pow_succ,mul_comm] using hb.le)]
    simp

lemma dyadicError_bound (j:ℕ)(ξ:E):‖dyadicErrorSymbol j ξ‖≤1:=by
  change ‖diskSymbol (2^j) ξ-zeta (2^j) (by positivity) ξ‖≤1
  rw [diskSymbol_at]
  by_cases hξ:‖ξ‖≤ (2:ℝ)^j
  · simp [hξ,zeta_one (by positivity) hξ]
  · rw [if_neg hξ,zero_sub,norm_neg,zeta_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ζbump.nonneg]
    exact ζbump.le_one

lemma smoothDyadic_ae (f:ActualL2)(j:ℕ):
    smoothDyadic f j=ᵐ[volume] T (zetaSpectrum (2^j) (by positivity)).symbol f:=by
  apply pointwiseT_ae
  refine ⟨2*(2:ℝ)^j,fun ξ hξ=>?_⟩
  have hn:¬ ‖ξ‖≤2*(2:ℝ)^j:=by simpa [mem_closedBall,dist_zero_right] using hξ
  exact zeta_zero (by positivity) (le_of_lt (lt_of_not_ge hn))

theorem dyadic_errors_vanish (f:ActualL2):
    ∀ᵐ x ∂ (volume:Measure E),Tendsto (fun j=> S f (2^j) x-smoothDyadic f j x) atTop (𝓝 0):=by
  let m:=dyadicErrorSymbol
  have hBudget:=shell_error_energy f m dyadicError_support dyadicError_bound
  have hAE:=ae_tendsto_zero_of_energy_budget (fun j=> (T (m j) f: E → ℂ))
    (fun _=>Lp.aestronglyMeasurable _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBudget)
  have H:∀ᵐ x∂ (volume:Measure E),∀j,S f (2^j) x-smoothDyadic f j x=T (m j) f x:=by
    rw [ae_all_iff]
    intro j
    filter_upwards [S_ae f ((2:ℝ)^j),smoothDyadic_ae f j,
      Lp.coeFn_sub (T (diskSymbol (2^j)) f) (T (zetaSpectrum (2^j) (by positivity)).symbol f)] with x h1 h2 h3
    rw [h1,h2]
    rw [←T_subsymbol] at h3
    change T (m j) f x=(T (diskSymbol (2^j)) f:E→ℂ) x-(T (zetaSpectrum (2^j) (by positivity)).symbol f:E→ℂ) x at h3
    exact h3.symm
  filter_upwards [hAE,H] with x hx h
  exact hx.congr (fun j=>(h j).symm)

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.LebesguePoint -/





namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology SchwartzMap
open Filter
noncomputable section

def osc (f:ActualL2)(x:E)(r:ℝ):ℝ:=
  (∫ y in closedBall x r, ‖f y-f x‖)/(Real.pi*r^2)

lemma osc_nonneg (f:ActualL2)(x:E)(r:ℝ):0≤osc f x r:=by
  unfold osc
  exact div_nonneg (integral_nonneg (fun _=>norm_nonneg _)) (by positivity)

lemma osc_int (f:ActualL2)(x:E)(r:ℝ):
    IntegrableOn (fun y=>‖f y-f x‖) (closedBall x r):=by
  have h:=((Lp.memLp f).locallyIntegrable (by norm_num : (1:ℝ≥0∞)≤2)).integrableOn_isCompact
    (isCompact_closedBall x r)
  have hC:IntegrableOn (fun _:E=>f x) (closedBall x r):=
    (locallyIntegrable_const (μ:=(volume:Measure E)) (f x)).integrableOn_isCompact (isCompact_closedBall x r)
  exact (h.sub hC).norm

lemma volumeReal_ball (x:E){r:ℝ}(hr:0≤r):
    (volume (closedBall x r)).toReal=Real.pi*r^2:=by
  rw [EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_nonneg]
  ring

theorem ae_osc_zero (f:ActualL2):
    ∀ᵐ x∂ (volume:Measure E),Tendsto (osc f x) (𝓝[>] 0) (𝓝 0):=by
  have H:LocallyIntegrable (f:E → ℂ) (volume:Measure E):=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  filter_upwards [(Besicovitch.vitaliFamily (volume:Measure E)).ae_tendsto_average_norm_sub H] with x hx
  apply (hx.comp (Besicovitch.tendsto_filterAt volume x)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr':0<r:=hr
  simp only [Function.comp_apply,setAverage_eq,measureReal_def,volumeReal_ball x hr'.le,smul_eq_mul,osc]
  ring

lemma osc_large_bound (f:ActualL2)(x:E){r:ℝ}(hr:0<r):
    osc f x r≤ ‖f x‖+‖f‖/(Real.sqrt Real.pi*r):=by
  let B:=closedBall x r
  let μ:Measure E:=volume.restrict B
  have hV: μ univ=ENNReal.ofReal (Real.pi*r^2):=by
    dsimp [μ,B]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,EuclideanSpace.volume_closedBall_fin_two,
      ←ENNReal.ofReal_pow hr.le,←ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    ring
  haveI:IsFiniteMeasure μ:=⟨by rw [hV];exact ENNReal.ofReal_lt_top⟩
  have hf:MemLp (f:E → ℂ) 2 μ:=(Lp.memLp f).mono_measure Measure.restrict_le_self
  have hOne:MemLp (fun _:E=>(1:ℂ)) 2 μ:=memLp_const _
  have hCS:=integral_mul_norm_le_Lp_mul_Lq
    (μ:=μ) (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (by simpa using hf) (by simpa using hOne)
  -- the underlying L² estimate in the ball: Cauchy–Schwarz against 1.
  have hI: (∫ y,‖f y‖ ∂μ)≤‖f‖*(Real.sqrt Real.pi*r):=by
    have hCS':(∫ y,‖f y‖∂μ) ≤ Real.sqrt (∫ y,‖f y‖^2 ∂μ)*Real.sqrt (Real.pi*r^2):=by
      simpa [Real.sqrt_eq_rpow,Real.rpow_two,norm_one,one_mul,Real.one_rpow,integral_const,hV,measureReal_def,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*r^2)] using hCS
    have hNorm:(∫ y,‖f y‖^2∂μ)≤‖f‖^2:=by
      rw [l2_energy]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _=>sq_nonneg _) (l2_energy_integrable f)
    have hs:Real.sqrt (‖f‖^2)=‖f‖:=Real.sqrt_sq (norm_nonneg _)
    rw [Real.sqrt_mul Real.pi_nonneg,Real.sqrt_sq hr.le] at hCS'
    exact hCS'.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hNorm).trans_eq hs) (by positivity))
  have hOsc:(∫ y,‖f y-f x‖∂μ)≤ (∫ y,‖f y‖∂μ)+(Real.pi*r^2)*‖f x‖:=by
    have hF1: Integrable (fun y=>‖f y‖) μ:=(MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) hf).norm
    have hI1:Integrable (fun _:E=>‖f x‖) μ:=integrable_const _
    have H:(∫ y,‖f y-f x‖∂μ)≤∫ y,‖f y‖+‖f x‖∂μ:=
      integral_mono_ae (osc_int f x r) (hF1.add hI1) (Eventually.of_forall (fun y=>norm_sub_le _ _))
    rw [integral_add hF1 hI1,integral_const,measureReal_def,hV,ENNReal.toReal_ofReal (by positivity)] at H
    simpa [smul_eq_mul] using H
  unfold osc
  change (∫ y,‖f y-f x‖∂μ)/(Real.pi*r^2) ≤ _
  rw [div_le_iff₀ (by positivity)]
  have hpi:=Real.sq_sqrt Real.pi_nonneg
  have hσ:Real.sqrt Real.pi*r>0:=by positivity
  have hEq:(‖f x‖+‖f‖/(Real.sqrt Real.pi*r))*(Real.pi*r^2)=
      ‖f‖*(Real.sqrt Real.pi*r)+(Real.pi*r^2)*‖f x‖:=by
    rw [show Real.pi*r^2=(Real.sqrt Real.pi*r)^2 from by rw [mul_pow,hpi]]
    field_simp [hσ.ne'] <;> ring
  rw [hEq]
  exact hOsc.trans (add_le_add_right hI _)

lemma osc_uniform (f:ActualL2)(x:E)
    (h:Tendsto (osc f x) (𝓝[>] 0) (𝓝 0)):
    ∃ D:ℝ,0≤D∧∀ r>0,osc f x r≤D:=by
  obtain ⟨r0,hr0,hlocal⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  have hr0':0<r0:=hr0
  have hDen0:0<Real.sqrt Real.pi*r0:=mul_pos (Real.sqrt_pos.2 Real.pi_pos) hr0'
  let D:=1+‖f x‖+‖f‖/(Real.sqrt Real.pi*r0)
  have hD:0≤D:=by
    unfold D
    exact add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (div_nonneg (norm_nonneg _) hDen0.le)
  refine ⟨D,hD,fun r hr=>?_⟩
  by_cases hsmall:r≤r0
  · have H:=hlocal ⟨hr,hsmall⟩
    change osc f x r < 1 at H
    dsimp [D]
    linarith [norm_nonneg (f x),div_nonneg (norm_nonneg f) hDen0.le]
  · have H:=osc_large_bound f x hr
    apply H.trans
    dsimp [D]
    have hDen:Real.sqrt Real.pi*r0≤Real.sqrt Real.pi*r:=
      mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (Real.sqrt_nonneg _)
    linarith [div_le_div_of_nonneg_left (norm_nonneg f) hDen0 hDen]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.ApproxIdentity -/

namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology SchwartzMap BigOperators
open Filter
noncomputable section

def ballDecayWeight (R C:ℝ)(l:ℕ):ℝ:=8*C*R^2/((2:ℝ)^l)^3

/-- Pointwise geometric ball-envelope for the actual scaled Schwartz
kernel. The least dyadic ball containing x-y contributes a term
dominating the kernel, so no partition boundary is dropped. -/
lemma kernel_ball_envelope (C:ℝ)(hC:0<C)
    (hd:∀x,‖baseKernel x‖≤C/(1+‖x‖)^3)
    {R:ℝ}(hR:0<R)(x y:E):
    ENNReal.ofReal ‖ (zetaSpectrum R hR).inverse (x-y)‖≤
      ∑'l:ℕ,(closedBall x ((2:ℝ)^l/R)).indicator
        (fun _=>ENNReal.ofReal (ballDecayWeight R C l)) y:=by
  have hex:∃ l:ℕ,R*‖x-y‖≤ (2:ℝ)^l:=
    (eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop _))
      |>.imp (fun l h=>h l le_rfl)
  let l:=Nat.find hex
  have hl:R*‖x-y‖≤ (2:ℝ)^l:=Nat.find_spec hex
  have hm:y∈closedBall x ((2:ℝ)^l/R):=by
    rw [mem_closedBall,dist_comm,dist_eq_norm,le_div_iff₀ hR,mul_comm]
    exact hl
  have hsmall:(2:ℝ)^l≤2*(1+R*‖x-y‖):=by
    by_cases hz:l=0
    · rw [hz,pow_zero]
      nlinarith [mul_nonneg hR.le (norm_nonneg (x-y))]
    · have hlt:l-1<l:=by omega
      have H:=Nat.find_min hex (m:=l-1) hlt
      have H':(2:ℝ)^(l-1)<R*‖x-y‖:=lt_of_not_ge H
      have hp:(2:ℝ)^l=(2:ℝ)^(l-1)*2:=by
        rw [←pow_succ];congr;omega
      rw [hp]
      linarith
  have hpow:((2:ℝ)^l)^3 ≤ 8*(1+R*‖x-y‖)^3:=by
    calc
      _ ≤ (2*(1+R*‖x-y‖))^3 := pow_le_pow_left₀ (by positivity) hsmall _
      _ = _ := by ring
  have H:=scaledKernel_decay C hd hR (x-y)
  have hW:‖ (zetaSpectrum R hR).inverse (x-y)‖ ≤ ballDecayWeight R C l:=by
    apply H.trans
    unfold ballDecayWeight
    apply (div_le_div_iff₀ (by positivity : 0<(1+R*‖x-y‖)^3) (by positivity : 0<((2:ℝ)^l)^3)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0≤C*R^2)]
  exact (ENNReal.ofReal_le_ofReal hW).trans (by
    have H:=ENNReal.le_tsum (f:=fun k:ℕ=>(closedBall x ((2:ℝ)^k/R)).indicator
      (fun _=>ENNReal.ofReal (ballDecayWeight R C k)) y) l
    rwa [indicator_of_mem hm] at H)

def oscEnvelope (C:ℝ)(f:ActualL2)(x:E)(j l:ℕ):ℝ:=
  8*C*Real.pi*((1/2:ℝ)^l)*osc f x ((2:ℝ)^l/(2:ℝ)^j)

lemma oscEnvelope_nonneg (hC:0≤C)(f:ActualL2)(x:E)(j l:ℕ):0≤oscEnvelope C f x j l:=by
  unfold oscEnvelope
  exact mul_nonneg (by positivity) (osc_nonneg f x _)

lemma oscEnvelope_tendsto_zero (C:ℝ)(hC:0<C)(f:ActualL2)(x:E)
    (h:Tendsto (osc f x) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun j=>∑'l,oscEnvelope C f x j l) atTop (𝓝 0):=by
  obtain ⟨D,hD,hAll⟩:=osc_uniform f x h
  let b:ℕ → ℝ:=fun l=>8*C*Real.pi*((1/2:ℝ)^l)*D
  have hs:Summable b:=by
    unfold b
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left (8*C*Real.pi*D)
  have hTerm (l:ℕ):Tendsto (fun j=>oscEnvelope C f x j l) atTop (𝓝 0):=by
    have hR:Tendsto (fun j:ℕ=>(2:ℝ)^l/(2:ℝ)^j) atTop (𝓝[>] 0):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun j=>by change 0<(2:ℝ)^l/(2:ℝ)^j;positivity)⟩
      exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
    simpa [oscEnvelope] using (h.comp hR).const_mul (8*C*Real.pi*((1/2:ℝ)^l))
  have hm (j l:ℕ):‖oscEnvelope C f x j l‖≤b l:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (oscEnvelope_nonneg hC.le f x j l)]
    exact mul_le_mul_of_nonneg_left (hAll _ (by positivity)) (by positivity)
  simpa using tendsto_tsum_of_dominated_convergence hs hTerm (Eventually.of_forall hm)

lemma smoothDyadic_error_bound (C:ℝ)(hC:0<C)
    (hd:∀x,‖baseKernel x‖≤C/(1+‖x‖)^3)
    (f:ActualL2)(x:E)(j:ℕ)
    (h:Tendsto (osc f x) (𝓝[>] 0) (𝓝 0)):
    ‖smoothDyadic f j x-f x‖≤∑'l,oscEnvelope C f x j l:=by
  let R:ℝ:=2^j
  have hR:0<R:=by positivity
  let K:E → ℂ:=(zetaSpectrum R hR).inverse
  have hK:Integrable K:=by
    change Integrable (fun t:E=>(zetaSpectrum R hR).inverse t)
    simp_rw [scaledKernel_inverse hR]
    exact (baseKernel.integrable.comp_smul hR.ne').fun_smul (R^2:ℝ)
  have hMass:(∫ y,K (x-y))=1:=by
    rw [integral_sub_left_eq_self]
    exact scaledKernel_mass hR
  have hfInt:Integrable (fun y=>K (x-y)*f y):=
    kernel_convolution_mem _ f (Lp.memLp f) x
  have hXInt:Integrable (fun y=>K (x-y)*f x):=(hK.comp_sub_left x).mul_const _
  have hEq:smoothDyadic f j x-f x=∫ y,K (x-y)*(f y-f x):=by
    rw [smoothDyadic_conv]
    simp_rw [mul_sub]
    rw [integral_sub hfInt hXInt,integral_mul_const,hMass,one_mul]
  let G:ℕ → E → ℝ≥0∞:=fun l=> (closedBall x ((2:ℝ)^l/R)).indicator
      (fun y=>ENNReal.ofReal (ballDecayWeight R C l * ‖f y-f x‖))
  have hG:∀l,AEMeasurable (G l) (volume:Measure E):=by
    intro l
    exact (((Lp.aestronglyMeasurable f).sub aestronglyMeasurable_const).norm.const_mul
      (ballDecayWeight R C l)).aemeasurable.ennreal_ofReal.indicator measurableSet_closedBall
  have hEach (l:ℕ):(∫⁻y,G l y)=ENNReal.ofReal (oscEnvelope C f x j l):=by
    rw [show G l=(closedBall x ((2:ℝ)^l/R)).indicator
      (fun y=>ENNReal.ofReal (ballDecayWeight R C l*‖f y-f x‖)) from rfl,lintegral_indicator measurableSet_closedBall]
    simp_rw [ENNReal.ofReal_mul (show 0≤ballDecayWeight R C l by unfold ballDecayWeight;positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←ofReal_integral_eq_lintegral_ofReal (osc_int f x _) (Eventually.of_forall (fun _=>norm_nonneg _)),
      ←ENNReal.ofReal_mul (show 0≤ballDecayWeight R C l by unfold ballDecayWeight;positivity)]
    congr 1
    have hr:0<(2:ℝ)^l/R:=by positivity
    have hOsc: (∫ y in closedBall x ((2:ℝ)^l/R),‖f y-f x‖)=
      osc f x ((2:ℝ)^l/R)*(Real.pi*((2:ℝ)^l/R)^2):=by
      unfold osc
      field_simp [Real.pi_ne_zero,hr.ne']
    rw [hOsc]
    unfold ballDecayWeight oscEnvelope R
    rw [div_pow]
    field_simp [pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
    <;> ring
  have hDom:∀y,ENNReal.ofReal ‖K (x-y)*(f y-f x)‖≤∑'l,G l y:=by
    intro y
    have H:=kernel_ball_envelope C hC hd hR x y
    have HH:=mul_le_mul_right' H (ENNReal.ofReal ‖f y-f x‖)
    rw [←ENNReal.ofReal_mul (norm_nonneg _),←norm_mul,←ENNReal.tsum_mul_right] at HH
    apply HH.trans_eq
    congr 1
    funext l
    by_cases hy:y∈closedBall x ((2:ℝ)^l/R)
    · simp [G,hy,ENNReal.ofReal_mul (show 0≤ballDecayWeight R C l by unfold ballDecayWeight;positivity)]
    · simp [G,hy]
  obtain ⟨D,hD,hAll⟩:=osc_uniform f x h
  have hSummable:Summable (fun l=>oscEnvelope C f x j l):=by
    apply Summable.of_nonneg_of_le (f:=fun l=>8*C*Real.pi*D*((1/2:ℝ)^l))
      (fun l=>oscEnvelope_nonneg hC.le f x j l)
    · intro l
      unfold oscEnvelope
      have H:=hAll ((2:ℝ)^l/R) (by positivity)
      have hh:=mul_le_mul_of_nonneg_left H (show 0≤8*C*Real.pi*((1/2:ℝ)^l) by positivity)
      convert hh using 1 <;> ring
    · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left _
  have hBound:(∫⁻y,ENNReal.ofReal ‖K (x-y)*(f y-f x)‖) ≤ ENNReal.ofReal (∑'l,oscEnvelope C f x j l):=by
    apply (lintegral_mono hDom).trans_eq
    rw [lintegral_tsum hG]
    simp_rw [hEach]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun l=>oscEnvelope_nonneg hC.le f x j l) hSummable).symm
  rw [hEq]
  apply (norm_integral_le_integral_norm _).trans
  have hInt:Integrable (fun y=>K (x-y)*(f y-f x)):=by
    convert hfInt.sub hXInt using 1
    funext y
    simp only [Pi.sub_apply]
    ring
  rw [←ofReal_integral_eq_lintegral_ofReal hInt.norm (Eventually.of_forall (fun _=>norm_nonneg _))] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun l=>oscEnvelope_nonneg hC.le f x j l))).mp hBound

/-- Actual smooth dyadic Fourier multipliers converge at all Lebesgue
points of any given L² function. -/
theorem smoothDyadic_ae_converges (f:ActualL2):
    ∀ᵐ x∂ (volume:Measure E),Tendsto (fun j=>smoothDyadic f j x) atTop (𝓝 (f x)):=by
  obtain ⟨C,hC,hd⟩:=baseKernel_decay
  filter_upwards [ae_osc_zero f] with x hx
  have hz:Tendsto (fun j=>‖smoothDyadic f j x-f x‖) atTop (𝓝 0):=
    squeeze_zero (fun _=>norm_nonneg _) (fun j=>smoothDyadic_error_bound C hC hd f x j hx)
      (oscEnvelope_tendsto_zero C hC f x hx)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

/-- The manuscript's literal Lemma 5.1, for unrestricted actual L² data.
This is independent of both the logarithmic regularity condition and
the Carleson input. -/
theorem lemma51_dyadic_ae (f:ActualL2):
    ∀ᵐ x∂ (volume:Measure E),Tendsto (fun j=>S f ((2:ℝ)^j) x) atTop (𝓝 (f x)):=by
  filter_upwards [dyadic_errors_vanish f,smoothDyadic_ae_converges f] with x he hp
  have H:=he.add hp
  simpa only [sub_add_cancel,zero_add] using H

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.zeta_apply
#print axioms PlanarFourier.zeta_one
#print axioms PlanarFourier.zeta_zero
#print axioms PlanarFourier.zeta_bounds
#print axioms PlanarFourier.baseKernel_is_inverse
#print axioms PlanarFourier.baseKernel_mass
#print axioms PlanarFourier.scaledKernel_inverse
#print axioms PlanarFourier.scaledKernel_mass
#print axioms PlanarFourier.baseKernel_decay
#print axioms PlanarFourier.scaledKernel_decay
#print axioms PlanarFourier.smoothDyadic_conv
#print axioms PlanarFourier.dyadicError_support
#print axioms PlanarFourier.dyadicError_bound
#print axioms PlanarFourier.smoothDyadic_ae
#print axioms PlanarFourier.dyadic_errors_vanish
#print axioms PlanarFourier.osc_nonneg
#print axioms PlanarFourier.osc_int
#print axioms PlanarFourier.volumeReal_ball
#print axioms PlanarFourier.ae_osc_zero
#print axioms PlanarFourier.osc_large_bound
#print axioms PlanarFourier.osc_uniform
#print axioms PlanarFourier.kernel_ball_envelope
#print axioms PlanarFourier.oscEnvelope_nonneg
#print axioms PlanarFourier.oscEnvelope_tendsto_zero
#print axioms PlanarFourier.smoothDyadic_error_bound
#print axioms PlanarFourier.smoothDyadic_ae_converges
#print axioms PlanarFourier.lemma51_dyadic_ae
