import R363.ActualBoxGeometry
import R363.ActualAERate
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

/-- Exact local AC characterization via ordinary Lebesgue integrals on
all compact intervals, equivalent to the Stieltjes formulation. -/
theorem monotoneLocallyAC_iff_primitive (f:ℝ→ℝ) (hm:Monotone f) (hc:Continuous f):
    MonotoneLocallyAC f hm hc ↔ ∃ a:ℝ→ℝ,(∀ x,0≤a x) ∧ Primitive f a:=by
  constructor
  · exact primitive_of_stieltjes_AC f hm hc
  · rintro ⟨a,ha,h⟩
    unfold MonotoneLocallyAC
    rw [←h.density_eq_stieltjes hm hc ha]
    exact withDensity_absolutelyContinuous _ _

def actualLoss {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (x:Fin d→ℝ):ℝ≥0∞:=
    if 0<actualAverage C l x then ENNReal.ofReal (-Real.log (actualAverage C l x)) else ⊤

lemma actualLoss_measurable {d:ℕ} (C:ActualBoxChain d):
    Measurable (fun z:ℝ×(Fin d→ℝ)=>actualLoss C z.1 z.2):=by
  unfold actualLoss
  simp_rw [actualAverage_eq]
  exact ((negLogAvg_pair_measurable C.toChain).ennreal_ofReal).piecewise
    (measurableSet_lt measurable_const (avgFun_pair_continuous C.toChain).measurable) measurable_const

lemma actualLoss_ae_eq {d:ℕ} (C:ActualBoxChain d) (l:ℝ):
    ∀ᵐ x ∂physicalMeasure C.toChain l,actualLoss C l x=ENNReal.ofReal (negLogAvg C.toChain l x):=by
  filter_upwards [physicalMeasure_avg_positive C.toChain l] with x hx
  simp [actualLoss,actualAverage_eq,hx,negLogAvg]

lemma actualLoss_infinite_null {d:ℕ} (C:ActualBoxChain d) (l:ℝ):
    physicalMeasure C.toChain l {x|actualLoss C l x=⊤}=0:=by
  have H:∀ᵐ x ∂physicalMeasure C.toChain l,actualLoss C l x≠⊤:=by
    filter_upwards [actualLoss_ae_eq C l] with x hx
    rw [hx];exact ENNReal.ofReal_ne_top
  simpa only [not_not] using ae_iff.mp H

/-- Literal version of Lemma 3.1 with T=+∞ at zero average; g is
arbitrary nonnegative Borel, also at +∞, since P_l(T=+∞)=0. -/
theorem paper_lemma_3_1 {d:ℕ} (C:ActualBoxChain d) {g:ℝ≥0∞→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (actualLoss C l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l)≤
      ∫⁻ t in Ici 0,g (ENNReal.ofReal t):=by
  have h:=paper_occupation_actual C (hg.comp ENNReal.continuous_ofReal.measurable)
  have he:(∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (actualLoss C l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l)=
      ∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (ENNReal.ofReal (negLogAvg C.toChain l x))*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l:=by
    apply lintegral_congr
    intro l
    apply lintegral_congr_ae
    filter_upwards [actualLoss_ae_eq C l] with x hx
    rw [hx]
  rw [he,←Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume) (a:=(0:ℝ)))]
  exact h

theorem paper_lemma_3_1_eq {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0))
    {g:ℝ≥0∞→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (actualLoss C l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l)=
      ∫⁻ t in Ici 0,g (ENNReal.ofReal t):=by
  have h:=paper_occupation_actual_eq C shrink (hg.comp ENNReal.continuous_ofReal.measurable)
  rw [←Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume) (a:=(0:ℝ)))]
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro l
  apply lintegral_congr_ae
  filter_upwards [actualLoss_ae_eq C l] with x hx
  rw [hx]
  rfl

/-- True locally AC cube/anisotropic family, with original explicit
halfwidths and no assumed drift or level-set identity. -/
def actualAnisotropicChain (d:ℕ) (hd:0<d) (s c α:Fin d→ℝ)
    (hs:∀ i,0<s i) (hc:∀ i,0<c i) (hα:∀ i,0<α i):ActualBoxChain d where
  s:=s
  hs_pos:=hs
  r:=fun i l=>c i*Real.exp (α i*l)
  hr_pos:=fun i l=>mul_pos (hc i) (Real.exp_pos _)
  hr_mono:=fun i _ _ h=>mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (hα i).le)) (hc i).le
  hr_cont:=fun i=>continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  hr_AC:=by
    intro i
    apply (monotoneLocallyAC_iff_primitive _ _ _).mpr
    refine ⟨fun l=>c i*Real.exp (α i*l)*α i,fun l=>mul_nonneg (mul_nonneg (hc i).le (Real.exp_pos _).le) (hα i).le,?_⟩
    apply Primitive.of_cont_deriv (by fun_prop)
    intro l
    convert (((hasDerivAt_id l).const_mul (α i)).exp.const_mul (c i)) using 1 <;> simp <;> ring
  hr_unbounded:=⟨⟨0,hd⟩,(Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (hα ⟨0,hd⟩))).const_mul_atTop (hc ⟨0,hd⟩)⟩

lemma actualAnisotropicChain_shrink (d:ℕ) (hd:0<d) (s c α:Fin d→ℝ) (hs:∀ i,0<s i)
    (hc:∀ i,0<c i) (hα:∀ i,0<α i):
    ∀ i,Tendsto ((actualAnisotropicChain d hd s c α hs hc hα).r i) atBot (𝓝 0):=
  anisotropicChain_shrink d hd s c α hs hc hα

def actualCubeChain (d:ℕ) (hd:0<d) (s:Fin d→ℝ) (hs:∀ i,0<s i):ActualBoxChain d:=
  actualAnisotropicChain d hd s (fun _=>1) (fun _=>1) hs (fun _=>zero_lt_one) (fun _=>zero_lt_one)
lemma actualCubeChain_width (d:ℕ) (hd:0<d) (s:Fin d→ℝ) (hs:∀ i,0<s i) (i:Fin d) (l:ℝ):
    (actualCubeChain d hd s hs).r i l=Real.exp l:=by simp [actualCubeChain,actualAnisotropicChain]

theorem paper_cube_sharp (d:ℕ) (hd:0<d) (s:Fin d→ℝ) (hs:∀ i,0<s i):
    (⨆ lam:{t:ℝ//0<t},ENNReal.ofReal lam.1*volume {x:Fin d→ℝ|lam.1<actualMaximal (actualCubeChain d hd s hs) x})
      =volume (actualQ (actualCubeChain d hd s hs)):=
  (paper_main_actual _).2 (actualAnisotropicChain_shrink d hd s _ _ hs _ _)

end
end R363
