import R248.ActualKernelDecay
import R248.ActualBMO

/-! Actual bounded-function extension modulo locally constant terms. The
physical integral is normalized by subtracting the kernel at the origin
for the exterior source. No endpoint estimate is used in the construction. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def outerRegion {d:ℕ} (R:ℝ):Set (Space d):={y|R<‖y‖}
def cutoffRegion {d:ℕ} (R:ℝ):Set (Space d):={y|‖y‖≤R}
def ringRegion {d:ℕ} (R T:ℝ):Set (Space d):={y|R<‖y‖∧‖y‖≤T}

theorem cutoffRegion_eq_ball {d:ℕ} (R:ℝ):cutoffRegion (d:=d) R=closedBall 0 R:=by
  ext y;simp [cutoffRegion,mem_closedBall,dist_eq_norm]
theorem cutoffRegion_measurable {d:ℕ} (R:ℝ):MeasurableSet (cutoffRegion (d:=d) R):=
  measurableSet_le continuous_norm.measurable measurable_const
theorem outerRegion_measurable {d:ℕ} (R:ℝ):MeasurableSet (outerRegion (d:=d) R):=
  measurableSet_lt measurable_const continuous_norm.measurable
theorem ringRegion_measurable {d:ℕ} (R T:ℝ):MeasurableSet (ringRegion (d:=d) R T):=
  (outerRegion_measurable R).inter (cutoffRegion_measurable T)
theorem cutoffRegion_finite {d:ℕ} (R:ℝ):volume (cutoffRegion (d:=d) R)<∞:=by
  rw [cutoffRegion_eq_ball];exact (isCompact_closedBall (0:Space d) R).measure_lt_top

def cutoff {d:ℕ} (R:ℝ) (f:Space d→ℂ):Space d→ℂ:=(cutoffRegion R).indicator f
def ringCutoff {d:ℕ} (R T:ℝ) (f:Space d→ℂ):Space d→ℂ:=(ringRegion R T).indicator f

theorem cutoff_measurable {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (cutoff R f):=hf.indicator (cutoffRegion_measurable R)

theorem cutoff_memLp {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1)
    (p:ℝ≥0∞):MemLp (cutoff R f) p volume:=by
  rw [cutoff,memLp_indicator_iff_restrict (cutoffRegion_measurable R)]
  letI:IsFiniteMeasure (volume.restrict (cutoffRegion (d:=d) R):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ];exact cutoffRegion_finite R⟩
  exact (memLp_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa using hbd x)

def cutoffL2 {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):L2Space d:=
  (cutoff_memLp R hf hbd 2).toLp _

theorem cutoffL2_ae {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    cutoffL2 R hf hbd=ᵐ[volume] cutoff R f:=(cutoff_memLp R hf hbd 2).coeFn_toLp

theorem cutoffL2_bounded {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    cutoffL2 R hf hbd∈boundedL2Inputs d:=by
  change ∀ᵐ x ∂(volume:Measure (Space d)),‖cutoffL2 R hf hbd x‖≤1
  filter_upwards [cutoffL2_ae R hf hbd] with x hx
  rw [hx]
  unfold cutoff
  by_cases H:x∈cutoffRegion R <;> simp [H,hbd x]

theorem ringCutoff_eq_sub {d:ℕ} {R T:ℝ} (hRT:R≤T) (f:Space d→ℂ):
    ringCutoff R T f=fun y=>cutoff T f y-cutoff R f y:=by
  funext y
  unfold cutoff ringCutoff
  by_cases h1:‖y‖≤R
  · have h2:‖y‖≤T:=h1.trans hRT
    have h3:y∉ringRegion R T:=by intro hh;exact (not_lt_of_ge h1) hh.1
    simp [h3,Set.indicator_of_mem (show y∈cutoffRegion T from h2),
      Set.indicator_of_mem (show y∈cutoffRegion R from h1)]
  · have hR:y∉cutoffRegion R:=h1
    by_cases h2:‖y‖≤T
    · have h3:y∈ringRegion R T:=⟨lt_of_not_ge h1,h2⟩
      simp [h3,hR,Set.indicator_of_mem (show y∈cutoffRegion T from h2)]
    · have h3:y∉ringRegion R T:=fun hh=>h2 hh.2
      have hT:y∉cutoffRegion T:=h2
      simp [h3,hR,hT]

theorem ringCutoff_memLp {d:ℕ} {R T:ℝ} (hRT:R≤T) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ x,‖f x‖≤1) (p:ℝ≥0∞):MemLp (ringCutoff R T f) p volume:=by
  rw [ringCutoff_eq_sub hRT]
  exact (cutoff_memLp T hf hbd p).sub (cutoff_memLp R hf hbd p)

theorem ringCutoff_L2_sub {d:ℕ} {R T:ℝ} (hRT:R≤T) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    (ringCutoff_memLp hRT hf hbd 2).toLp _=cutoffL2 T hf hbd-cutoffL2 R hf hbd:=by
  apply Lp.ext
  filter_upwards [(ringCutoff_memLp hRT hf hbd 2).coeFn_toLp,cutoffL2_ae T hf hbd,cutoffL2_ae R hf hbd,
    Lp.coeFn_sub (cutoffL2 T hf hbd) (cutoffL2 R hf hbd)] with y h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3,ringCutoff_eq_sub hRT]

def tailCorrection {d:ℕ} (j:Fin d) (R:ℝ) (f:Space d→ℂ) (x:Space d):ℂ:=
  ∫ y in outerRegion R,(classicalKernel j (x-y)-classicalKernel j (-y))*f y

def localExtended {d:ℕ} (j:Fin d) (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1) (x:Space d):ℂ:=
  riesz j (cutoffL2 R hf hbd) x+tailCorrection j R f x

theorem kernelDiff_measurable {d:ℕ} (j:Fin d) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (fun z:Space d×Space d=>(classicalKernel j (z.1-z.2)-classicalKernel j (-z.2))*f z.2):=
  (((classicalKernel_measurable j).comp (measurable_fst.sub measurable_snd)).sub
    ((classicalKernel_measurable j).comp measurable_snd.neg)).mul (hf.comp measurable_snd)

theorem tailCorrection_measurable {d:ℕ} (j:Fin d) (R:ℝ) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (tailCorrection j R f):=
  ((kernelDiff_measurable j hf).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (outerRegion R))).measurable

theorem tail_integrable {d:ℕ} (hd:0<d) (j:Fin d) {R:ℝ} (hR:1≤R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤R):
    IntegrableOn (fun y=>(classicalKernel j (x-y)-classicalKernel j (-y))*f y) (outerRegion R):=by
  apply (((radialTail_integrable hd).const_mul (kernelDecayConstant d*‖x‖)).restrict (s:=outerRegion (d:=d) R)).mono'
    ((((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)).sub
      ((classicalKernel_measurable j).comp measurable_id.neg)).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R)] with y hy
  have hyR: R<‖y‖:=hy
  have hy0:y≠0:=norm_pos_iff.mp (by linarith)
  have hY:‖y‖∈Ioi (1:ℝ):=lt_of_le_of_lt hR hyR
  rw [norm_mul,radialTail,indicator_of_mem hY,show (-(d:ℝ)-1)= -((d+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  calc
    _≤‖classicalKernel j (x-y)-classicalKernel j (-y)‖:=mul_le_of_le_one_right (norm_nonneg _) (hbd y)
    _≤kernelDecayConstant d*‖x‖/‖y‖^(d+1):=classicalKernel_difference_decay j x y hy0 (hx.trans hyR.le)
    _=_:=by ring

theorem tailCorrection_bound {d:ℕ} (hd:0<d) (j:Fin d) {R:ℝ} (hR:1≤R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤R):
    ‖tailCorrection j R f x‖≤kernelDecayConstant d*‖x‖*∫ y : Space d in outerRegion R,radialTail d ‖y‖:=by
  unfold tailCorrection
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (((radialTail_integrable hd).const_mul (kernelDecayConstant d*‖x‖)).restrict (s:=outerRegion (d:=d) R))
  filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R)] with y hy
  have hyR: R<‖y‖:=hy
  have hy0:y≠0:=norm_pos_iff.mp (by linarith)
  have hY:‖y‖∈Ioi (1:ℝ):=lt_of_le_of_lt hR hyR
  rw [norm_mul,radialTail,indicator_of_mem hY,show (-(d:ℝ)-1)= -((d+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  calc
    _≤‖classicalKernel j (x-y)-classicalKernel j (-y)‖:=mul_le_of_le_one_right (norm_nonneg _) (hbd y)
    _≤kernelDecayConstant d*‖x‖/‖y‖^(d+1):=classicalKernel_difference_decay j x y hy0 (hx.trans hyR.le)
    _=_:=by ring

theorem ring_integrable_kernel_origin {d:ℕ} (j:Fin d) {R T:ℝ} (hR:0<R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    IntegrableOn (fun y=>classicalKernel j (-y)*f y) (ringRegion R T):=by
  letI:IsFiniteMeasure (volume.restrict (ringRegion (d:=d) R T):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show ringRegion (d:=d) R T⊆cutoffRegion T from fun _ h=>h.2)).trans_lt (cutoffRegion_finite T)⟩
  apply (integrable_const (rieszConstant d/R^d)).mono'
    (((classicalKernel_measurable j).comp measurable_neg).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (ringRegion_measurable (d:=d) R T)] with y hy
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hbd y)).trans
    (classicalKernel_far_norm j (-y) hR (by simpa using hy.1.le))

theorem ring_integrable_kernel_x {d:ℕ} (j:Fin d) {R T:ℝ} (hR:0<R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤R):
    IntegrableOn (fun y=>classicalKernel j (x-y)*f y) (ringRegion R T):=by
  letI:IsFiniteMeasure (volume.restrict (ringRegion (d:=d) R T):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show ringRegion (d:=d) R T⊆cutoffRegion T from fun _ h=>h.2)).trans_lt (cutoffRegion_finite T)⟩
  apply (integrable_const (rieszConstant d/(R/2)^d)).mono'
    (((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (ringRegion_measurable (d:=d) R T)] with y hy
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hbd y)).trans
  apply classicalKernel_far_norm _ _ (by positivity)
  have H:=norm_sub_norm_le y x
  rw [norm_sub_rev] at H
  change R/2≤‖x-y‖
  linarith [hy.1]

theorem tailCorrection_split {d:ℕ} (hd:0<d) (j:Fin d) {R T:ℝ} (hR:1≤R) (hRT:R≤T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤R):
    tailCorrection j R f x =
      (∫ y in ringRegion R T,classicalKernel j (x-y)*f y) -
      (∫ y in ringRegion R T,classicalKernel j (-y)*f y)+tailCorrection j T f x:=by
  let h:Space d→ℂ:=fun y=>(classicalKernel j (x-y)-classicalKernel j (-y))*f y
  have hsplit:ringRegion (d:=d) R T∪outerRegion T=outerRegion R:=by
    ext y;constructor
    · rintro (hy|hy)
      · exact hy.1
      · exact lt_of_le_of_lt hRT hy
    · intro hy
      by_cases hyT:‖y‖≤T
      · exact Or.inl ⟨hy,hyT⟩
      · exact Or.inr (lt_of_not_ge hyT)
  have hdis:Disjoint (ringRegion (d:=d) R T) (outerRegion T):=Set.disjoint_left.mpr (fun y h1 h2=>(not_lt_of_ge h1.2) h2)
  have hI:=tail_integrable hd j hR hf hbd x hx
  have h1:IntegrableOn h (ringRegion R T):=hI.mono_set (fun _ h=>h.1)
  have h2:IntegrableOn h (outerRegion T):=hI.mono_set (fun y h=>lt_of_le_of_lt hRT h)
  unfold tailCorrection
  rw [←hsplit, setIntegral_union hdis (outerRegion_measurable T) h1 h2]
  have h3:=ring_integrable_kernel_x j (R:=R) (T:=T) (by linarith : 0<R) hf hbd x hx
  have h4:=ring_integrable_kernel_origin j (R:=R) (T:=T) (by linarith : 0<R) hf hbd
  rw [←integral_sub h3 h4]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp [h];ring

theorem localExtended_ae_overlap {d:ℕ} (hd:0<d) (j:Fin d) {R T:ℝ} (hR:1≤R) (hRT:R≤T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    ∀ᵐ x ∂(volume:Measure (Space d)), 2*‖x‖≤R →
      localExtended j T hf hbd x-localExtended j R hf hbd x=
      ∫ y in ringRegion R T,classicalKernel j (-y)*f y:=by
  let g:=ringCutoff R T f
  have hgM:Measurable g:=hf.indicator (ringRegion_measurable R T)
  have hg:Integrable g:=memLp_one_iff_integrable.mp (ringCutoff_memLp hRT hf hbd 1)
  have hg2:MemLp g 2 volume:=ringCutoff_memLp hRT hf hbd 2
  have he:=riesz_ae_classical_off_support j hg hgM hg2
  rw [show hg2.toLp g=cutoffL2 T hf hbd-cutoffL2 R hf hbd from ringCutoff_L2_sub hRT hf hbd] at he
  change ∀ᵐ x ∂volume, _ at he
  have hlin:riesz j (cutoffL2 T hf hbd-cutoffL2 R hf hbd)=riesz j (cutoffL2 T hf hbd)-riesz j (cutoffL2 R hf hbd):=
    (rieszCLM j).map_sub _ _
  rw [hlin] at he
  filter_upwards [he,Lp.coeFn_sub (riesz j (cutoffL2 T hf hbd)) (riesz j (cutoffL2 R hf hbd))] with x hE heC
  intro hx
  have hsep:∀ y,g y≠0→R/2≤‖x-y‖:=by
    intro y hy
    have hyR:y∈ringRegion R T:=by
      by_contra H
      exact hy (indicator_of_notMem H f)
    have H:=norm_sub_norm_le y x
    rw [norm_sub_rev] at H
    linarith [hyR.1]
  have HH:=hE ⟨R/2,by linarith,hsep⟩
  rw [heC,Pi.sub_apply,convolution_commute_source] at HH
  have hInt:convolution (classicalKernel j) g x=∫ y in ringRegion R T,classicalKernel j (x-y)*f y:=by
    rw [convolution_commute_source,←integral_indicator (ringRegion_measurable (d:=d) R T)]
    apply integral_congr_ae
    filter_upwards with y
    unfold g ringCutoff
    by_cases h:y∈ringRegion R T <;> simp [h]
  have Htail:=tailCorrection_split hd j hR hRT hf hbd x hx
  rw [convolution_commute_source] at hInt
  rw [hInt] at HH
  unfold localExtended
  rw [Htail]
  linear_combination HH

end
end R248.Actual
