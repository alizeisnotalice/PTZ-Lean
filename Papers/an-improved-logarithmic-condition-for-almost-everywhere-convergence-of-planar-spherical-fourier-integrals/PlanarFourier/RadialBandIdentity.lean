import PlanarFourier.Grid
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

/- Canonical consolidated source component: PlanarFourier.RadialJacobian -/



namespace PlanarFourier
open MeasureTheory Filter Set Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section

def radialRoot (η r:ℝ):ℝ:=Real.sqrt (r^2-η^2)
def radialJac (η r:ℝ):ℝ:=r / radialRoot η r

lemma radialRoot_pos {η r:ℝ}(h:|η|<r):0<radialRoot η r:=by
  unfold radialRoot
  apply Real.sqrt_pos.2
  rw [←sq_abs η]
  nlinarith [abs_nonneg η]

lemma radialRoot_sq {η r:ℝ}(h:|η|<r):(radialRoot η r)^2=r^2-η^2:=by
  unfold radialRoot
  apply Real.sq_sqrt
  rw [←sq_abs η]
  nlinarith [abs_nonneg η]

lemma radialRoot_strictMono (η:ℝ):StrictMonoOn (radialRoot η) (Ioi |η|):=by
  intro r hr q hq hrq
  have hR:=radialRoot_pos hr
  have hQ:=radialRoot_pos hq
  have hRs:=radialRoot_sq hr
  have hQs:=radialRoot_sq hq
  have hPos:0<r:=lt_of_le_of_lt (abs_nonneg _) hr
  nlinarith

lemma radialRoot_deriv {η r:ℝ}(h:|η|<r):HasDerivAt (radialRoot η) (radialJac η r) r:=by
  have hd:HasDerivAt (fun t:ℝ=>t^2-η^2) (2*r) r:=by
    simpa using ((hasDerivAt_id r).pow 2).sub_const (η^2)
  have hp:r^2-η^2>0:=by rw [←sq_abs η];nlinarith [abs_nonneg η]
  convert hd.sqrt hp.ne' using 1
  unfold radialJac radialRoot
  field_simp [Real.sqrt_ne_zero'.2 hp] <;> ring

lemma radialRoot_image (η:ℝ):radialRoot η '' Ioi |η|=Ioi 0:=by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact radialRoot_pos hr
  · intro hs
    let r:=Real.sqrt (η^2+s^2)
    have hr:|η|<r:=by
      have H:0≤r:=Real.sqrt_nonneg _
      have hSq:r^2=η^2+s^2:=Real.sq_sqrt (by positivity)
      rw [←sq_abs η] at hSq
      nlinarith [abs_nonneg η,show 0<s from hs]
    refine ⟨r,hr,?_⟩
    have H:=radialRoot_sq hr
    have hR:=radialRoot_pos hr
    have hSq:r^2=η^2+s^2:=Real.sq_sqrt (by positivity)
    nlinarith [show 0<s from hs]

lemma radialJac_pos {η r:ℝ}(h:|η|<r):0<radialJac η r:=
  div_pos (lt_of_le_of_lt (abs_nonneg _) h) (radialRoot_pos h)

lemma radialJac_dominant_bound {η r:ℝ}(h:|η|<r)(hc:|η|≤radialRoot η r):
    radialJac η r≤Real.sqrt 2:=by
  rw [radialJac,div_le_iff₀ (radialRoot_pos h)]
  have hs:=radialRoot_sq h
  have hs2:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hη:=sq_abs η
  have hR:=radialRoot_pos h
  have H:0≤Real.sqrt 2*radialRoot η r:=by positivity
  nlinarith [pow_le_pow_left₀ (abs_nonneg η) hc 2,show 0<r from (abs_nonneg η).trans_lt h]

/-- Literal change of variables from positive transverse coordinate s
to the radial variable r, with the actual Jacobian r/s. -/
theorem radial_substitute_integral (η:ℝ)(g:ℝ → ℂ):
    (∫ s in Ioi 0,g s)=∫ r in Ioi |η|, (radialJac η r) • g (radialRoot η r):=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi |η|) measurableSet_Ioi
    (fun r hr=>(radialRoot_deriv hr).hasDerivWithinAt) (radialRoot_strictMono η).injOn g
  rw [radialRoot_image] at H
  refine H.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change |radialJac η r| • g (radialRoot η r)=radialJac η r • g (radialRoot η r)
  rw [abs_of_nonneg (radialJac_pos hr).le]

theorem radial_substitute_lintegral (η:ℝ)(g:ℝ → ℝ≥0∞):
    (∫⁻s in Ioi 0,g s)=∫⁻r in Ioi |η|, ENNReal.ofReal (radialJac η r)*g (radialRoot η r):=by
  have H:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure ℝ)
    (s:=Ioi |η|) measurableSet_Ioi (fun r hr=>(radialRoot_deriv hr).hasDerivWithinAt.hasFDerivWithinAt)
    (radialRoot_strictMono η).injOn g
  rw [radialRoot_image] at H
  simp only [ContinuousLinearMap.det_one_smulRight] at H
  refine H.trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  filter_upwards with r
  intro hr
  change ENNReal.ofReal |radialJac η r| *g (radialRoot η r)=ENNReal.ofReal (radialJac η r)*g (radialRoot η r)
  rw [abs_of_nonneg (radialJac_pos hr).le]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.RadialProfile -/

namespace PlanarFourier
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
open Filter
noncomputable section

/-- A positive dominant-coordinate cone. All boundary points are retained
here; the four-cone partition will assign ties only once. -/
def positiveCone : Set (ℝ×ℝ):={z|0<z.2∧|z.1|≤z.2}

lemma positiveCone_measurable:MeasurableSet positiveCone:=
  (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isClosed_le (_root_.continuous_abs.comp continuous_fst) continuous_snd).measurableSet

/-- Fourier inversion first in the original transverse coordinate, then
in the true radial variable. -/
def radialProfile (g:ℝ×ℝ → ℂ)(t r η:ℝ):ℂ:=
  if |η|<r then cis2pi (t*radialRoot η r) *
    (↑ (radialJac η r):ℂ) * g (η,radialRoot η r) else 0

def radialSlice (g:ℝ×ℝ → ℂ)(t r y:ℝ):ℂ:=lineInverse (radialProfile g t r) y

lemma radialProfile_measurable {g:ℝ×ℝ → ℂ}(hg:Measurable g)(t:ℝ):
    Measurable (fun z:ℝ×ℝ=>radialProfile g t z.1 z.2):=by
  unfold radialProfile
  apply Measurable.ite
  · exact (isOpen_lt (_root_.continuous_abs.comp continuous_snd) continuous_fst).measurableSet
  · apply Measurable.mul _ ((hg.comp (by unfold radialRoot;fun_prop)))
    apply Measurable.mul
    · unfold cis2pi radialRoot
      fun_prop
    · unfold radialJac radialRoot
      fun_prop
  · exact measurable_const

lemma radialSlice_measurable {g:ℝ×ℝ → ℂ}(hg:Measurable g)(t:ℝ):
    Measurable (fun z:ℝ×ℝ=>radialSlice g t z.1 z.2):=by
  have H : Measurable (fun z:(ℝ×ℝ)×ℝ=>
      cis2pi (z.2*z.1.2)*radialProfile g t z.1.1 z.2):=
    (show Measurable (fun z:(ℝ×ℝ)×ℝ=>cis2pi (z.2*z.1.2)) from by unfold cis2pi;fun_prop).mul
      ((radialProfile_measurable hg t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/-- The exact Jacobian comparison controlling all transverse profiles.
It is crucial that no angular partition parameter enters this factor. -/
theorem radialProfile_energy {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hCone:∀ z ∉ positiveCone,g z=0)(t:ℝ):
    energy (volume:Measure (ℝ×ℝ)) (fun z=>radialProfile g t z.1 z.2)
    ≤ ENNReal.ofReal (Real.sqrt 2)*energy (volume:Measure (ℝ×ℝ)) g:=by
  have hP:=radialProfile_measurable hg t
  unfold energy
  simp only [Measure.volume_eq_prod]
  rw [lintegral_prod_symm _ (hP.norm.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_prod _ (hg.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  rw [←lintegral_const_mul' (ENNReal.ofReal (Real.sqrt 2)) (fun η:ℝ=>∫⁻ s,ENNReal.ofReal (‖g (η,s)‖^2)) ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro η
  change (∫⁻r,ENNReal.ofReal (‖radialProfile g t r η‖^2))≤
    ENNReal.ofReal (Real.sqrt 2)*(∫⁻s,ENNReal.ofReal (‖g (η,s)‖^2))
  have hRad : (∫⁻ s, ENNReal.ofReal (‖g (η,s)‖^2))=
      ∫⁻ s in Ioi 0, ENNReal.ofReal (‖g (η,s)‖^2) :=by
    rw [←lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs:0<s
    · simp [hs]
    · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),hCone _ (by exact fun hh=>hs hh.1)]
      simp
  rw [hRad,radial_substitute_lintegral η (fun s=>ENNReal.ofReal (‖g (η,s)‖^2))]
  have hp : (∫⁻r, ENNReal.ofReal (‖radialProfile g t r η‖^2))=
      ∫⁻r in Ioi |η|,ENNReal.ofReal (‖radialProfile g t r η‖^2):=by
    rw [←lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases hr:|η|<r
    · simp [hr]
    · simp [radialProfile,hr]
  rw [hp,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0:|η|<r:=hr
  have hp:=radialJac_pos hr0
  by_cases hc:|η|≤radialRoot η r
  · rw [radialProfile,if_pos hr0,norm_mul,norm_mul,cis2pi_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hp.le,mul_pow]
    rw [←ENNReal.ofReal_mul hp.le,←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hJ:=radialJac_dominant_bound hr0 hc
    calc
      _=(radialJac η r)*(radialJac η r*‖g (η,radialRoot η r)‖^2):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hJ (mul_nonneg hp.le (sq_nonneg _))
  · have hz:g (η,radialRoot η r)=0:=hCone _ (fun hh=>hc hh.2)
    rw [radialProfile,if_pos hr0,hz]
    simp

/-- Radial profiles vanish outside the finite transverse interval |η|<r,
so the actual L² profile can be treated by one-dimensional L¹/L²
Fourier inversion. -/
lemma radialProfile_memLp_one (g:ℝ×ℝ → ℂ)(t r:ℝ)
    (h2:MemLp (radialProfile g t r) 2 volume):Integrable (radialProfile g t r):=by
  let K:=Metric.closedBall (0:ℝ) r
  haveI:IsFiniteMeasure ((volume:Measure ℝ).restrict K):=⟨by simpa [K] using (isCompact_closedBall (0:ℝ) r).measure_lt_top (μ:=(volume:Measure ℝ))⟩
  have h1:IntegrableOn (radialProfile g t r) K:=
    memLp_one_iff_integrable.mp ((h2.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num))
  have H:K.indicator (radialProfile g t r)=radialProfile g t r:=by
    funext η
    by_cases hη:η∈K
    · simp [hη]
    · rw [indicator_of_notMem hη,radialProfile,if_neg]
      intro h
      exact hη (by simpa [K,mem_closedBall,Real.dist_eq,sub_zero] using h.le)
  rw [←H,integrable_indicator_iff measurableSet_closedBall]
  exact h1

lemma memLp2_of_energy {X F:Type*}[MeasurableSpace X][NormedAddCommGroup F]
    {μ:Measure X}{v:X → F}(hm:AEStronglyMeasurable v μ)(he:energy μ v≠∞):MemLp v 2 μ:=by
  refine ⟨hm,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  have H: (∫⁻x,‖v x‖ₑ ^ ((2:ℝ≥0∞).toReal)∂μ)=energy μ v:=by
    norm_num [energy,ENNReal.ofReal_pow,ofReal_norm_eq_enorm]
  rw [H]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) he

lemma energy_ne_top_of_mem2 {X F:Type*}[MeasurableSpace X][NormedAddCommGroup F]
    {μ:Measure X}{v:X → F}(h:MemLp v 2 μ):energy μ v≠∞:=by
  unfold energy
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)
    (Eventually.of_forall fun _=>sq_nonneg _)]
  exact ENNReal.ofReal_ne_top


/-- Genuine product energy disintegration; the measurable function is on
ordinary product Lebesgue space. -/
lemma pair_energy_Fubini (v:ℝ×ℝ→ℂ)(hv:Measurable v):
    energy (volume:Measure (ℝ×ℝ)) v=∫⁻ r,energy volume (fun s:ℝ=>v (r,s)):=by
  unfold energy
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact lintegral_prod (fun z:ℝ×ℝ=>ENNReal.ofReal (‖v z‖^2))
    (hv.norm.pow_const 2).ennreal_ofReal.aemeasurable

/-- All but a null set of first-coordinate slices of actual product L²
are actual real-line L². No globally L¹ input is required. -/
lemma pair_memLp_two_slices (v:ℝ×ℝ→ℂ)(hv:Measurable v)
    (h2:MemLp v 2 (volume:Measure (ℝ×ℝ))):
    ∀ᵐ r∂(volume:Measure ℝ),MemLp (fun s:ℝ=>v (r,s)) 2 volume:=by
  have hInt:Integrable (fun z:ℝ×ℝ=>‖v z‖^2) (volume.prod volume):=by
    simpa only [Measure.volume_eq_prod] using (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  filter_upwards [hInt.prod_right_ae] with r hr
  have hm:Measurable (fun s:ℝ=>v (r,s)):=hv.comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hr

lemma radialProfile_slices_memLp {g:ℝ×ℝ→ℂ}(hg:Measurable g)
    (hCone:∀z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume)(t:ℝ):
    ∀ᵐ r∂(volume:Measure ℝ),MemLp (radialProfile g t r) 2 volume:=by
  let v:ℝ×ℝ→ℂ:=fun z=>radialProfile g t z.1 z.2
  have hm:Measurable v:=radialProfile_measurable hg t
  have hProf:energy volume v≤ENNReal.ofReal (Real.sqrt 2)*energy volume g:=
    radialProfile_energy hg hCone t
  have hfin:energy volume v≠∞:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (energy_ne_top_of_mem2 h2)) hProf
  have hMem:MemLp v 2 volume:=memLp2_of_energy hm.aestronglyMeasurable hfin
  exact pair_memLp_two_slices v hm hMem

lemma radialSlice_line_energy {g:ℝ×ℝ→ℂ}(t r:ℝ)
    (h2:MemLp (radialProfile g t r) 2 volume):
    energy volume (radialSlice g t r)=energy volume (radialProfile g t r):=by
  unfold radialSlice
  exact lineInverse_energy (radialProfile_memLp_one g t r h2) h2

theorem radialSlice_energy {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hCone:∀ z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume)(t:ℝ):
    energy (volume:Measure (ℝ×ℝ)) (fun z=>radialSlice g t z.1 z.2)
      ≤ ENNReal.ofReal (Real.sqrt 2)*energy (volume:Measure (ℝ×ℝ)) g:=by
  have hR:=radialProfile_slices_memLp hg hCone h2 t
  calc
    energy (volume:Measure (ℝ×ℝ)) (fun z=>radialSlice g t z.1 z.2)=
        ∫⁻ r,energy volume (radialSlice g t r):=
      pair_energy_Fubini _ (radialSlice_measurable hg t)
    _=∫⁻r,energy volume (radialProfile g t r):=by
      apply lintegral_congr_ae
      filter_upwards [hR] with r hr
      exact radialSlice_line_energy t r hr
    _=energy (volume:Measure (ℝ×ℝ)) (fun z=>radialProfile g t z.1 z.2):=
      (pair_energy_Fubini _ (radialProfile_measurable hg t)).symm
    _≤_:=radialProfile_energy hg hCone t

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.RadialBandIdentity -/

namespace PlanarFourier
open MeasureTheory Filter Set Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
open Filter
noncomputable section

def box (R:ℝ):Set (ℝ×ℝ):=Icc (-R) R ×ˢ Icc (-R) R

lemma box_compact (R:ℝ):IsCompact (box R):=isCompact_Icc.prod isCompact_Icc

lemma integrable_of_box_support {v:ℝ×ℝ → ℂ}(h2:MemLp v 2 volume)
    {R:ℝ}(hS:∀z ∉ box R,v z=0):Integrable v:=by
  let K:=box R
  haveI:IsFiniteMeasure ((volume:Measure (ℝ×ℝ)).restrict K):=
    ⟨by simpa [K] using (box_compact R).measure_lt_top (μ:=(volume:Measure (ℝ×ℝ)))⟩
  have h1:IntegrableOn v K:=memLp_one_iff_integrable.mp ((h2.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num))
  have H:K.indicator v=v:=by
    funext z
    by_cases hz:z∈K
    · simp [hz]
    · rw [indicator_of_notMem hz,hS _ hz]
  rw [←H,integrable_indicator_iff (box_compact R).measurableSet]
  exact h1

def pairRadius (z:ℝ×ℝ):ℝ:=Real.sqrt (z.1^2+z.2^2)

lemma pairRadius_eq_norm (z:ℝ×ℝ):pairRadius z=‖planeChart.symm z‖:=by
  rw [pairRadius,←plane_norm_pair,Real.sqrt_sq (norm_nonneg _)]

def pairBand (a b:ℝ):Set (ℝ×ℝ):={z|a<pairRadius z∧pairRadius z≤b}

lemma pairBand_measurable (a b:ℝ):MeasurableSet (pairBand a b):=by
  have h:Continuous pairRadius:=by unfold pairRadius;fun_prop
  exact (isOpen_lt continuous_const h).measurableSet.inter (isClosed_le h continuous_const).measurableSet

def bandPair (g:ℝ×ℝ → ℂ)(a b y t:ℝ):ℂ:=
  ∫ z,(pairBand a b).indicator (fun z=>cis2pi (y*z.1+t*z.2)*g z) z

lemma bandPair_integrable {g:ℝ×ℝ → ℂ}(h2:MemLp g 2 volume)
    {a b y t:ℝ}(hb:0≤b):
    Integrable ((pairBand a b).indicator (fun z=>cis2pi (y*z.1+t*z.2)*g z)):=by
  apply integrable_of_box_support (R:=b)
  · apply h2.norm.mono'
    · exact (((show Continuous (fun z:ℝ×ℝ=>cis2pi (y*z.1+t*z.2)) from by unfold cis2pi;fun_prop).measurable.aestronglyMeasurable.mul h2.aestronglyMeasurable).indicator (pairBand_measurable a b))
    · filter_upwards with z
      by_cases hz:z∈pairBand a b
      · simp [hz,norm_mul,cis2pi_norm]
      · simp [hz]
  · intro z hz
    apply indicator_of_notMem
    intro h
    apply hz
    have hp:‖planeChart.symm z‖≤b:=by
      rw [←pairRadius_eq_norm];exact h.2
    have h0:|z.1|≤b:=(by simpa using (plane_coord_le_norm (planeChart.symm z) 0).trans hp)
    have h1:|z.2|≤b:=(by simpa using (plane_coord_le_norm (planeChart.symm z) 1).trans hp)
    exact ⟨abs_le.mp h0,abs_le.mp h1⟩

lemma radialProfile_mem2 {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hCone:∀ z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume)(t:ℝ):
    MemLp (fun z:ℝ×ℝ=>radialProfile g t z.1 z.2) 2 volume:=
  memLp2_of_energy (radialProfile_measurable hg t).aestronglyMeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (energy_ne_top_of_mem2 h2))
      (radialProfile_energy hg hCone t))

def clippedProfile (g:ℝ×ℝ → ℂ)(a b y t:ℝ)(z:ℝ×ℝ):ℂ:=
  (Ioc a b).indicator (fun r=>cis2pi (z.2*y)*radialProfile g t r z.2) z.1

lemma clippedProfile_integrable {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hCone:∀ z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume){a b y t:ℝ}(ha:0≤a)(hb:0≤b):
    Integrable (clippedProfile g a b y t):=by
  apply integrable_of_box_support (R:=b)
  · apply (radialProfile_mem2 hg hCone h2 t).norm.mono'
    · have H:Measurable (clippedProfile g a b y t):=by
        unfold clippedProfile
        rw [show (fun z:ℝ×ℝ=>(Ioc a b).indicator (fun r=>cis2pi (z.2*y)*radialProfile g t r z.2) z.1)=
          (Prod.fst ⁻¹' Ioc a b).indicator (fun z=>cis2pi (z.2*y)*radialProfile g t z.1 z.2) from rfl]
        exact ((show Measurable (fun z:ℝ×ℝ=>cis2pi (z.2*y)) from by unfold cis2pi;fun_prop).mul (radialProfile_measurable hg t)).indicator (measurable_fst measurableSet_Ioc)
      exact H.aestronglyMeasurable
    · filter_upwards with z
      by_cases hz:z.1∈Ioc a b <;> simp [clippedProfile,hz,norm_mul,cis2pi_norm]
  · intro z hz
    by_cases h:z.1∈Ioc a b
    · have hn:¬ |z.2|<z.1:=by
        intro hη
        apply hz
        exact ⟨⟨by linarith [h.1],h.2⟩,abs_le.mp (hη.le.trans h.2)⟩
      simp [clippedProfile,h,radialProfile,hn]
    · simp [clippedProfile,h]

/-- Change of variables and Fubini on the actual spectral band. This
identity includes every radius a,b with 0≤a≤b. -/
theorem bandPair_radialSlice {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hCone:∀z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume)
    {a b:ℝ}(ha:0≤a)(hab:a≤b)(y t:ℝ):
    bandPair g a b y t=∫ r in Ioc a b,radialSlice g t r y:=by
  have hb:=ha.trans hab
  rw [bandPair,Measure.volume_eq_prod ℝ ℝ,integral_prod _ (bandPair_integrable (a:=a) (y:=y) (t:=t) h2 hb)]
  have hSection (η:ℝ):(∫ s,(pairBand a b).indicator
      (fun z:ℝ×ℝ=>cis2pi (y*z.1+t*z.2)*g z) (η,s))=
      ∫ r,clippedProfile g a b y t (r,η):=by
    let J(s:ℝ):ℂ:=(pairBand a b).indicator (fun z:ℝ×ℝ=>cis2pi (y*z.1+t*z.2)*g z) (η,s)
    have hPos:(∫ s,J s)=∫ s in Ioi (0:ℝ),J s:=by
      rw [←integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with s
      by_cases hs:0<s
      · simp [hs]
      · have hz:g (η,s)=0:=hCone _ (fun hc=>hs hc.1)
        simp [J,hs,hz]
    change (∫ s,J s)=_
    rw [hPos,radial_substitute_integral η J]
    rw [←integral_indicator measurableSet_Ioi]
    unfold J
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr:|η|<r
    · have hRoot:pairRadius (η,radialRoot η r)=r:=by
        unfold pairRadius
        simp only
        rw [radialRoot_sq hr]
        rw [show η^2+(r^2-η^2)=r^2 by ring,Real.sqrt_sq (lt_of_le_of_lt (abs_nonneg _) hr).le]
      have hB: (η,radialRoot η r)∈pairBand a b ↔ r∈Ioc a b:=by
        simp [pairBand,hRoot,mem_Ioc]
      by_cases hR:r∈Ioc a b
      · have hri:r∈Ioi |η|:=hr
        rw [indicator_of_mem hri,indicator_of_mem (hB.mpr hR)]
        simp only [clippedProfile,Prod.fst,Prod.snd,indicator_of_mem hR,radialProfile,if_pos hr,cis2pi_add]
        simp [Complex.real_smul] <;> ring
      · have hri:r∈Ioi |η|:=hr
        rw [indicator_of_mem hri,indicator_of_notMem (fun h=>hR (hB.mp h)),smul_zero]
        simp [clippedProfile,hR]
    · have hri:r∉Ioi |η|:=hr
      rw [indicator_of_notMem hri]
      by_cases hR:r∈Ioc a b <;> simp [clippedProfile,hR,radialProfile,hr]
  simp_rw [hSection]
  have hSwap:=integral_integral_swap (f:=fun r η=>clippedProfile g a b y t (r,η))
    (clippedProfile_integrable (y:=y) (t:=t) hg hCone h2 ha hb)
  rw [←hSwap]
  rw [←integral_indicator measurableSet_Ioc]
  congr 1
  funext r
  by_cases hr:r∈Ioc a b
  · simp [clippedProfile,hr,radialSlice,lineInverse]
  · simp [clippedProfile,hr]

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.radialRoot_pos
#print axioms PlanarFourier.radialRoot_sq
#print axioms PlanarFourier.radialRoot_strictMono
#print axioms PlanarFourier.radialRoot_deriv
#print axioms PlanarFourier.radialRoot_image
#print axioms PlanarFourier.radialJac_pos
#print axioms PlanarFourier.radialJac_dominant_bound
#print axioms PlanarFourier.radial_substitute_integral
#print axioms PlanarFourier.radial_substitute_lintegral
#print axioms PlanarFourier.positiveCone_measurable
#print axioms PlanarFourier.radialProfile_measurable
#print axioms PlanarFourier.radialSlice_measurable
#print axioms PlanarFourier.radialProfile_energy
#print axioms PlanarFourier.radialProfile_memLp_one
#print axioms PlanarFourier.pair_energy_Fubini
#print axioms PlanarFourier.pair_memLp_two_slices
#print axioms PlanarFourier.radialProfile_slices_memLp
#print axioms PlanarFourier.radialSlice_line_energy
#print axioms PlanarFourier.radialSlice_energy
#print axioms PlanarFourier.memLp2_of_energy
#print axioms PlanarFourier.energy_ne_top_of_mem2
#print axioms PlanarFourier.box_compact
#print axioms PlanarFourier.integrable_of_box_support
#print axioms PlanarFourier.pairRadius_eq_norm
#print axioms PlanarFourier.pairBand_measurable
#print axioms PlanarFourier.bandPair_integrable
#print axioms PlanarFourier.radialProfile_mem2
#print axioms PlanarFourier.clippedProfile_integrable
#print axioms PlanarFourier.bandPair_radialSlice
