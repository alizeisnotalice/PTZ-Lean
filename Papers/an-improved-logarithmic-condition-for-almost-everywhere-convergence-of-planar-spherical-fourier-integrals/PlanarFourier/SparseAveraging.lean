import PlanarFourier.AngularTree
import PlanarFourier.Grid
import R210.ActualKernelWeight
import R210.ActualSumSpectrum
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.MeanInequalities

/- Canonical consolidated source component: PlanarFourier.SparseRectangle -/


namespace PlanarFourier
open MeasureTheory Set Filter Metric R210.Actual
open scoped ENNReal Classical Topology
open Function
noncomputable section
set_option maxHeartbeats 2500000

/-- An actual rotated rectangle with the indicated half side lengths. -/
def rotRect (θ a b:ℝ)(y:E):Set E :=
  {x| |coord θ (x-y)|≤a∧|tac θ (x-y)|≤b}
lemma rotRect_measurable (θ a b:ℝ)(y:E):MeasurableSet (rotRect θ a b y):=by
  exact (isClosed_le ((coord_continuous θ).comp (continuous_id.sub continuous_const)).abs continuous_const).measurableSet.inter
    ((isClosed_le ((tac_continuous θ).comp (continuous_id.sub continuous_const)).abs continuous_const).measurableSet)
lemma rotRect_volume (θ:ℝ){a b:ℝ}(ha:0≤a)(hb:0≤b)(y:E):
    volume (rotRect θ a b y)=ENNReal.ofReal (4*a*b):=by
  let R:=Icc (-a) a ×ˢ Icc (-b) b
  have hR:MeasurableSet R:=measurableSet_Icc.prod measurableSet_Icc
  have hrot:rotRect θ a b y=(fun x:E=>rotationPair θ (x-y))⁻¹' R:=by
    ext x
    simp [rotRect,rotationPair,R,Set.mem_Icc,abs_le]
    tauto
  have htr:MeasurePreserving (fun x:E=>x-y) (volume:Measure E) volume:=by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure E) (-y)
  have hm:MeasurePreserving (fun x:E=>rotationPair θ (x-y)) volume volume:=
    (rotationPair_preserving θ).comp htr
  rw [hrot,←Measure.map_apply hm.measurable hR,hm.map_eq]
  change ((volume:Measure ℝ).prod (volume:Measure ℝ)) (Icc (-a) a ×ˢ Icc (-b) b)=_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,←ENNReal.ofReal_mul (by linarith)]
  congr 1;ring
lemma rotRect_symm_center (θ a b:ℝ)(x y:E):
    x∈rotRect θ a b y↔y∈rotRect θ a b x:=by
  unfold rotRect; simp only [mem_setOf_eq,rotated_coord_sub,rotated_tac_sub,abs_sub_comm]
lemma rotRect_center_mass (θ:ℝ){a b:ℝ}(ha:0≤a)(hb:0≤b)(x:E):
    (∫⁻y,(rotRect θ a b y).indicator (fun _=>1) x)=ENNReal.ofReal (4*a*b):=by
  have he:(fun y:E=>(rotRect θ a b y).indicator (fun _=>(1:ℝ≥0∞)) x)=
      (rotRect θ a b x).indicator (fun _=>(1:ℝ≥0∞)):=by
    funext y
    by_cases hy:y∈rotRect θ a b x
    · simp [hy,(rotRect_symm_center θ a b x y).mpr hy]
    · have hn:x∉rotRect θ a b y:=fun h=>hy ((rotRect_symm_center θ a b x y).mp h)
      simp [hy,hn]
  change (∫⁻y:E,(fun y:E=>(rotRect θ a b y).indicator (fun _=>(1:ℝ≥0∞)) x) y)=_
  rw [he,lintegral_indicator (rotRect_measurable _ _ _ _),lintegral_const,one_mul,
    Measure.restrict_apply_univ,rotRect_volume θ ha hb x]

lemma grid_coord_diff {j:ℕ}{q:ℤ×ℤ}{x y:E}
    (hx:x∈gridSquare j q)(hy:y∈gridSquare j q)(i:Fin 2):
    |x i-y i|≤gridSide j:=by
  unfold gridSquare at hx hy
  rw [Set.mem_preimage,planeChart_apply,Set.mem_prod] at hx hy
  fin_cases i
  · have Hx:=hx.1;have Hy:=hy.1
    change (q.1:ℝ)*gridSide j≤x 0∧x 0<((q.1:ℝ)+1)*gridSide j at Hx
    change (q.1:ℝ)*gridSide j≤y 0∧y 0<((q.1:ℝ)+1)*gridSide j at Hy
    change |x 0-y 0|≤gridSide j
    exact abs_le.mpr ⟨by linarith [Hx.1,Hy.2],by linarith [Hx.2,Hy.1]⟩
  · have Hx:=hx.2;have Hy:=hy.2
    change (q.2:ℝ)*gridSide j≤x 1∧x 1<((q.2:ℝ)+1)*gridSide j at Hx
    change (q.2:ℝ)*gridSide j≤y 1∧y 1<((q.2:ℝ)+1)*gridSide j at Hy
    change |x 1-y 1|≤gridSide j
    exact abs_le.mpr ⟨by linarith [Hx.1,Hy.2],by linarith [Hx.2,Hy.1]⟩
lemma grid_diameter {j:ℕ}{q:ℤ×ℤ}{x y:E}
    (hx:x∈gridSquare j q)(hy:y∈gridSquare j q):‖x-y‖≤2*gridSide j:=by
  have h0:=grid_coord_diff hx hy 0
  have h1:=grid_coord_diff hx hy 1
  have H:=plane_norm_sq (x-y)
  simp only [PiLp.sub_apply] at H
  have HH₀:(x 0-y 0)^2≤ (gridSide j)^2:=by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h0 _
  have HH₁:(x 1-y 1)^2≤ (gridSide j)^2:=by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h1 _
  nlinarith [norm_nonneg (x-y),gridSide_pos j,sq_nonneg (gridSide j)]

lemma grid_meets_rotRect_subset {j:ℕ}{q:ℤ×ℤ}{a b θ:ℝ}{y:E}
    (h:(gridSquare j q∩rotRect θ a b y).Nonempty):
    gridSquare j q⊆rotRect θ (a+2*gridSide j) (b+2*gridSide j) y:=by
  obtain ⟨z,hzQ,hzR⟩:=h
  intro x hx
  have hD:=grid_diameter hx hzQ
  have hcoord:|coord θ (x-z)|≤2*gridSide j:=(coord_abs_le_norm θ _).trans hD
  have htac:|tac θ (x-z)|≤2*gridSide j:=(tac_abs_le_norm θ _).trans hD
  have he:x-y=(x-z)+(z-y):=by abel
  change |coord θ (x-y)|≤a+2*gridSide j∧|tac θ (x-y)|≤b+2*gridSide j
  rw [he,rotated_coord_add,rotated_tac_add]
  constructor
  · exact (abs_add ..).trans (by linarith [hcoord,hzR.1])
  · exact (abs_add ..).trans (by linarith [htac,hzR.2])

/-- Actual sparse set mass on every rotated rectangle of sufficient size.
Countable grid meeting cells are charged by their true disjoint volumes. -/
theorem sparse_rotRect_mass {δ a b:ℝ}(hδ:0≤δ)(j:ℕ)
    (ha:gridSide j≤a)(hb:gridSide j≤b)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (θ:ℝ)(y:E):
    volume (B∩rotRect θ a b y)≤ENNReal.ofReal (36*δ*a*b):=by
  let I:Type:={q:ℤ×ℤ//(gridSquare j q∩rotRect θ a b y).Nonempty}
  let Q:I→Set E:=fun q=>gridSquare j q.1
  have hsub:B∩rotRect θ a b y⊆⋃q:I,B∩Q q:=by
    intro x hx
    let q:=gridLabel j x
    have hq:x∈gridSquare j q:=(gridSquare_label j q x).mpr rfl
    refine Set.mem_iUnion.mpr ⟨⟨q,⟨x,hq,hx.2⟩⟩,?_,?_⟩
    · exact hx.1
    · exact hq
  have hQsub:(⋃q:I,Q q)⊆rotRect θ (a+2*gridSide j) (b+2*gridSide j) y:=by
    intro x hx
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hx
    exact grid_meets_rotRect_subset q.2 hq
  have hQm:∀q,MeasurableSet (Q q):=fun q=>gridSquare_measurable _ _
  have hQd:Pairwise (Disjoint on Q):=fun q p h=>gridSquare_pairwise j (fun he=>h (Subtype.ext he))
  have H:∀q:I,volume (B∩Q q)≤ENNReal.ofReal δ*volume (Q q):=by
    intro q;dsimp [Q];rw [gridSquare_volume,←ENNReal.ofReal_mul hδ];exact hDensity _
  calc
    _≤volume (⋃q:I,B∩Q q):=measure_mono hsub
    _≤∑'q:I,volume (B∩Q q):=measure_iUnion_le _
    _≤∑'q:I,ENNReal.ofReal δ*volume (Q q):=ENNReal.tsum_le_tsum H
    _=ENNReal.ofReal δ*volume (⋃q:I,Q q):=by rw [ENNReal.tsum_mul_left,measure_iUnion hQd hQm]
    _≤ENNReal.ofReal δ*volume (rotRect θ (a+2*gridSide j) (b+2*gridSide j) y):=mul_le_mul_left' (measure_mono hQsub) _
    _≤_:=by
      have ha0:0<a:=(gridSide_pos j).trans_le ha
      have hb0:0<b:=(gridSide_pos j).trans_le hb
      have ha':0≤a+2*gridSide j:=by linarith [gridSide_pos j]
      have hb':0≤b+2*gridSide j:=by linarith [gridSide_pos j]
      rw [rotRect_volume θ ha' hb' y,←ENNReal.ofReal_mul hδ]
      apply ENNReal.ofReal_le_ofReal
      have H₁:a+2*gridSide j≤3*a:=by linarith
      have H₂:b+2*gridSide j≤3*b:=by linarith
      have H:=mul_le_mul H₁ H₂ hb' (by linarith:0≤3*a)
      have H':=(mul_le_mul_of_nonneg_left H (by positivity:0≤4*δ))
      nlinarith

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.SparseBump -/




namespace PlanarFourier
open MeasureTheory Set Filter Metric Complex R210.Actual
open scoped Classical ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2800000

def localizationEta:ℝ:=1/100000
lemma localizationEta_pos:0<localizationEta:=by norm_num [localizationEta]
def localizationBump : ContDiffBump (0:E):=
  ⟨localizationEta/2,localizationEta,by have H:=localizationEta_pos; positivity,by linarith [localizationEta_pos]⟩
def localizationMass:ℝ:=∫ξ:E,(localizationBump ξ:ℝ)
lemma localizationBump_integrable:Integrable (fun ξ:E=>(localizationBump ξ:ℝ)) volume:=
  localizationBump.continuous.integrable_of_hasCompactSupport localizationBump.hasCompactSupport
lemma localizationMass_pos:0<localizationMass:=
  localizationBump.integral_pos (μ:=volume)

def localizationSpectrum : Spectrum := ⟨
  fun ξ=>(2/localizationMass:ℝ) • (localizationBump ξ:ℂ),
  measurable_const.smul (Complex.continuous_ofReal.comp localizationBump.continuous).measurable,
  (localizationBump_integrable.ofReal).fun_smul _,
  ⟨2/localizationMass,fun ξ=>by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by have H:=localizationMass_pos; positivity),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (localizationBump.nonneg' ξ)]
    exact mul_le_of_le_one_right (by have H:=localizationMass_pos; positivity) ((localizationBump.le_one (x:=ξ)))⟩⟩
lemma localizationSpectrum_nonneg (ξ:E):
    ∃r:ℝ,0≤r∧localizationSpectrum ξ=(r:ℂ):=
  ⟨ (2/localizationMass)*localizationBump ξ,by have H:=localizationMass_pos; have H2:=localizationBump.nonneg' ξ; positivity,by simp [localizationSpectrum,Complex.real_smul]⟩
lemma localizationSpectrum_zero (ξ:E)(h:localizationEta≤‖ξ‖):localizationSpectrum ξ=0:=by
  have h' :localizationBump.rOut≤dist ξ (0:E):=by simpa [localizationBump,dist_zero_right] using h
  change (2/localizationMass:ℝ) • (localizationBump ξ:ℂ)=0
  rw [localizationBump.zero_of_le_dist h',Complex.ofReal_zero,smul_zero]
lemma localizationSpectrum_mass:(∫ξ:E,(localizationSpectrum ξ).re)=2:=by
  change (∫ξ:E,((2/localizationMass:ℝ) • (localizationBump ξ:ℂ)).re)=2
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [integral_const_mul,show (∫ξ:E,(localizationBump ξ:ℝ))=localizationMass from rfl]
  field_simp [localizationMass_pos.ne']

lemma localizationInverse_large {x:E}(hx:‖x‖≤2):1≤‖localizationSpectrum.inverse x‖:=by
  have hreal:(localizationSpectrum.inverse x).re=
      ∫ξ:E,Real.cos (2*Real.pi*inner ℝ ξ x)*(localizationSpectrum ξ).re:=by
    let F:E→ℂ:=fun ξ=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I) • localizationSpectrum ξ
    have hF:Integrable F volume:=by
      have hphase:Measurable (fun ξ:E=>Complex.exp (((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*Complex.I)):=by fun_prop
      apply localizationSpectrum.int.norm.mono'
        (hphase.aestronglyMeasurable.smul localizationSpectrum.int.aestronglyMeasurable)
      filter_upwards with ξ
      simp [norm_smul,Complex.norm_exp]
    unfold Spectrum.inverse
    rw [Real.fourierIntegralInv_eq']
    change (∫ξ:E,F ξ).re=_
    have hRe:(∫ξ:E,F ξ).re=∫ξ:E,(F ξ).re:=(integral_re hF).symm
    rw [hRe]
    apply integral_congr_ae
    filter_upwards with ξ
    obtain ⟨r,hr,he⟩:=localizationSpectrum_nonneg ξ
    unfold F
    rw [he,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re]
    simp
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [hreal]
  have H:∀ξ:E,(1/2:ℝ)*(localizationSpectrum ξ).re≤
       Real.cos (2*Real.pi*inner ℝ ξ x)*(localizationSpectrum ξ).re:=by
    intro ξ
    by_cases h:localizationEta≤‖ξ‖
    · rw [localizationSpectrum_zero ξ h,Complex.zero_re];simp
    · obtain ⟨r,hr,he⟩:=localizationSpectrum_nonneg ξ
      rw [he,Complex.ofReal_re]
      apply mul_le_mul_of_nonneg_right _ hr
      have hC:|inner ℝ ξ x|≤‖ξ‖*‖x‖:=abs_real_inner_le_norm _ _
      have hphase:|2*Real.pi*inner ℝ ξ x|≤Real.pi/3:=by
        rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        have H₁:|inner ℝ ξ x|≤2*localizationEta:=
          hC.trans (by nlinarith [mul_le_mul (le_of_not_ge h) hx (norm_nonneg x) (localizationEta_pos.le)])
        unfold localizationEta at H₁
        nlinarith [mul_le_mul_of_nonneg_left H₁ (show 0≤2*Real.pi by positivity),Real.pi_pos]
      have hc:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]:Real.pi/3≤Real.pi) hphase
      rwa [Real.cos_pi_div_three,Real.cos_abs] at hc
  have hi:Integrable (fun ξ:E=>Real.cos (2*Real.pi*inner ℝ ξ x)*(localizationSpectrum ξ).re):=by
    have hcos:Measurable (fun ξ:E=>Real.cos (2*Real.pi*inner ℝ ξ x)):=
      (show Continuous (fun ξ:E=>Real.cos (2*Real.pi*inner ℝ ξ x)) from by fun_prop).measurable
    refine localizationSpectrum.int.norm.mono'
      (hcos.mul (Complex.continuous_re.measurable.comp localizationSpectrum.meas)).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)).trans ?_
    simpa using Complex.abs_re_le_norm (localizationSpectrum ξ)
  have hlow: (∫ξ:E,(1/2:ℝ)*(localizationSpectrum ξ).re)≤
      ∫ξ:E,Real.cos (2*Real.pi*inner ℝ ξ x)*(localizationSpectrum ξ).re:=
    integral_mono (localizationSpectrum.int.re.const_mul _) hi H
  rw [integral_const_mul,localizationSpectrum_mass] at hlow
  linarith

def inverseShift (lam mu θ:ℝ)(z:E):E :=
  planeChart.symm (lam*tac θ z,mu*coord θ z)
lemma inverseShift_apply (lam mu θ:ℝ)(z:E):
    planeChart (inverseShift lam mu θ z)=(lam*tac θ z,mu*coord θ z):=by
  simp [inverseShift]
lemma inverseShift_shift {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(x:E):
    inverseShift lam mu θ (shiftLinear lam mu θ x)=x:=by
  apply planeChart.injective
  rw [inverseShift_apply,coord_shift,tac_shift,planeChart_apply,
    mul_div_cancel₀ _ hlam.ne',mul_div_cancel₀ _ hmu.ne']

/-- The spectral anisotropic shift is literal support and actual Haar
Jacobian, not a formal proxy for a physical cutoff. -/
def localizerRaw (lam mu θ:ℝ)(y z:E):ℂ :=
  (lam*mu:ℝ) •
      (localizationSpectrum (inverseShift lam mu θ z) *
        Complex.exp (↑(-2*Real.pi*inner ℝ z y)*Complex.I))
lemma localizerRaw_measurable (lam mu θ:ℝ)(y:E):Measurable (localizerRaw lam mu θ y):=by
  unfold localizerRaw inverseShift
  refine measurable_const.smul ((localizationSpectrum.meas.comp
    (planeChart.symm.measurable.comp ((measurable_const.mul (tac_continuous θ).measurable).prodMk
       (measurable_const.mul (coord_continuous θ).measurable)))).mul ?_)
  exact (show Continuous (fun z:E=>Complex.exp (↑(-2*Real.pi*inner ℝ z y)*Complex.I)) from by fun_prop).measurable
lemma localizerRaw_bound {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y z:E):
    ‖localizerRaw lam mu θ y z‖≤lam*mu*(2/localizationMass):=by
  unfold localizerRaw
  rw [norm_smul,norm_mul (lam:ℝ) mu,norm_mul,Complex.norm_exp,
    show (↑(-2*Real.pi*inner ℝ z y)*Complex.I:ℂ).re=0 by simp,
    Real.exp_zero,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hlam,abs_of_pos hmu]
  change lam*mu*‖ (2/localizationMass:ℝ) • (localizationBump (inverseShift lam mu θ z):ℂ)‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by have H:=localizationMass_pos; positivity),Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (localizationBump.nonneg' _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by have H:=localizationMass_pos; positivity) ((localizationBump.le_one (x:=inverseShift lam mu θ z))))
    (by positivity)
lemma localizerRaw_integrable {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y:E):
    Integrable (localizerRaw lam mu θ y) volume:=by
  let A:=shiftLinear lam mu θ
  have hmap:=shiftLinear_map hlam hmu θ
  have hcomp:Integrable (fun x:E=>localizerRaw lam mu θ y (A x)) volume:=by
    apply (localizationSpectrum.int.norm.const_mul (lam*mu)).mono'
      ((localizerRaw_measurable lam mu θ y).comp A.continuous_of_finiteDimensional.measurable).aestronglyMeasurable
    filter_upwards with x
    change ‖localizerRaw lam mu θ y (shiftLinear lam mu θ x)‖≤_
    unfold localizerRaw
    rw [inverseShift_shift hlam hmu θ x,norm_smul,norm_mul (lam:ℝ) mu,norm_mul,Complex.norm_exp]
    simp [Real.norm_eq_abs,abs_of_pos hlam,abs_of_pos hmu]
  have H:Integrable (localizerRaw lam mu θ y) (Measure.map A volume):=
    (integrable_map_measure (localizerRaw_measurable lam mu θ y).aestronglyMeasurable
      A.continuous_of_finiteDimensional.measurable.aemeasurable).mpr hcomp
  rw [hmap] at H
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (mul_pos hlam hmu)).ne'
    ENNReal.ofReal_ne_top).mp H

def localizer (lam mu θ:ℝ)(hlam:0<lam)(hmu:0< mu)(y:E):Spectrum:=
  ⟨localizerRaw lam mu θ y,localizerRaw_measurable _ _ _ _,
   localizerRaw_integrable hlam hmu θ y,⟨_,localizerRaw_bound hlam hmu θ y⟩⟩
def supportBox (lam mu θ:ℝ):Set E:=
  {z| |coord θ z|≤localizationEta/mu ∧ |tac θ z|≤localizationEta/lam}
lemma localizer_support {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y:E):
    ∀z∉supportBox lam mu θ,localizer lam mu θ hlam hmu y z=0:=by
  intro z hz
  have hh:localizationEta≤‖inverseShift lam mu θ z‖:=by
    by_contra hh
    have h0:=plane_coord_le_norm (inverseShift lam mu θ z) 0
    have h1:=plane_coord_le_norm (inverseShift lam mu θ z) 1
    change |(planeChart (inverseShift lam mu θ z)).1|≤_ at h0
    change |(planeChart (inverseShift lam mu θ z)).2|≤_ at h1
    rw [inverseShift_apply] at h0 h1
    simp only [abs_mul,abs_of_pos hlam,abs_of_pos hmu] at h0 h1
    apply hz
    exact ⟨ (le_div_iff₀ hmu).mpr (by linarith), (le_div_iff₀ hlam).mpr (by linarith)⟩
  change localizerRaw lam mu θ y z=0
  unfold localizerRaw
  rw [localizationSpectrum_zero _ hh,zero_mul,smul_zero]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.SparseBumpInverse -/

namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped ENNReal FourierTransform RealInnerProductSpace Classical
open Filter
noncomputable section
set_option maxHeartbeats 3000000

def physicalShift (lam mu θ:ℝ)(z:E):E:=
  planeChart.symm (tac θ z/lam,coord θ z/mu)

lemma shift_inner (lam mu θ:ℝ)(u x:E):
    inner ℝ (shiftLinear lam mu θ u) x=inner ℝ u (physicalShift lam mu θ x):=by
  rw [rotated_dot θ,coord_shift,tac_shift,dot_coordinates]
  simp only [physicalShift,planeChart_inv_zero,planeChart_inv_one]
  ring

lemma localizerRaw_shift {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y u:E):
    localizerRaw lam mu θ y (shiftLinear lam mu θ u)=
      (lam*mu:ℝ) • (localizationSpectrum u*cis2pi (-inner ℝ (shiftLinear lam mu θ u) y)):=by
  unfold localizerRaw
  rw [inverseShift_shift hlam hmu θ]
  congr 2
  unfold cis2pi
  congr 1
  push_cast
  ring

lemma localizerRaw_inverse_integrand {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y x u:E):
    cis2pi (inner ℝ (shiftLinear lam mu θ u) x) *
      localizerRaw lam mu θ y (shiftLinear lam mu θ u)=
    (lam*mu:ℝ) • (cis2pi (inner ℝ u (physicalShift lam mu θ (x-y)))*localizationSpectrum u):=by
  rw [localizerRaw_shift hlam hmu θ]
  -- Combine the two unit complex factors first, independent of localization.
  simp only [Complex.real_smul]
  rw [←shift_inner]
  have H:(inner ℝ (shiftLinear lam mu θ u) (x-y))=
      inner ℝ (shiftLinear lam mu θ u) x + -inner ℝ (shiftLinear lam mu θ u) y:=by
    rw [inner_sub_right,sub_eq_add_neg]
  rw [H,cis2pi_add]
  ring

lemma localizer_inverse_formula {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y x:E):
    (localizer lam mu θ hlam hmu y).inverse x=
      localizationSpectrum.inverse (physicalShift lam mu θ (x-y)):=by
  let A:=shiftLinear lam mu θ
  let F:E→ℂ:=fun z=>cis2pi (inner ℝ z x)*localizerRaw lam mu θ y z
  have hF:Measurable F:=((show Continuous (fun z:E=>cis2pi (inner ℝ z x)) by
    unfold cis2pi;fun_prop).measurable).mul (localizerRaw_measurable lam mu θ y)
  have H:=integral_map (μ:=volume) A.continuous_of_finiteDimensional.measurable.aemeasurable
      (hF.aestronglyMeasurable : AEStronglyMeasurable F (Measure.map A volume))
  rw [show Measure.map A volume=ENNReal.ofReal (lam*mu) • (volume:Measure E) from
      shiftLinear_map hlam hmu θ,integral_smul_measure,ENNReal.toReal_ofReal (mul_pos hlam hmu).le] at H
  have HC:(fun u:E=>F (A u))=
      (fun u:E=>(lam*mu:ℝ) • (cis2pi (inner ℝ u (physicalShift lam mu θ (x-y)))*localizationSpectrum u)):=by
    funext u
    exact localizerRaw_inverse_integrand hlam hmu θ y x u
  simp only [HC,integral_smul] at H
  have he: (∫z:E,F z)=(localizer lam mu θ hlam hmu y).inverse x:=by
    rw [Spectrum.inverse,Real.fourierIntegralInv_eq']
    rfl
  have he2:(∫u:E,cis2pi (inner ℝ u (physicalShift lam mu θ (x-y)))*localizationSpectrum u)=
      localizationSpectrum.inverse (physicalShift lam mu θ (x-y)):=by
    rw [Spectrum.inverse,Real.fourierIntegralInv_eq']
    rfl
  rw [he,he2] at H
  exact smul_right_injective ℂ (mul_pos hlam hmu).ne' H

lemma localizer_inverse_large {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y x:E)
    (hx:x∈rotRect θ mu lam y):1≤‖ (localizer lam mu θ hlam hmu y).inverse x‖:=by
  rw [localizer_inverse_formula hlam hmu θ]
  apply localizationInverse_large
  rw [physicalShift]
  have H:=plane_norm_pair (tac θ (x-y)/lam,coord θ (x-y)/mu)
  have H0:|tac θ (x-y)/lam|≤1:=by
    rw [abs_div,abs_of_pos hlam,div_le_iff₀ hlam,one_mul]
    exact hx.2
  have H1:|coord θ (x-y)/mu|≤1:=by
    rw [abs_div,abs_of_pos hmu,div_le_iff₀ hmu,one_mul]
    exact hx.1
  have H0s:=pow_le_pow_left₀ (abs_nonneg _) H0 2
  have H1s:=pow_le_pow_left₀ (abs_nonneg _) H1 2
  rw [sq_abs] at H0s H1s
  nlinarith [norm_nonneg (planeChart.symm (tac θ (x-y)/lam,coord θ (x-y)/mu))]

lemma localizer_inverse_translate {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y x:E):
    (localizer lam mu θ hlam hmu y).inverse x=
      (localizer lam mu θ hlam hmu 0).inverse (x-y):=by
  rw [localizer_inverse_formula hlam hmu θ,localizer_inverse_formula hlam hmu θ,sub_zero]

lemma localizer_energy_frequency {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(y:E):
    (∫z:E,‖localizer lam mu θ hlam hmu y z‖^2)=
      (lam*mu)*(∫u:E,‖localizationSpectrum u‖^2):=by
  let A:=shiftLinear lam mu θ
  let F:E→ℝ:=fun z=>‖localizerRaw lam mu θ y z‖^2
  have hF:Measurable F:=(localizerRaw_measurable lam mu θ y).norm.pow_const 2
  have H:=integral_map (μ:=volume) A.continuous_of_finiteDimensional.measurable.aemeasurable
      (hF.aestronglyMeasurable : AEStronglyMeasurable F (Measure.map A volume))
  rw [show Measure.map A volume=ENNReal.ofReal (lam*mu) • (volume:Measure E) from
    shiftLinear_map hlam hmu θ,integral_smul_measure,ENNReal.toReal_ofReal (mul_pos hlam hmu).le,
    smul_eq_mul] at H
  have he:(fun u:E=>F (A u))=fun u:E=>(lam*mu)^2*‖localizationSpectrum u‖^2:=by
    funext u
    unfold F A
    rw [localizerRaw_shift hlam hmu θ,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hlam hmu),
      norm_mul,cis2pi_norm,mul_one,mul_pow]
  rw [he,integral_const_mul] at H
  apply mul_left_cancel₀ (mul_pos hlam hmu).ne'
  change (lam*mu)*(∫z:E,F z)=(lam*mu)*((lam*mu)*∫u:E,‖localizationSpectrum u‖^2)
  rw [←mul_assoc,←pow_two]
  exact H

def localizerMass2:ℝ:=∫u:E,‖localizationSpectrum u‖^2
lemma localizerMass2_nonneg:0≤localizerMass2:=integral_nonneg (fun _=>sq_nonneg _)

lemma localizer_inverse_center_energy {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(x:E):
    energy volume (fun y:E=>(localizer lam mu θ hlam hmu y).inverse x)=
      ENNReal.ofReal (lam*mu*localizerMass2):=by
  let v: E→ℂ:=(localizer lam mu θ hlam hmu 0).inverse
  have H:(fun y:E=>(localizer lam mu θ hlam hmu y).inverse x)=fun y:E=>v (x-y):=by
    funext y; exact localizer_inverse_translate hlam hmu θ y x
  rw [H]
  unfold energy
  have h:Integrable (fun y:E=>‖v y‖^2) volume:=
    (memLp_two_iff_integrable_sq_norm ((localizer lam mu θ hlam hmu 0).inverse_mem2.aestronglyMeasurable)).mp
      (localizer lam mu θ hlam hmu 0).inverse_mem2
  rw [←ofReal_integral_eq_lintegral_ofReal (h.comp_sub_left x) (Eventually.of_forall (fun y=>sq_nonneg _)),
    integral_sub_left_eq_self (fun y:E=>‖v y‖^2) volume x]
  congr 1
  change (∫y:E,‖ (localizer lam mu θ hlam hmu 0).inverse y‖^2)=_
  rw [Spectrum.energy,localizer_energy_frequency hlam hmu θ]
  rfl

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.SparseConvolution -/


namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped ENNReal FourierTransform RealInnerProductSpace Classical
open Filter
noncomputable section
set_option maxHeartbeats 2500000

lemma spectrum_sq_integrable (s:Spectrum):
    Integrable (fun x:E=>‖s x‖^2) volume:=
  (memLp_two_iff_integrable_sq_norm s.meas.aestronglyMeasurable).mp s.mem2
lemma spectrum_energy (s:Spectrum):
    energy volume s.inverse=energy volume s.fn:=by
  unfold energy
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm s.inverse_mem2.aestronglyMeasurable).mp s.inverse_mem2)
    (Eventually.of_forall (fun _=>sq_nonneg _)),Spectrum.energy,
    ofReal_integral_eq_lintegral_ofReal (spectrum_sq_integrable s)
    (Eventually.of_forall (fun _=>sq_nonneg _))]

lemma lintegral_CS {X:Type*}[MeasurableSpace X](μ:Measure X)
    (u v:X→ℝ≥0∞)(hu:Measurable u)(hv:Measurable v):
    (∫⁻x,u x*v x ∂μ)≤
      (∫⁻x,(u x)^2 ∂μ)^(1/2:ℝ)*(∫⁻x,(v x)^2 ∂μ)^(1/2:ℝ):=by
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (show (2:ℝ).HolderConjugate 2 by
    norm_num [Real.holderConjugate_iff]) hu.aemeasurable hv.aemeasurable
  simpa only [Pi.mul_apply,←ENNReal.rpow_natCast,Nat.cast_ofNat] using H

lemma ofReal_norm_integral_le {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℂ}(hf:Integrable f μ):
    ENNReal.ofReal ‖∫x,f x ∂μ‖≤∫⁻x,ENNReal.ofReal ‖f x‖ ∂μ:=by
  rw [←ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall (fun _=>norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

lemma support_convolution_slice {s t:Spectrum}{A B:Set E}
    (ha:∀x∉A,s x=0)(hb:∀x∉B,t x=0)(u:E):
    (fun x:E=>s x*star (t (x-u)))=
      {x:E|x∈A∧x-u∈B}.indicator (fun x:E=>s x*star (t (x-u))):=by
  funext x
  by_cases h:x∈A∧x-u∈B
  · exact (indicator_of_mem (show x∈{x:E|x∈A∧x-u∈B} from h) (fun x:E=>s x*star (t (x-u)))).symm
  · push_neg at h
    rw [indicator_of_notMem (show x∉{x:E|x∈A∧x-u∈B} from by
      intro hx;exact h hx.1 hx.2)]
    by_cases hs:x∈A
    · rw [hb _ (h hs),star_zero,mul_zero]
    · rw [ha _ hs,zero_mul]

lemma overlap_slice_pointwise {s t:Spectrum}{A B:Set E}
    (hA:MeasurableSet A)(hB:MeasurableSet B)
    (ha:∀x∉A,s x=0)(hb:∀x∉B,t x=0)(u:E):
    ENNReal.ofReal (‖s.product t.reflectConj u‖^2)≤
      volume {x:E|x∈A∧x-u∈B} *
      ∫⁻x:E,ENNReal.ofReal (‖s x‖^2)*ENNReal.ofReal (‖t (x-u)‖^2):=by
  let O:Set E:={x:E|x∈A∧x-u∈B}
  have hO:MeasurableSet O:=hA.inter (hB.preimage (by fun_prop))
  let f:E→ℂ:=fun x=>s x*star (t (x-u))
  have hf:Integrable f volume:=by
    obtain ⟨C,hC⟩:=s.bound
    have ht':Integrable (fun x:E=>t (x-u)) volume:=t.int.comp_sub_right u
    have hts:Measurable (fun x:E=>star (t (x-u))):=
      continuous_star.measurable.comp (t.meas.comp (by fun_prop))
    apply (ht'.norm.smul C).mono' (s.meas.mul hts).aestronglyMeasurable
    filter_upwards with x
    change ‖s x*star (t (x-u))‖≤C*‖t (x-u)‖
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have he:(s.product t.reflectConj) u=∫x in O,f x:=by
    change (∫x,s x*star (t (-(u-x))))=_
    simp only [neg_sub]
    have hF:f=O.indicator f:=support_convolution_slice ha hb u
    change (∫x:E,f x)=_
    calc
      _=(∫x:E,O.indicator f x):=congrArg (fun F:E→ℂ=>∫x:E,F x) hF
      _=_:=integral_indicator hO
  rw [he]
  have hcs:=lintegral_CS (volume.restrict O) (fun x:E=>1)
      (fun x:E=>ENNReal.ofReal ‖f x‖) measurable_const
      ((s.meas.mul (continuous_star.measurable.comp (t.meas.comp (by fun_prop)))).norm.ennreal_ofReal)
  simp only [one_mul,one_pow,lintegral_one,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hcs
  have H:ENNReal.ofReal ‖∫x in O,f x‖≤
      (volume O)^(1/2:ℝ)*(∫⁻x in O,ENNReal.ofReal ‖f x‖^2)^(1/2:ℝ):=
    (ofReal_norm_integral_le hf.integrableOn).trans hcs
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
  refine (pow_le_pow_left' H 2).trans ?_
  rw [mul_pow]
  have hsqrt2 (z:ℝ≥0∞):(z^(1/(2:ℝ)))^(2:ℕ)=z:=by
    rw [←ENNReal.rpow_mul_natCast]
    rw [show (1/(2:ℝ))*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one]
  simp only [hsqrt2]
  refine mul_le_mul_left' ?_ _
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  apply lintegral_congr
  intro x
  unfold f
  rw [norm_mul,norm_star,ENNReal.ofReal_mul (norm_nonneg _),mul_pow,
    ←ENNReal.ofReal_pow (norm_nonneg _) 2,←ENNReal.ofReal_pow (norm_nonneg _) 2]

/-- Sharp overlap-to-bilinear L² transfer for actual Fourier spectra. -/
theorem actual_overlap_bilinear {s t:Spectrum}{A B:Set E}
    (hA:MeasurableSet A)(hB:MeasurableSet B)
    (ha:∀x∉A,s x=0)(hb:∀x∉B,t x=0)(K:ℝ≥0∞)
    (hK:∀u:E,volume {x:E|x∈A∧x-u∈B}≤K):
    energy volume (fun x:E=>s.inverse x*star (t.inverse x))≤
      K*energy volume s.inverse*energy volume t.inverse:=by
  have he:(fun x:E=>s.inverse x*star (t.inverse x))=(s.product t.reflectConj).inverse:=by
    funext x;rw [Spectrum.inverse_product,Spectrum.inverse_reflectConj]
  rw [he,spectrum_energy (s.product t.reflectConj),spectrum_energy s,spectrum_energy t]
  unfold energy
  let G:E×E→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖s z.2‖^2)*ENNReal.ofReal (‖t (z.2-z.1)‖^2)
  have hG:Measurable G:=by
    unfold G
    exact ((s.meas.comp measurable_snd).norm.pow_const 2).ennreal_ofReal.mul
      ((t.meas.comp (by fun_prop)).norm.pow_const 2).ennreal_ofReal
  calc
    _≤∫⁻u:E,K*(∫⁻x:E,G (u,x)):=lintegral_mono (fun u=>
      (overlap_slice_pointwise hA hB ha hb u).trans (mul_le_mul_right' (hK u) _))
    _=K*(∫⁻u:E,∫⁻x:E,G (u,x)):=by
      rw [lintegral_const_mul K hG.lintegral_prod_right']
    _=K*(∫⁻x:E,∫⁻u:E,G (u,x)):=by
      rw [←lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
    _=_:=by
      have H (x:E):(∫⁻u:E,G (u,x))=
          ENNReal.ofReal (‖s x‖^2)*(∫⁻u:E,ENNReal.ofReal (‖t u‖^2)):=by
        change (∫⁻u:E,ENNReal.ofReal (‖s x‖^2)*ENNReal.ofReal (‖t (x-u)‖^2))=_
        have hm:Measurable (fun u:E=>ENNReal.ofReal (‖t (x-u)‖^2)):=
          ((t.meas.comp (show Measurable (fun u:E=>x-u) from by fun_prop)).norm.pow_const 2).ennreal_ofReal
        rw [lintegral_const_mul _ hm]
        congr 1
        exact lintegral_sub_left_eq_self (μ:=volume) (fun u:E=>ENNReal.ofReal (‖t u‖^2)) x
      simp_rw [H]
      rw [lintegral_mul_const _ (s.meas.norm.pow_const 2).ennreal_ofReal,mul_assoc]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.SparseAveraging -/

namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped ENNReal FourierTransform RealInnerProductSpace Classical
open Filter
noncomputable section
set_option maxHeartbeats 2800000

def eroot (a:ℝ≥0∞):ℝ≥0∞:=a^(1/2:ℝ)
lemma eroot_mul (a b:ℝ≥0∞):eroot (a*b)=eroot a*eroot b:=
  ENNReal.mul_rpow_of_nonneg a b (by norm_num)
lemma eroot_sq (a:ℝ≥0∞):eroot (a^2)=a:=by
  unfold eroot
  rw [←ENNReal.rpow_natCast_mul]
  rw [show ((2:ℕ):ℝ)*(1/(2:ℝ))=1 by norm_num,ENNReal.rpow_one]
lemma eroot_mul_self (a:ℝ≥0∞):eroot a*eroot a=a:=by
  rw [←eroot_mul,←pow_two,eroot_sq]
lemma eroot_mono {a b:ℝ≥0∞}(h:a≤b):eroot a≤eroot b:=ENNReal.rpow_le_rpow h (by norm_num)
lemma eroot_measurable:Measurable eroot:=ENNReal.continuous_rpow_const.measurable
lemma ofReal_sq' {r:ℝ}(h:0≤r):ENNReal.ofReal (r^2)=(ENNReal.ofReal r)^2:=ENNReal.ofReal_pow h 2

lemma localizer_inverse_joint {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ):
    Continuous (fun z:E×E=>(localizer lam mu θ hlam hmu z.1).inverse z.2):=by
  simp_rw [localizer_inverse_formula hlam hmu θ]
  apply localizationSpectrum.inverse_continuous.comp
  let C:=PiLp.continuousLinearEquiv (𝕜:=ℝ) (p:=2) (β:=fun _:Fin 2=>ℝ)
  apply C.symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z:E×E=>tac θ (z.2-z.1)/lam)
    exact ((tac_continuous θ).comp (continuous_snd.sub continuous_fst)).div_const _
  · change Continuous (fun z:E×E=>coord θ (z.2-z.1)/mu)
    exact ((coord_continuous θ).comp (continuous_snd.sub continuous_fst)).div_const _

def localizedEnergy {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(s:Spectrum)(y:E):ℝ≥0∞:=
  energy volume ((localizer lam mu θ hlam hmu y).product s).inverse
lemma localizedEnergy_measurable {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(s:Spectrum):
    Measurable (localizedEnergy hlam hmu θ s):=by
  unfold localizedEnergy energy
  simp_rw [Spectrum.inverse_product]
  exact ((((localizer_inverse_joint hlam hmu θ).mul
    (s.inverse_continuous.comp continuous_snd)).norm.pow 2).measurable.ennreal_ofReal).lintegral_prod_right'

lemma localizedEnergy_integral {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(s:Spectrum):
    (∫⁻y:E,localizedEnergy hlam hmu θ s y)=
      ENNReal.ofReal (lam*mu*localizerMass2)*energy volume s.inverse:=by
  unfold localizedEnergy energy
  simp_rw [Spectrum.inverse_product,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let G:E×E→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖ (localizer lam mu θ hlam hmu z.1).inverse z.2‖^2)*
    ENNReal.ofReal (‖s.inverse z.2‖^2)
  have hG:Measurable G:=(((localizer_inverse_joint hlam hmu θ).norm.pow 2).measurable.ennreal_ofReal).mul
    (((s.inverse_continuous.comp continuous_snd).norm.pow 2).measurable.ennreal_ofReal)
  change (∫⁻y:E,∫⁻x:E,G (y,x))=_
  rw [←lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
  have H:∀x:E,(∫⁻y:E,G (y,x))=
      ENNReal.ofReal (lam*mu*localizerMass2)*ENNReal.ofReal (‖s.inverse x‖^2):=by
    intro x
    unfold G
    have hm:Measurable (fun y:E=>ENNReal.ofReal (‖ (localizer lam mu θ hlam hmu y).inverse x‖^2)) :=
      (((localizer_inverse_joint hlam hmu θ).comp (continuous_id.prodMk continuous_const)).norm.pow 2).measurable.ennreal_ofReal
    change (∫⁻y:E,ENNReal.ofReal (‖(localizer lam mu θ hlam hmu y).inverse x‖^2)*ENNReal.ofReal (‖s.inverse x‖^2))=_
    rw [lintegral_mul_const _ hm]
    exact congrArg (fun a:ℝ≥0∞=>a*ENNReal.ofReal (‖s.inverse x‖^2)) (localizer_inverse_center_energy hlam hmu θ x)
  simp_rw [H]
  rw [lintegral_const_mul _ ((s.inverse_continuous.norm.pow 2).measurable.ennreal_ofReal)]

lemma localPair_restrict_bound {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)
    (s t:Spectrum)(B:Set E)(hB:MeasurableSet B)(y:E)(D K:ℝ≥0∞)
    (hD:volume (B∩rotRect θ mu lam y)≤D)
    (hK:energy volume (fun x:E=>((localizer lam mu θ hlam hmu y).product s).inverse x*
          star (((localizer lam mu θ hlam hmu y).product t).inverse x))≤
      K*localizedEnergy hlam hmu θ s y*localizedEnergy hlam hmu θ t y):
    (∫⁻x in B∩rotRect θ mu lam y,ENNReal.ofReal (‖s.inverse x‖*‖t.inverse x‖))≤
      eroot D*eroot K*eroot (localizedEnergy hlam hmu θ s y)*
        eroot (localizedEnergy hlam hmu θ t y):=by
  let C:=B∩rotRect θ mu lam y
  have hC:MeasurableSet C:=hB.inter (rotRect_measurable _ _ _ _)
  let S:=(localizer lam mu θ hlam hmu y).product s
  let T:=(localizer lam mu θ hlam hmu y).product t
  let F:E→ℂ:=fun x=>S.inverse x*star (T.inverse x)
  have hFm:Measurable F:=S.inverse_continuous.measurable.mul (continuous_star.measurable.comp T.inverse_continuous.measurable)
  have hf:(∀x∈C,ENNReal.ofReal (‖s.inverse x‖*‖t.inverse x‖)≤ENNReal.ofReal ‖F x‖):=by
    intro x hx
    have H:=localizer_inverse_large hlam hmu θ y x hx.2
    apply ENNReal.ofReal_le_ofReal
    unfold F S T
    rw [norm_mul,norm_star,Spectrum.inverse_product,Spectrum.inverse_product,norm_mul,norm_mul]
    calc
      _=(1*‖s.inverse x‖)*(1*‖t.inverse x‖):=by ring
      _≤_:=by gcongr
  refine (lintegral_mono_ae ((ae_restrict_iff' hC).mpr
    (Eventually.of_forall hf))).trans ?_
  have H:=lintegral_CS (volume.restrict C) (fun _=>1) (fun x:E=>ENNReal.ofReal ‖F x‖)
    measurable_const hFm.norm.ennreal_ofReal
  simp only [one_mul,one_pow,lintegral_one,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  refine H.trans ?_
  have HF:(∫⁻x in C,ENNReal.ofReal ‖F x‖^2)≤energy volume F:=by
    unfold energy
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  change eroot (volume C)*eroot (∫⁻x in C,ENNReal.ofReal ‖F x‖^2)≤_
  calc
    _≤eroot D*eroot (K*localizedEnergy hlam hmu θ s y*localizedEnergy hlam hmu θ t y):=
      mul_le_mul' (eroot_mono hD) (eroot_mono (HF.trans hK))
    _=_:=by rw [eroot_mul,eroot_mul];ac_rfl

lemma centered_rectangle_lintegral {a b:ℝ}(ha:0≤a)(hb:0≤b)(θ:ℝ)
    (B:Set E)(hB:MeasurableSet B)(f:E→ℝ≥0∞)(hf:Measurable f):
    (∫⁻y:E,∫⁻x in B∩rotRect θ a b y,f x)=
      ENNReal.ofReal (4*a*b)*(∫⁻x in B,f x):=by
  let G:E×E→ℝ≥0∞:=fun z=>(rotRect θ a b z.1).indicator
    (fun x=>B.indicator f x) z.2
  have hR:MeasurableSet {z:E×E|z.2∈rotRect θ a b z.1}:=
    (isClosed_le ((coord_continuous θ).comp (continuous_snd.sub continuous_fst)).abs continuous_const).measurableSet.inter
      ((isClosed_le ((tac_continuous θ).comp (continuous_snd.sub continuous_fst)).abs continuous_const).measurableSet)
  have hG:Measurable G:=by
    have he:G={z:E×E|z.2∈rotRect θ a b z.1}.indicator ((B.indicator f)∘Prod.snd):=by
      funext z
      by_cases hz:z.2∈rotRect θ a b z.1 <;> simp [G,hz]
    rw [he]
    exact ((hf.indicator hB).comp measurable_snd).indicator hR
  have L:∀y:E,(∫⁻x in B∩rotRect θ a b y,f x)=∫⁻x:E,G (y,x):=by
    intro y
    rw [←lintegral_indicator (hB.inter (rotRect_measurable _ _ _ _))]
    apply lintegral_congr
    intro x
    unfold G
    by_cases h₁:x∈B <;> by_cases h₂:x∈rotRect θ a b y <;> simp [h₁,h₂]
  simp_rw [L]
  rw [←lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
  have H:∀x:E,(∫⁻y:E,G (y,x))=
      ENNReal.ofReal (4*a*b)*(B.indicator f x):=by
    intro x
    have he:(fun y:E=>G (y,x))=fun y:E=>
      (rotRect θ a b x).indicator (fun _=>1) y*(B.indicator f x):=by
      funext y
      by_cases hy:y∈rotRect θ a b x
      · simp [G,hy,(rotRect_symm_center θ a b x y).mpr hy]
      · have hn:x∉rotRect θ a b y:=fun h=>hy ((rotRect_symm_center θ a b x y).mp h)
        simp [G,hy,hn]
    rw [he,lintegral_mul_const _ (measurable_const.indicator (rotRect_measurable _ _ _ _)),
      lintegral_indicator (rotRect_measurable _ _ _ _),lintegral_one,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,rotRect_volume θ ha hb]
  simp_rw [H]
  rw [lintegral_const_mul _ (hf.indicator hB),lintegral_indicator hB]

/-- Actual rectangle averaging of localized product estimates.  In particular
the two spectral energies are not assumed to survive localization: their
center integrals were independently established above. -/
theorem sparse_bilinear_average {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)
    (s t:Spectrum)(B:Set E)(hB:MeasurableSet B)(D K:ℝ≥0∞)
    (hD:∀y:E,volume (B∩rotRect θ mu lam y)≤D)
    (hK:∀y:E,energy volume (fun x:E=>((localizer lam mu θ hlam hmu y).product s).inverse x*
          star (((localizer lam mu θ hlam hmu y).product t).inverse x))≤
      K*localizedEnergy hlam hmu θ s y*localizedEnergy hlam hmu θ t y):
    ENNReal.ofReal (4*mu*lam)*(∫⁻x in B,ENNReal.ofReal (‖s.inverse x‖*‖t.inverse x‖))≤
      eroot (D*K)*ENNReal.ofReal (lam*mu*localizerMass2)*
        eroot (energy volume s.inverse)*eroot (energy volume t.inverse):=by
  rw [←centered_rectangle_lintegral hmu.le hlam.le θ B hB _
    ((s.inverse_continuous.norm.mul t.inverse_continuous.norm).measurable.ennreal_ofReal)]
  have H:Measurable (fun y:E=>eroot (localizedEnergy hlam hmu θ s y)*eroot (localizedEnergy hlam hmu θ t y)):=
    (eroot_measurable.comp (localizedEnergy_measurable hlam hmu θ s)).mul
      (eroot_measurable.comp (localizedEnergy_measurable hlam hmu θ t))
  calc
    _≤∫⁻y:E,eroot (D*K)*(eroot (localizedEnergy hlam hmu θ s y)*eroot (localizedEnergy hlam hmu θ t y)):=by
      apply lintegral_mono
      intro y
      simp only [eroot_mul,mul_assoc]
      simpa only [mul_assoc] using localPair_restrict_bound hlam hmu θ s t B hB y D K (hD y) (hK y)
    _=eroot (D*K)*(∫⁻y:E,eroot (localizedEnergy hlam hmu θ s y)*eroot (localizedEnergy hlam hmu θ t y)):=by rw [lintegral_const_mul _ H]
    _≤eroot (D*K)*(eroot (∫⁻y:E,localizedEnergy hlam hmu θ s y)*eroot (∫⁻y:E,localizedEnergy hlam hmu θ t y)):=by
      apply mul_le_mul_left'
      have he:∀a:ℝ≥0∞,eroot a^2=a:=by
        intro a;rw [pow_two,eroot_mul_self]
      simpa only [Function.comp_apply,he] using (lintegral_CS volume _ _
        (eroot_measurable.comp (localizedEnergy_measurable hlam hmu θ s))
        (eroot_measurable.comp (localizedEnergy_measurable hlam hmu θ t)))
    _=_:=by
      simp_rw [localizedEnergy_integral hlam hmu θ,eroot_mul]
      let C:=ENNReal.ofReal (lam*mu*localizerMass2)
      calc
        _=(eroot D*eroot K)*(eroot C*eroot C)*
            eroot (energy volume s.inverse)*eroot (energy volume t.inverse):=by dsimp [C];ac_rfl
        _=_:=by rw [eroot_mul_self]

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.rotRect_measurable
#print axioms PlanarFourier.rotRect_volume
#print axioms PlanarFourier.rotRect_symm_center
#print axioms PlanarFourier.rotRect_center_mass
#print axioms PlanarFourier.grid_coord_diff
#print axioms PlanarFourier.grid_diameter
#print axioms PlanarFourier.grid_meets_rotRect_subset
#print axioms PlanarFourier.sparse_rotRect_mass
#print axioms PlanarFourier.localizationEta_pos
#print axioms PlanarFourier.localizationBump_integrable
#print axioms PlanarFourier.localizationMass_pos
#print axioms PlanarFourier.localizationSpectrum_nonneg
#print axioms PlanarFourier.localizationSpectrum_zero
#print axioms PlanarFourier.localizationSpectrum_mass
#print axioms PlanarFourier.localizationInverse_large
#print axioms PlanarFourier.inverseShift_apply
#print axioms PlanarFourier.inverseShift_shift
#print axioms PlanarFourier.localizerRaw_measurable
#print axioms PlanarFourier.localizerRaw_bound
#print axioms PlanarFourier.localizerRaw_integrable
#print axioms PlanarFourier.localizer_support
#print axioms PlanarFourier.shift_inner
#print axioms PlanarFourier.localizerRaw_shift
#print axioms PlanarFourier.localizerRaw_inverse_integrand
#print axioms PlanarFourier.localizer_inverse_formula
#print axioms PlanarFourier.localizer_inverse_large
#print axioms PlanarFourier.localizer_inverse_translate
#print axioms PlanarFourier.localizer_energy_frequency
#print axioms PlanarFourier.localizerMass2_nonneg
#print axioms PlanarFourier.localizer_inverse_center_energy
#print axioms PlanarFourier.spectrum_sq_integrable
#print axioms PlanarFourier.spectrum_energy
#print axioms PlanarFourier.lintegral_CS
#print axioms PlanarFourier.ofReal_norm_integral_le
#print axioms PlanarFourier.support_convolution_slice
#print axioms PlanarFourier.overlap_slice_pointwise
#print axioms PlanarFourier.actual_overlap_bilinear
#print axioms PlanarFourier.eroot_mul
#print axioms PlanarFourier.eroot_sq
#print axioms PlanarFourier.eroot_mul_self
#print axioms PlanarFourier.eroot_mono
#print axioms PlanarFourier.eroot_measurable
#print axioms PlanarFourier.ofReal_sq'
#print axioms PlanarFourier.localizer_inverse_joint
#print axioms PlanarFourier.localizedEnergy_measurable
#print axioms PlanarFourier.localizedEnergy_integral
#print axioms PlanarFourier.localPair_restrict_bound
#print axioms PlanarFourier.centered_rectangle_lintegral
#print axioms PlanarFourier.sparse_bilinear_average
