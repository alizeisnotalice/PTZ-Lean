import PlanarFourier.Core
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import PlanarFourier.PhaseBasic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/- Canonical consolidated source component: PlanarFourier.Continuity -/

namespace PlanarFourier
open R210.Actual MeasureTheory Filter Set Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
open Filter
noncomputable section

/-- The nullity of the actual Euclidean circle is used here, including
radius zero. -/
lemma ae_off_circle (r:ℝ) : ∀ᵐ ξ ∂ (volume : Measure E), ‖ξ‖ ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere,dist_zero_right] using
    (Measure.addHaar_sphere (volume : Measure E) (0:E) r)

lemma diskSymbol_eventually (ξ:E) (r:ℝ) (h:‖ξ‖ ≠ r) :
    (fun t:ℝ => diskSymbol t ξ) =ᶠ[𝓝 r] fun _ => diskSymbol r ξ := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · filter_upwards [eventually_gt_nhds hlt] with t ht
    simp [diskSymbol_at, hlt.le, ht.le]
  · filter_upwards [eventually_lt_nhds hgt] with t ht
    simp [diskSymbol_at,not_le_of_gt hgt,not_le_of_gt ht]

/-- Joint continuity of the genuine sharp disk integral in both variables.
The dominating integrable function is a single compactly truncated L²
frequency function, uniform in a neighborhood of the radius. -/
theorem S_jointContinuous (f:ActualL2) : Continuous (fun z:ℝ×E => S f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let G : (ℝ×E) → E → ℂ:=fun z ξ =>
    Complex.exp (↑ (2*Real.pi*inner ℝ ξ z.2)*Complex.I) • (diskSymbol z.1 ξ * FT f ξ)
  have hG (z:ℝ×E) : AEStronglyMeasurable (G z) (volume:Measure E) := by
    exact (show Continuous (fun ξ:E => Complex.exp (↑ (2*Real.pi*inner ℝ ξ z.2)*Complex.I)) from by fun_prop).measurable.aestronglyMeasurable.smul
      (compact_frequency_integrable (diskSymbol z.1) (diskSymbol_compact z.1) f).aestronglyMeasurable
  let B : E → ℝ:=fun ξ=> ‖diskSymbol (z.1+1) ξ*FT f ξ‖
  have hB : Integrable B := (compact_frequency_integrable _ (diskSymbol_compact (z.1+1)) f).norm
  have hDom : ∀ᶠ y : ℝ×E in 𝓝 z, ∀ᵐ ξ ∂ (volume:Measure E), ‖G y ξ‖ ≤ B ξ := by
    have hNear : ∀ᶠ y:ℝ×E in 𝓝 z, y.1 < z.1+1 :=
      (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ×E → ℝ) z).eventually_lt_const (by linarith)
    filter_upwards [hNear] with y hy
    filter_upwards with ξ
    dsimp [G,B]
    rw [norm_mul]
    -- The exponential in the inverse Fourier formula has unit modulus.
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
      Complex.ofReal_im,Complex.I_im,zero_mul,sub_self,Real.exp_zero,one_mul]
    rw [diskSymbol_at,diskSymbol_at]
    by_cases hξ:‖ξ‖ ≤ y.1
    · simp [hξ,hξ.trans hy.le]
    · simp [hξ,norm_nonneg]
  have hCont:∀ᵐ ξ ∂ (volume:Measure E), ContinuousAt (fun y=>G y ξ) z:=by
    filter_upwards [ae_off_circle z.1] with ξ hξ
    have hloc := continuous_fst.continuousAt.eventually (diskSymbol_eventually ξ z.1 hξ)
    apply ContinuousAt.congr
      (f:=fun y:ℝ×E => Complex.exp (↑ (2*Real.pi*inner ℝ ξ y.2)*Complex.I) • (diskSymbol z.1 ξ*FT f ξ))
      (by fun_prop)
    filter_upwards [hloc] with y hy
    change _ = Complex.exp _ • (diskSymbol y.1 ξ * FT f ξ)
    rw [hy]
  have h := continuousAt_of_dominated (Eventually.of_forall hG) hDom hB hCont
  convert h using 1
  funext y
  rw [S_eq_inverse,Real.fourierIntegralInv_eq']

lemma bandInv_eq_S_sub (g:ActualL2){a b:ℝ}(hab:a≤b)(x:E):
    bandInv g a b x=S (FT.symm g) b x-S (FT.symm g) a x:=by
  simp only [S_eq_inverse,bandInv_eq_inverse,FT.apply_symm_apply,Real.fourierIntegralInv_eq']
  simp_rw [bandSymbol_eq_sub_disk hab,sub_mul,smul_sub]
  have hInt (r:ℝ):Integrable (fun ξ:E =>
    Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I) • (diskSymbol r ξ*g ξ)) := by
    have H:=compact_frequency_integrable (diskSymbol r) (diskSymbol_compact r) (FT.symm g)
    rw [FT.apply_symm_apply] at H
    apply H.norm.mono'
    · exact (show Continuous (fun ξ:E=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.aestronglyMeasurable.smul H.aestronglyMeasurable
    · filter_upwards with ξ
      simp [norm_smul,Complex.norm_exp]
  exact integral_sub (hInt b) (hInt a)

lemma S_sub_eq_bandInv (f:ActualL2){a b:ℝ}(hab:a≤b)(x:E):
    S f b x-S f a x=bandInv (FT f) a b x:=by
  rw [bandInv_eq_S_sub _ hab,FT.symm_apply_apply]

lemma P_jointContinuousOn (g:ActualL2):
    ContinuousOn (fun z:ℝ×E=>P g z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) := by
  have H : Continuous (fun z:ℝ×E => S (FT.symm g) (1+z.1) z.2-S (FT.symm g) 1 z.2) :=
    ((S_jointContinuous _).comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).sub
      ((S_continuous _ 1).comp continuous_snd)
  apply H.continuousOn.congr
  intro z hz
  exact bandInv_eq_S_sub g (by have h:z.1≥0:=hz.1;linarith) z.2

lemma S_mem2 (f:ActualL2)(r:ℝ):MemLp (S f r) 2 volume :=
  (Lp.memLp _).ae_eq (S_ae f r).symm
lemma bandInv_mem2 (g:ActualL2)(a b:ℝ):MemLp (bandInv g a b) 2 volume :=
  (Lp.memLp _).ae_eq (bandInv_ae g a b).symm

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.Energy -/


namespace PlanarFourier
open R210.Actual MeasureTheory Filter Set Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
open Filter
noncomputable section

/-- Use extended-real energy; unlike an unrestricted Bochner integral,
this never silently gives zero for a nonintegrable square. -/
def energy {X F:Type*} [MeasurableSpace X] [Norm F] (μ:Measure X)(u:X → F):ℝ≥0∞:=
  ∫⁻ x, ENNReal.ofReal (‖u x‖^2) ∂μ

lemma energy_l2 (f:ActualL2):energy volume f=ENNReal.ofReal (‖f‖^2):=by
  unfold energy
  rw [←ofReal_integral_eq_lintegral_ofReal (l2_energy_integrable f) (Eventually.of_forall fun _ => sq_nonneg _),←l2_energy]

lemma energy_congr {X F:Type*}[MeasurableSpace X][Norm F]{μ:Measure X}{u v:X → F}
    (h:u=ᵐ[μ]v):energy μ u=energy μ v:=by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma bandInv_energy_ennreal (g:ActualL2)(a b:ℝ):
    energy volume (bandInv g a b)=∫⁻ ξ in radialBand a b,ENNReal.ofReal (‖g ξ‖^2) :=by
  rw [energy_congr (bandInv_ae g a b),energy_l2]
  have hInt:=l2_energy_integrable g
  rw [l2_energy]
  have H: ∫ x,‖T (bandSymbol a b) (FT.symm g) x‖^2=
    ∫ ξ in radialBand a b,‖g ξ‖^2:=by
    rw [←bandInv_energy g a b]
    exact integral_congr_ae ((bandInv_ae g a b).symm.fun_comp (fun z:ℂ=>‖z‖^2))
  rw [H,ofReal_integral_eq_lintegral_ofReal hInt.integrableOn (Eventually.of_forall fun _=>sq_nonneg _)]

lemma lintegral_finset_le {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {ι:Type*}[DecidableEq ι](s:Finset ι)(f:ι → X → ℝ≥0∞)(g:X → ℝ≥0∞)
    (hf:∀i∈s,AEMeasurable (f i) μ)(h:∀ᵐ x∂μ,g x≤∑ i∈s,f i x):
    (∫⁻x,g x∂μ) ≤ ∑i∈s,∫⁻x,f i x∂μ:=by
  exact (lintegral_mono_ae h).trans_eq (lintegral_finset_sum' _ hf)

/-- A direct Tonelli/Borel-Cantelli proof of pointwise vanishing from a
summable quadratic energy budget. Works on every measure, not only
finite measure sets or compact continuous paths. -/
theorem ae_tendsto_zero_of_energy_budget {X F:Type*}[MeasurableSpace X]
    [NormedAddCommGroup F]{μ:Measure X}(u:ℕ → X → F)
    (hMeas:∀n,AEStronglyMeasurable (u n) μ)
    (hBudget:∑'n,energy μ (u n) ≠ ∞):
    ∀ᵐ x∂μ,Tendsto (fun n=>u n x) atTop (𝓝 0):=by
  let G : ℕ → X → ℝ≥0∞:=fun n x=>ENNReal.ofReal (‖u n x‖^2)
  have hG:∀n,AEMeasurable (G n) μ:=fun n=>((hMeas n).norm.aemeasurable.pow_const _).ennreal_ofReal
  have hI:(∫⁻x,∑'n,G n x∂μ)≠∞:=by
    rw [lintegral_tsum hG]
    exact hBudget
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hG) hI] with x hx
  have h0:=ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hR: Tendsto (fun n=>‖u n x‖^2) atTop (𝓝 0):=by
    simpa only [Function.comp_def,G,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have hN: Tendsto (fun n=>‖u n x‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hR
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hN

/-- Actual Plancherel shell error, with one cutoff at every dyadic scale.
No countable orthogonality over an abstract spectrum is assumed. -/
theorem shell_error_energy (f:ActualL2)(m:ℕ → Symbol)
    (hSupport:∀j ξ, ξ ∉ radialBand ((2:ℝ)^j) ((2:ℝ)^(j+1)) → m j ξ=0)
    (hBound:∀j ξ,‖m j ξ‖≤1):
    ∑'j,energy volume (T (m j) f) ≤ ENNReal.ofReal (‖f‖^2):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let m' : s → Symbol:=fun i=>m i.1
  have hM:∀ξ,∑ i:s,‖m' i ξ‖^2≤1:=by
    intro ξ
    by_cases h:∃ i:s, ξ∈radialBand ((2:ℝ)^(i.1:ℕ)) ((2:ℝ)^((i.1:ℕ)+1))
    · obtain ⟨i,hi⟩:=h
      have hOther:∀ k:s,k≠i → m' k ξ=0:=by
        intro k hk
        apply hSupport
        intro hki
        have hne:(k.1:ℕ)≠i.1:=fun hh=>hk (Subtype.ext hh)
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · have hp:(2:ℝ)^((k.1:ℕ)+1) ≤ (2:ℝ)^(i.1:ℕ):=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact (not_lt_of_ge (hki.2.trans hp)) hi.1
        · have hp:(2:ℝ)^((i.1:ℕ)+1) ≤ (2:ℝ)^(k.1:ℕ):=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact (not_lt_of_ge (hi.2.trans hp)) hki.1
      rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz:∑ k∈Finset.univ.erase i,‖m' k ξ‖^2=0:=by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hOther _ (Finset.ne_of_mem_erase hk)]
        simp
      rw [hz,add_zero]
      nlinarith [hBound i.1 ξ,norm_nonneg (m' i ξ)]
    · push_neg at h
      simp [m',hSupport _ _ (h _)]
  have h0:=frequency_energy_bound m' hM f
  simp only [one_mul,m'] at h0
  rw [←Finset.sum_attach s] 
  simp only [energy_l2]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun (i:s) _=>sq_nonneg ‖T (m i.1) f‖)]
  exact ENNReal.ofReal_le_ofReal h0

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.EuclideanChart -/





namespace PlanarFourier
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
open Filter
noncomputable section

/-- Actual Lebesgue product coordinates, with no normalization constant. -/
def planeChart : E ≃ᵐ ℝ×ℝ:=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ×ℝ)

lemma planeChart_preserving : MeasurePreserving planeChart (volume:Measure E) volume:=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

lemma planeChart_apply (x:E):planeChart x=(x 0,x 1):=rfl
lemma planeChart_inv_zero (η s:ℝ):planeChart.symm (η,s) 0=η:=rfl
lemma planeChart_inv_one (η s:ℝ):planeChart.symm (η,s) 1=s:=rfl

lemma plane_inner_pair (x y:ℝ×ℝ):
    inner ℝ (planeChart.symm x) (planeChart.symm y)=x.1*y.1+x.2*y.2:=by
  rcases x with ⟨x0,x1⟩
  rcases y with ⟨y0,y1⟩
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [planeChart_inv_zero,planeChart_inv_one,mul_comm]

lemma plane_norm_pair (x:ℝ×ℝ):‖planeChart.symm x‖^2=x.1^2+x.2^2:=by
  rw [←real_inner_self_eq_norm_sq,plane_inner_pair]
  ring

lemma plane_coord_le_norm (x:E)(i:Fin 2):|x i|≤‖x‖:=by
  have H:=plane_norm_pair (planeChart x)
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at H
  change ‖x‖^2=(x 0)^2+(x 1)^2 at H
  fin_cases i
  · change |x 0|≤‖x‖
    nlinarith [norm_nonneg x,abs_nonneg (x 0),sq_abs (x 0),sq_nonneg (x 1)]
  · change |x 1|≤‖x‖
    nlinarith [norm_nonneg x,abs_nonneg (x 1),sq_abs (x 1),sq_nonneg (x 0)]

def lineChart : R493.DVec 1 ≃ᵐ ℝ:=
  (EuclideanSpace.measurableEquiv (Fin 1)).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma lineChart_preserving : MeasurePreserving lineChart (volume:Measure (R493.DVec 1)) volume:=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 1))

lemma lineChart_apply (x:R493.DVec 1):lineChart x=x 0:=rfl

lemma line_inner (x y:R493.DVec 1):
    inner ℝ x y=(lineChart x)*(lineChart y):=by
  rw [PiLp.inner_apply,Fin.sum_univ_one]
  simp [lineChart_apply,mul_comm]


lemma lineInverse_chart (h:ℝ → ℂ)(x:R493.DVec 1):
    lineInverse h (lineChart x)=𝓕⁻ (h∘lineChart) x:=by
  rw [Real.fourierIntegralInv_eq',lineInverse,←lineChart_preserving.integral_comp' (fun s=>cis2pi (s*lineChart x)*h s)]
  congr 1
  funext y
  rw [line_inner,smul_eq_mul]
  rfl

lemma euclidean_l2_energy {d:ℕ}(f:R493.ActualL2 d):
    ‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2
    rw [←Complex.ofReal_pow,Complex.ofReal_re]

/-- Exact one-dimensional Plancherel for the actual inverse integrals,
proved through the already verified Euclidean frequency transform. -/
theorem lineInverse_energy {h:ℝ → ℂ}(hi:Integrable h)(h2:MemLp h 2 volume):
    energy volume (lineInverse h)=energy volume h:=by
  let H:=h∘lineChart
  have H1:Integrable H:=(lineChart_preserving.integrable_comp hi.aestronglyMeasurable).mpr hi
  have H2:MemLp H 2 volume:=h2.comp_measurePreserving lineChart_preserving
  have hAE:=R493.fupInverse_ae H1 H2
  have hIn: energy (volume:Measure (R493.DVec 1)) (𝓕⁻ H)=
      energy (volume:Measure (R493.DVec 1)) H:=by
    let U:=(R493.actualFourierL2 1).symm (H2.toLp H)
    have hU: energy (volume:Measure (R493.DVec 1)) U=ENNReal.ofReal (‖U‖^2):=by
      unfold energy
      have hInt: Integrable (fun x=>‖U x‖^2):=(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).1 (Lp.memLp U)
      rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>sq_nonneg _),←euclidean_l2_energy]
    rw [energy_congr hAE,hU]
    rw [(R493.actualFourierL2 1).symm.norm_map,euclidean_l2_energy]
    unfold energy
    rw [←ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm H2.aestronglyMeasurable).1 H2) (Eventually.of_forall fun _=>sq_nonneg _)]
    congr 1
    exact integral_congr_ae (H2.coeFn_toLp.fun_comp (fun z:ℂ=>‖z‖^2))
  have hl : energy (volume:Measure (R493.DVec 1)) (𝓕⁻ H)=energy volume (lineInverse h):=by
    have he:(𝓕⁻ H)=lineInverse h∘lineChart:=funext fun x=>(lineInverse_chart h x).symm
    rw [he]
    unfold energy
    exact lineChart_preserving.lintegral_comp_emb lineChart.measurableEmbedding
      (fun t:ℝ=>ENNReal.ofReal (‖lineInverse h t‖^2))
  have hr : energy (volume:Measure (R493.DVec 1)) H=energy volume h:=by
    unfold H energy
    exact lineChart_preserving.lintegral_comp_emb lineChart.measurableEmbedding
      (fun t:ℝ=>ENNReal.ofReal (‖h t‖^2))
  rw [hl,hr] at hIn
  exact hIn

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.Grid -/

namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric Function
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
open Function
noncomputable section

def meshStep (j:ℕ):ℝ:=((2:ℝ)^j)⁻¹
def gridSide (j:ℕ):ℝ:=Real.sqrt ((2:ℝ)^j)
def mesh (j k:ℕ):ℝ:=(k:ℝ)*meshStep j

lemma meshStep_pos (j:ℕ):0 < meshStep j:=by unfold meshStep;positivity
lemma gridSide_pos (j:ℕ):0<gridSide j:=by unfold gridSide;positivity
lemma side_square (j:ℕ):(gridSide j)^2=(2:ℝ)^j:=Real.sq_sqrt (by positivity)

def gridLabel (j:ℕ)(x:E):ℤ×ℤ:=
  (⌊x 0/gridSide j⌋,⌊x 1/gridSide j⌋)

def squareInterval (j:ℕ)(k:ℤ):Set ℝ:=
  Ico ((k:ℝ)*gridSide j) (((k:ℝ)+1)*gridSide j)

def gridSquare (j:ℕ)(q:ℤ×ℤ):Set E:=
  planeChart ⁻¹' (squareInterval j q.1 ×ˢ squareInterval j q.2)

lemma gridSquare_measurable (j:ℕ)(q:ℤ×ℤ):MeasurableSet (gridSquare j q):=
  planeChart.measurable (measurableSet_Ico.prod measurableSet_Ico)

lemma gridSquare_label (j:ℕ)(q:ℤ×ℤ)(x:E):
    x∈gridSquare j q ↔ gridLabel j x=q:=by
  rcases q with ⟨q0,q1⟩
  rw [gridSquare,mem_preimage,planeChart_apply,mem_prod]
  unfold squareInterval gridLabel
  simp only [mem_Ico,Prod.mk.injEq]
  have hL:=gridSide_pos j
  constructor
  · rintro ⟨h0,h1⟩
    exact ⟨Int.floor_eq_iff.mpr ⟨ (le_div_iff₀ hL).mpr h0.1,(div_lt_iff₀ hL).mpr h0.2⟩,
      Int.floor_eq_iff.mpr ⟨ (le_div_iff₀ hL).mpr h1.1,(div_lt_iff₀ hL).mpr h1.2⟩⟩
  · rintro ⟨h0,h1⟩
    exact ⟨⟨ (le_div_iff₀ hL).mp (Int.floor_eq_iff.mp h0).1,(div_lt_iff₀ hL).mp (Int.floor_eq_iff.mp h0).2⟩,
      ⟨ (le_div_iff₀ hL).mp (Int.floor_eq_iff.mp h1).1,(div_lt_iff₀ hL).mp (Int.floor_eq_iff.mp h1).2⟩⟩

lemma gridLabel_measurable (j:ℕ):Measurable (gridLabel j):=by
  apply measurable_to_countable'
  intro q
  change MeasurableSet (gridLabel j ⁻¹' {q})
  convert gridSquare_measurable j q using 1
  ext x
  exact (gridSquare_label j q x).symm

lemma gridSquare_volume (j:ℕ)(q:ℤ×ℤ):
    volume (gridSquare j q)=ENNReal.ofReal ((gridSide j)^2):=by
  unfold gridSquare squareInterval
  rw [←Measure.map_apply planeChart.measurable (measurableSet_Ico.prod measurableSet_Ico),
    planeChart_preserving.map_eq]
  change ((volume:Measure ℝ).prod (volume:Measure ℝ))
    (Ico ((q.1:ℝ)*gridSide j) (((q.1:ℝ)+1)*gridSide j) ×ˢ
      Ico ((q.2:ℝ)*gridSide j) (((q.2:ℝ)+1)*gridSide j))=_
  rw [Measure.prod_prod]
  simp_rw [Real.volume_Ico,show ∀k:ℤ,((k:ℝ)+1)*gridSide j-(k:ℝ)*gridSide j=gridSide j from fun _=>by ring]
  rw [←ENNReal.ofReal_mul (gridSide_pos j).le,pow_two]

lemma gridSquare_pairwise (j:ℕ):Pairwise (Disjoint on gridSquare j):=by
  intro q p hp
  apply Set.disjoint_left.mpr
  intro x hq hp'
  exact hp ((gridSquare_label j q x).mp hq |>.symm.trans ((gridSquare_label j p x).mp hp'))

lemma gridSquare_cover (j:ℕ):⋃ q,gridSquare j q=Set.univ:=by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨gridLabel j x,(gridSquare_label j _ _).mpr rfl⟩

def meshIndex (j:ℕ):Finset ℕ:=Finset.range (2^j+1)

/-- Genuine finite local list maximal square. Empty list has value zero.
The norm squared is kept in ENNReal to preserve integrability checks. -/
def localListEnergy (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ) → Finset ℕ)(x:E):ℝ≥0∞:=
  (L (gridLabel j x)).sup (fun k=>ENNReal.ofReal (‖P g (mesh j k) x‖^2))

def globalMeshEnergy (g:ActualL2)(j:ℕ)(x:E):ℝ≥0∞:=
  (meshIndex j).sup (fun k=>ENNReal.ofReal (‖P g (mesh j k) x‖^2))

lemma localListEnergy_measurable (g:ActualL2)(j:ℕ)(L:(ℤ×ℤ) → Finset ℕ):
    Measurable (localListEnergy g j L):=by
  have H (q:ℤ×ℤ):Measurable (fun x:E=>(L q).sup (fun k=>ENNReal.ofReal (‖P g (mesh j k) x‖^2))):=by
    classical
    induction L q using Finset.induction_on with
    | empty=>simp
    | @insert k s hk ih=>
      simp only [Finset.sup_insert]
      exact ((P_continuous g (mesh j k)).measurable.norm.pow_const 2).ennreal_ofReal.sup ih
  have hEq:localListEnergy g j L=fun x=>⨆q:(ℤ×ℤ),
      (gridSquare j q).indicator (fun y=>(L q).sup (fun k=>ENNReal.ofReal (‖P g (mesh j k) y‖^2))) x:=by
    funext x
    apply le_antisymm
    · have H:=le_iSup (fun q:(ℤ×ℤ)=>(gridSquare j q).indicator (fun y=>(L q).sup (fun k=>ENNReal.ofReal (‖P g (mesh j k) y‖^2))) x) (gridLabel j x)
      rwa [indicator_of_mem ((gridSquare_label j _ _).mpr rfl)] at H
    · apply iSup_le;intro q
      by_cases hq:x∈gridSquare j q
      · rw [indicator_of_mem hq,localListEnergy,(gridSquare_label j q x).mp hq]
      · simp [hq]
  rw [hEq]
  exact Measurable.iSup (fun q=>(H q).indicator (gridSquare_measurable j q))

/-- Literal strengthened annular maximal theorem, squared equivalent
form (1) of public v1. -/
def ManuscriptThm11 : Prop:=
  ∀ ε:ℝ,0<ε → ∃ C:ℝ,0<C∧∀ J:ℕ,1≤J → ∀ g:ActualL2,AnnularInput g→
    (∫⁻x,globalMeshEnergy g J x)≤ENNReal.ofReal (C^2*((1:ℝ)+J)^(1+2*ε))*energy volume g

/-- Literal Proposition 2.1, independent local lists for all cells, not one
shared list per scale. -/
def ManuscriptProp21 : Prop:=
  ∀ σ:ℝ,0<σ → ∃ C:ℝ,0<C∧∀ j K:ℕ,1≤j → 1≤K → ∀g:ActualL2,AnnularInput g→
    ∀ L:(ℤ×ℤ) → Finset ℕ,(∀q,L q⊆meshIndex j ∧ (L q).card≤K)→
      (∫⁻x,localListEnergy g j L x)≤ENNReal.ofReal (C^2*(K:ℝ)^(2*σ))*energy volume g

/-- Actual Proposition 3.1: uniform density bound on every half-open
physical square, and an actual thin-annulus Fourier-support hypothesis. -/
def ManuscriptProp31 : Prop:=
  ∃ C:ℝ,0<C∧∀j:ℕ,1≤j → ∀δ:ℝ,0<δ → δ≤1 → ∀ B:Set E,MeasurableSet B→
    (∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))→
    ∀U:ActualL2,∀R:ℝ,1≤R → R+meshStep j≤2→
    (∀ᵐ ξ∂ (volume:Measure E),ξ ∉ radialBand R (R+meshStep j) → FT U ξ=0)→
    (∫⁻x in B,ENNReal.ofReal (‖U x‖^2))≤
      ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt δ)*energy volume U

end
end PlanarFourier
