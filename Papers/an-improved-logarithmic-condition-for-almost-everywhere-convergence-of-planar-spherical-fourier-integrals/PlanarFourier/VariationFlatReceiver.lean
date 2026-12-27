import PlanarFourier.VariationSectorFrame
import Mathlib.MeasureTheory.Integral.Prod
import R493.FourierCore
import PlanarFourier.PhaseBasic

set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

/- Exact recovered source body: PlanarFourier.VariationPartialInverse -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section

def sectorData (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(ξ:E):ℂ:=
  (annulus∩sector j k).indicator g ξ

lemma sectorData_measurable (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):Measurable (sectorData j k g):=
  (Lp.stronglyMeasurable g).measurable.indicator ((radialBand_measurable _ _).inter (sector_measurable _ _))

lemma sectorData_ae {j:ℕ}{k:Fin (sectorCount j)}{g:ActualL2}(hg:sectorSupported j k g):
    sectorData j k g=ᵐ[volume]g:=by
  filter_upwards [hg] with ξ hξ
  by_cases h:ξ∈annulus∩sector j k
  · exact indicator_of_mem h _
  · rw [sectorData,indicator_of_not_mem h,hξ h]

lemma sectorData_integrable (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    Integrable (sectorData j k g) volume:=by
  let m:=indicatorSymbol (annulus∩sector j k) ((radialBand_measurable _ _).inter (sector_measurable _ _))
  have hm:CompactFrequency m:=by
    refine ⟨2,fun ξ hξ=>?_⟩
    rw [←disk_eq_closedBall] at hξ
    have hn:ξ∉annulus∩sector j k:=fun h=>hξ h.1.2
    simp [m,indicatorSymbol_apply,hn]
  have h:=compact_frequency_integrable m hm (FT.symm g)
  rw [FT.apply_symm_apply] at h
  refine h.congr ?_
  exact ae_of_all _ (fun ξ=>by by_cases hh:ξ∈annulus∩sector j k<;>simp [m,sectorData,indicatorSymbol_apply,hh])

def chartSectorData (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(p:ℝ×ℝ):ℂ:=
  sectorData j k g ((sectorProduct (centerAngle j k)).symm p)

lemma chartSectorData_measurable (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    Measurable (chartSectorData j k g):=
  (sectorData_measurable j k g).comp (sectorProduct (centerAngle j k)).symm.measurable

lemma chartSectorData_integrable (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    Integrable (chartSectorData j k g) (volume.prod volume):=by
  have h:MeasurePreserving (sectorProduct (centerAngle j k)).symm (volume:Measure (ℝ×ℝ)) volume:=
    (sectorProduct_preserving (centerAngle j k)).symm
  exact (h.integrable_comp (sectorData_measurable j k g).aestronglyMeasurable).2 (sectorData_integrable j k g)

lemma chartSectorData_memLp (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    MemLp (chartSectorData j k g) 2 (volume.prod volume):=by
  have h:MeasurePreserving (sectorProduct (centerAngle j k)).symm (volume:Measure (ℝ×ℝ)) volume:=
    (sectorProduct_preserving (centerAngle j k)).symm
  exact ((Lp.memLp g).indicator ((radialBand_measurable _ _).inter (sector_measurable _ _))).comp_measurePreserving h

lemma chartSectorData_zero_of_s_outside (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)
    (η s:ℝ)(hs:|s| > 2):chartSectorData j k g (η,s)=0:=by
  unfold chartSectorData sectorData
  apply indicator_of_not_mem
  intro h
  have hnorm:= (sectorProduct_inverse_coord_bound (centerAngle j k) (η,s)).2
  exact (not_lt_of_ge (hnorm.trans h.1.2)) hs

lemma chartSectorData_energy {j:ℕ}{k:Fin (sectorCount j)}{g:ActualL2}(hg:sectorSupported j k g):
    energy (volume.prod volume) (chartSectorData j k g)=energy volume g:=by
  have h:MeasurePreserving (sectorProduct (centerAngle j k)).symm (volume:Measure (ℝ×ℝ)) volume:=
    (sectorProduct_preserving (centerAngle j k)).symm
  unfold energy chartSectorData
  rw [←Measure.volume_eq_prod ℝ ℝ]
  rw [h.lintegral_comp_emb (sectorProduct (centerAngle j k)).symm.measurableEmbedding (fun ξ=>ENNReal.ofReal (‖sectorData j k g ξ‖^2))]
  apply lintegral_congr_ae
  filter_upwards [sectorData_ae hg] with ξ hξ
  rw [hξ]

/-- Actual inverse Fourier in the first coordinate only. -/
def partialLineInverse (h:ℝ×ℝ→ℂ)(p:ℝ×ℝ):ℂ:=
  ∫ η,cis2pi (η*p.1)*h (η,p.2)

lemma partialLineInverse_measurable {h:ℝ×ℝ→ℂ}(hm:Measurable h):
    Measurable (partialLineInverse h):=by
  let F:(ℝ×ℝ)×ℝ→ℂ:=fun p=>cis2pi (p.2*p.1.1)*h (p.2,p.1.2)
  have hF:StronglyMeasurable F:=((show Continuous (fun p:(ℝ×ℝ)×ℝ=>cis2pi (p.2*p.1.1)) by unfold cis2pi;fun_prop).measurable.mul
    (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
  exact (hF.integral_prod_right' (ν:=volume)).measurable

/-- Exact partial Fourier Plancherel on genuine product Lebesgue
measure. The slices are actual integrable L² functions a.e.; no
formal tensor-product surrogate or abstract spectral premise. -/
theorem actual_partial_line_energy {h:ℝ×ℝ→ℂ}(hm:Measurable h)
    (h1:Integrable h (volume.prod volume))(h2:MemLp h 2 (volume.prod volume)):
    energy (volume.prod volume) (partialLineInverse h)=energy (volume.prod volume) h:=by
  have hs2:Integrable (fun p=>‖h p‖^2) (volume.prod volume):=
    (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have hSlice:∀ᵐ s∂(volume:Measure ℝ),energy volume (fun y=>partialLineInverse h (y,s))=
      energy volume (fun η=>h (η,s)):=by
    filter_upwards [h1.prod_left_ae,hs2.prod_left_ae] with s hsi hsq
    have hsMeas:Measurable (fun η:ℝ=>h (η,s)):=hm.comp (measurable_id.prodMk measurable_const)
    have hsl2:MemLp (fun η:ℝ=>h (η,s)) 2 volume:=(memLp_two_iff_integrable_sq_norm hsMeas.aestronglyMeasurable).2 hsq
    change energy volume (lineInverse (fun η:ℝ=>h (η,s)))=energy volume (fun η:ℝ=>h (η,s))
    exact lineInverse_energy hsi hsl2
  have hG:=partialLineInverse_measurable hm
  unfold energy
  rw [lintegral_prod_symm _ ((hG.norm.pow_const 2).ennreal_ofReal).aemeasurable,
    lintegral_prod_symm _ ((hm.norm.pow_const 2).ennreal_ofReal).aemeasurable]
  exact lintegral_congr_ae hSlice

lemma partialLineInverse_zero_of_s_outside (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)
    (y s:ℝ)(hs:|s| > 2):partialLineInverse (chartSectorData j k g) (y,s)=0:=by
  unfold partialLineInverse
  simp only [chartSectorData_zero_of_s_outside j k g _ s hs,mul_zero,integral_zero]

lemma partialLineInverse_slice_l2 (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    ∀ᵐ y∂(volume:Measure ℝ),MemLp (fun s:ℝ=>partialLineInverse (chartSectorData j k g) (y,s)) 2 volume:=by
  let h:=chartSectorData j k g
  let G:=partialLineInverse h
  have hmeas:=partialLineInverse_measurable (chartSectorData_measurable j k g)
  have hE:=actual_partial_line_energy (chartSectorData_measurable j k g)
    (chartSectorData_integrable j k g) (chartSectorData_memLp j k g)
  have hEfin:energy (volume.prod volume) h≠∞:=by
    unfold energy
    rw [←ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (chartSectorData_memLp j k g).aestronglyMeasurable).1 (chartSectorData_memLp j k g))
      (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  have hGfin:MemLp G 2 (volume.prod volume):=by
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
    refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hGtop: energy (volume.prod volume) G≠∞:=by
      rw [show energy (volume.prod volume) G=energy (volume.prod volume) h from hE]
      exact hEfin
    have hpoint (p:ℝ×ℝ): ‖(‖G p‖^2:ℝ)‖ₑ=ENNReal.ofReal (‖G p‖^2):=
      Real.enorm_eq_ofReal (sq_nonneg _)
    change (∫⁻ p,‖(‖G p‖^2:ℝ)‖ₑ ∂(volume.prod volume))<∞
    simp_rw [hpoint]
    exact lt_top_iff_ne_top.mpr hGtop
  have hInt:(Integrable (fun p=>‖G p‖^2) (volume.prod volume)):=
    (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).1 hGfin
  filter_upwards [hInt.prod_right_ae] with y hy
  have hslice:Measurable (fun s:ℝ=>G (y,s)):=hmeas.comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq_norm hslice.aestronglyMeasurable).2 hy

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationRealSchwartzDense -/
namespace PlanarFourier
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical SchwartzMap Topology FourierTransform
noncomputable section
def realSchwartzOfCompact (f : (ℝ→ℂ))
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : ℝ → ℝ := fun x => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g :=
      (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x = 0 :=
        Function.notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
      simp [hzero]



/-- True Schwartz approximation in L²: compact-support regularity followed by
smooth uniform approximation and a compactly supported cutoff. -/
theorem lineSchwartz_dense :
    DenseRange (fun f : 𝓢(ℝ, ℂ) => f.toLp 2 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : ℝ) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : ℝ) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : ℝ) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/2:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : ℝ) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : (ℝ→ℂ) := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := realSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : (ℝ→ℂ)) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:ℝ) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 2 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 2 volume ≤ eLpNorm (K.indicator (fun _ => η)) 2 volume :=
        eLpNorm_mono hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 2 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [SchwartzMap.toLp, Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 2 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 2 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 2 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt



end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationLineReceiver -/
namespace PlanarFourier
open Set MeasureTheory Filter Complex Metric
open scoped ENNReal Classical FourierTransform SchwartzMap Topology BigOperators
noncomputable section

abbrev LineL2 := Lp ℂ 2 (volume:Measure ℝ)

lemma lineL2_norm_sq_integral (f:LineL2):‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2
    rw [←Complex.ofReal_pow,Complex.ofReal_re]


lemma lineL2_energy (f:LineL2):PlanarFourier.energy volume f=ENNReal.ofReal (‖f‖^2):=by
  unfold PlanarFourier.energy
  have hInt:Integrable (fun x=>‖f x‖^2):=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>sq_nonneg _)),←lineL2_norm_sq_integral]


def lineWindowFn (a v t:ℝ)(s:ℝ):ℂ:= (Ioc a v).indicator (fun s=>star (cis2pi (s*t))) s

lemma lineWindow_memLp (a v t:ℝ):MemLp (lineWindowFn a v t) 2 volume:=by
  unfold lineWindowFn
  rw [memLp_indicator_iff_restrict measurableSet_Ioc]
  letI : IsFiniteMeasure ((volume:Measure ℝ).restrict (Ioc a v)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  apply (memLp_const (1:ℝ)).mono'
  · exact (continuous_star.comp (by unfold cis2pi;fun_prop)).aestronglyMeasurable
  · filter_upwards with s
    simp [Complex.norm_conj,cis2pi_norm]

def lineWindow (a v t:ℝ):LineL2:=(lineWindow_memLp a v t).toLp _

def lineTruncated (h:LineL2)(a v t:ℝ):ℂ:=inner ℂ (lineWindow a v t) h

lemma lineTruncated_integral (h:LineL2)(a v t:ℝ):
    lineTruncated h a v t=∫ s in Ioc a v,cis2pi (s*t)*h s:=by
  unfold lineTruncated
  rw [L2.inner_def,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (lineWindow_memLp a v t)] with s hs
  change inner ℂ (lineWindow a v t s) (h s)=_
  unfold lineWindow
  rw [hs]
  by_cases hm:s∈Ioc a v
  · simp [lineWindowFn,hm,RCLike.inner_apply',mul_comm]
  · simp [lineWindowFn,hm]

lemma lineTruncated_tendsto {h:LineL2}{H:ℕ→LineL2}(hH:Tendsto H atTop (𝓝 h))(a v t:ℝ):
    Tendsto (fun j=>lineTruncated (H j) a v t) atTop (𝓝 (lineTruncated h a v t)):=
  (continuous_const.inner continuous_id).continuousAt.tendsto.comp hH

lemma lineTruncated_schwartz (s:𝓢(ℝ,ℂ))(a v t:ℝ)(hav:a≤v):
    lineTruncated (s.toLp 2 volume) a v t=flatIntegral s v t-flatIntegral s a t:=by
  rw [lineTruncated_integral]
  have he : (fun u=>cis2pi (u*t)*s.toLp 2 volume u)=ᵐ[volume] (fun u=>cis2pi (u*t)*s u):=by
    filter_upwards [SchwartzMap.coeFn_toLp s 2 volume] with x hx;rw [hx]
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  let F(u:ℝ):ℂ:=cis2pi (u*t)*s u
  have hFi:Integrable F:=by
    apply s.integrable.norm.mono' (by unfold F cis2pi;fun_prop)
    filter_upwards with x
    simp [F,norm_mul,cis2pi_norm]
  have hdis:Disjoint (Iic a) (Ioc a v):=by apply Set.disjoint_left.mpr;intro x hx hy;exact (not_le_of_gt hy.1) hx
  have hUnion:Iic a∪Ioc a v=Iic v:=by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · rintro (hx|hx)
      · exact hx.trans hav
      · exact hx.2
    · intro hx
      rcases le_or_gt x a with hh|hh
      · exact Or.inl hh
      · exact Or.inr ⟨hh,hx⟩
  have hAdd:=setIntegral_union hdis measurableSet_Ioc hFi.integrableOn hFi.integrableOn
  rw [hUnion] at hAdd
  unfold flatIntegral F at *
  rw [hAdd]
  abel

/-- Pointwise continuity under the true finite sequence of complex
values, including all list lengths and empty paths. -/
lemma initialJumpMass_tendsto {α:Type*}(r:ℝ)(hr:0<r)
    {F:ℕ→α→ℂ}{G:α→ℂ}(h:∀ u,Tendsto (fun n=>F n u) atTop (𝓝 (G u)))(l:List α):
    Tendsto (fun n=>initialJumpMass r (F n) l) atTop (𝓝 (initialJumpMass r G l)):=by
  have hJ (l:List α):Tendsto (fun n=>jumpMass r (F n) l) atTop (𝓝 (jumpMass r G l)):=by
    induction l using listTwoStepInduction with
    | empty=>exact tendsto_const_nhds
    | singleton u=>exact tendsto_const_nhds
    | cons_cons u v rest ih₁ ih₂=>
      simp only [jumpMass]
      have ht:=((h v).sub (h u)).norm.rpow_const (p:=r) (Or.inr hr.le)
      exact (ENNReal.tendsto_ofReal ht).add ih₂
  cases l with
  | nil=>exact tendsto_const_nhds
  | cons u rest=>
    simp only [initialJumpMass]
    have ht:=(h u).norm.rpow_const (p:=r) (Or.inr hr.le)
    exact (ENNReal.tendsto_ofReal ht).add (hJ _)

lemma finiteVariation0_liminf (D:Finset ℝ){r:ℝ}(hr:2<r)
    {F:ℕ→ℝ→ℂ}{G:ℝ→ℂ}(h:∀ v,Tendsto (fun n=>F n v) atTop (𝓝 (G v))):
    finiteVariation0Sq D r G≤liminf (fun n=>finiteVariation0Sq D r (F n)) atTop:=by
  unfold finiteVariation0Sq
  apply iSup_le
  intro l
  have ht:=initialJumpMass_tendsto r (by linarith) (fun (u:{v:ℝ//v∈D})=>h u.1) l.1
  have ht':Tendsto (fun n=>(initialJumpMass r (fun (u:{v:ℝ//v∈D})=>F n u.1) l.1)^(2/r)) atTop
      (𝓝 ((initialJumpMass r (fun (u:{v:ℝ//v∈D})=>G u.1) l.1)^(2/r))):=
    (ENNReal.continuous_rpow_const (y:=2/r)).continuousAt.tendsto.comp ht
  rw [←ht'.liminf_eq]
  exact liminf_le_liminf (f:=atTop) (Eventually.of_forall fun n=>le_iSup (fun l:OrderedSubsequence D=>(initialJumpMass r (fun u=>F n u.1) l.1)^(2/r)) l)

/-- Literal finite-path variational Carleson consequence for every
actual real-line L² input, based at a finite lower cutoff. This does
not assume the initial-jump theorem; it derives it from the precise
Schwartz OST variation input by subtraction, approximation, Fatou. -/
theorem actual_line_initial_variation_of_OST (hOST:VariationCarlesonInput):
    ∀ r>2,∃ C>0,∀ h:LineL2,∀ a:ℝ,∀ D:Finset ℝ,(∀ v∈D,a<v)→
      (∫⁻ t,finiteVariation0Sq D r (fun v=>lineTruncated h a v t))≤
        ENNReal.ofReal (C^2)*energy volume h:=by
  intro r hr
  obtain ⟨C,hC,hO⟩:=hOST r hr
  refine ⟨C,hC,fun h a D ha=>?_⟩
  have hd:=Metric.denseRange_iff.mp lineSchwartz_dense
  choose s hs using fun j:ℕ=>hd h (1/((j:ℝ)+1)) (by positivity)
  have hlim:Tendsto (fun j=> (s j).toLp 2 volume) atTop (𝓝 h):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h0:Tendsto (fun j:ℕ=>1/((j:ℝ)+1)) atTop (𝓝 0):=by
      simpa [one_div] using tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
    exact squeeze_zero (fun _=>dist_nonneg) (fun j=>(by simpa [dist_comm] using (hs j).le)) h0
  let F (j:ℕ)(v t:ℝ):ℂ:=flatIntegral (s j) v t-flatIntegral (s j) a t
  have hFlat (j:ℕ)(v:ℝ):Measurable (flatIntegral (s j) v):=by
    let H:ℝ×ℝ→ℂ:=fun p=>cis2pi (p.1*p.2)*s j p.1
    have hH:Continuous H:=by unfold H cis2pi;fun_prop
    exact (hH.stronglyMeasurable.integral_prod_left' (μ:=(volume:Measure ℝ).restrict (Iic v))).measurable
  have hF (j:ℕ)(v:ℝ):Measurable (F j v):=(hFlat j v).sub (hFlat j a)
  have hv (j:ℕ):Measurable (fun t=>finiteVariation0Sq D r (fun v=>F j v t)):=
    finiteVariation0Sq_measurable D r (F j) (hF j)
  have hbound (j:ℕ):
      (∫⁻ t,finiteVariation0Sq D r (fun v=>F j v t))≤ENNReal.ofReal (C^2)*energy volume (s j):=by
    refine (lintegral_mono fun t=>initialVariation_le_prepended D r a (fun v=>flatIntegral (s j) v t) ha).trans (hO _ _)
  -- Coordinatewise convergence is enough on D, which is finite.
  have hp (v:ℝ)(hv:v∈D)(t:ℝ):Tendsto (fun j=>F j v t) atTop (𝓝 (lineTruncated h a v t)):=by
    have ht:=lineTruncated_tendsto hlim a v t
    simpa only [F,lineTruncated_schwartz _ _ _ _ (ha v hv).le] using ht
  let G (v t:ℝ):ℂ:=if v∈D then lineTruncated h a v t else 0
  let F' (j:ℕ)(v t:ℝ):ℂ:=if v∈D then F j v t else 0
  have hEq (j:ℕ)(t:ℝ):finiteVariation0Sq D r (fun v=>F' j v t)=finiteVariation0Sq D r (fun v=>F j v t):=by
    unfold finiteVariation0Sq F'
    simp_rw [show ∀ u:{v:ℝ//v∈D}, (if u.1∈D then F j u.1 t else 0)=F j u.1 t from fun u=>if_pos u.2]
  have hEq' (t:ℝ):finiteVariation0Sq D r (fun v=>G v t)=finiteVariation0Sq D r (fun v=>lineTruncated h a v t):=by
    unfold finiteVariation0Sq G
    simp_rw [show ∀ u:{v:ℝ//v∈D},(if u.1∈D then lineTruncated h a u.1 t else 0)=lineTruncated h a u.1 t from fun u=>if_pos u.2]
  have hl (t:ℝ):finiteVariation0Sq D r (fun v=>lineTruncated h a v t)≤
      liminf (fun j=>finiteVariation0Sq D r (fun v=>F j v t)) atTop:=by
    rw [←hEq']
    have hh:=finiteVariation0_liminf D hr (F:=fun j v=>F' j v t) (G:=fun v=>G v t)
      (fun v=>by by_cases hm:v∈D <;> simp [F',G,hm,hp])
    simpa only [hEq] using hh
  calc
    _≤∫⁻ t,liminf (fun j=>finiteVariation0Sq D r (fun v=>F j v t)) atTop:=lintegral_mono hl
    _≤liminf (fun j=>∫⁻ t,finiteVariation0Sq D r (fun v=>F j v t)) atTop:=lintegral_liminf_le hv
    _≤liminf (fun j=>ENNReal.ofReal (C^2)*energy volume (s j)) atTop:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hbound)
    _=_:=by
      have henergy (j:ℕ):energy volume (s j)=ENNReal.ofReal (‖(s j).toLp 2 volume‖^2):=by
        rw [←energy_congr (SchwartzMap.coeFn_toLp (s j) 2 volume),lineL2_energy]
      simp_rw [henergy]
      rw [lineL2_energy]
      exact (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (C^2)) (ENNReal.tendsto_ofReal (hlim.norm.pow 2)) (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationFlatReceiver -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
noncomputable section

lemma meshValues_nonnegative (j:ℕ){u:ℝ}(hu:u∈meshValues j):0≤u:=by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hu
  unfold mesh
  exact mul_nonneg (Nat.cast_nonneg _) (meshStep_pos j).le

lemma tangent_symbol_chart (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u η s:ℝ):
    tangentSymbol j k u ((sectorProduct (centerAngle j k)).symm (η,s))*g ((sectorProduct (centerAngle j k)).symm (η,s))=
       (Iic (1+u)).indicator (fun _=>chartSectorData j k g (η,s)) s:=by
  let z:=(sectorProduct (centerAngle j k)).symm (η,s)
  have he:inner ℝ z (centerVec j k)=s:=by
    rw [sectorProduct_normal_coord]
    unfold z
    rw [MeasurableEquiv.apply_symm_apply]
  change tangentSymbol j k u z*g z=(Iic (1+u)).indicator (fun _=>(annulus∩sector j k).indicator g z) s
  by_cases hz:z∈annulus∩sector j k
  · by_cases hs:s≤1+u
    · have ht:z∈tangentCutoff j k u:=⟨hz,by change inner ℝ z (centerVec j k)≤1+u;rw [he];exact hs⟩
      simp [tangentSymbol,indicatorSymbol_apply,ht,hz,hs]
    · have ht:z∉tangentCutoff j k u:=fun h=>hs (by have hh:inner ℝ z (centerVec j k)≤1+u:=h.2;rw [he] at hh;exact hh)
      simp [tangentSymbol,indicatorSymbol_apply,ht,hz,hs]
  · have ht:z∉tangentCutoff j k u:=fun h=>hz h.1
    simp [tangentSymbol,indicatorSymbol_apply,ht,hz]

/-- Fubini for the authentic flattened spherical Fourier integral,
in the same orthogonal coordinates on physical and frequency space. -/
theorem actual_tangent_path_iterated (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2)(u y t:ℝ):
    tangentPath j k g u ((sectorProduct (centerAngle j k)).symm (y,t))=
      ∫ s in Ioc (-4) (1+u),cis2pi (s*t)*partialLineInverse (chartSectorData j k g) (y,s):=by
  let e:=sectorProduct (centerAngle j k)
  let h:=chartSectorData j k g
  let G:=partialLineInverse h
  let F(p:ℝ×ℝ):ℂ:=(Iic (1+u)).indicator (fun s=>cis2pi (s*t)) p.2*
    cis2pi (p.1*y)*h p
  have hF:Integrable F (volume.prod volume):=by
    apply (chartSectorData_integrable j k g).norm.mono'
    · unfold F h
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact ((show Continuous (fun s:ℝ=>cis2pi (s*t)) by unfold cis2pi;fun_prop).measurable.indicator measurableSet_Iic).comp measurable_snd |>.mul
          ((show Continuous (fun p:ℝ×ℝ=>cis2pi (p.1*y)) by unfold cis2pi;fun_prop).measurable)
      · exact chartSectorData_measurable j k g
    · filter_upwards with p
      by_cases hp:p.2≤1+u <;> simp [F,h,hp,norm_mul,cis2pi_norm]
  have he:MeasurePreserving e.symm (volume:Measure (ℝ×ℝ)) volume:=
    (sectorProduct_preserving (centerAngle j k)).symm
  have hchart:tangentPath j k g u (e.symm (y,t))=∫ p,F p:=by
    unfold tangentPath pointwiseT
    simp only [FT.apply_symm_apply,Real.fourierIntegralInv_eq',smul_eq_mul]
    rw [←he.integral_comp' (fun z=>Complex.exp (↑(2*Real.pi*inner ℝ z (e.symm (y,t)))*Complex.I)*
        (tangentSymbol j k u z*g z))]
    apply integral_congr_ae
    filter_upwards with p
    rcases p with ⟨η,s⟩
    rw [show inner ℝ (e.symm (η,s)) (e.symm (y,t))=η*y+s*t from sectorProduct_inner _ _ _,
      show tangentSymbol j k u (e.symm (η,s))*g (e.symm (η,s))=
        (Iic (1+u)).indicator (fun _=>h (η,s)) s from tangent_symbol_chart j k g u η s]
    change cis2pi (η*y+s*t)*((Iic (1+u)).indicator (fun _=>h (η,s)) s)=F (η,s)
    rw [cis2pi_add]
    unfold F
    by_cases hs:s≤1+u<;>simp [hs]<;>ring <;> simp
  rw [hchart,Measure.volume_eq_prod ℝ ℝ,integral_prod_symm _ hF]
  have hOuter(s:ℝ):(∫ η,F (η,s))=(Iic (1+u)).indicator (fun s=>cis2pi (s*t)*G (y,s)) s:=by
    unfold F G partialLineInverse
    by_cases hs:s≤1+u
    · rw [indicator_of_mem (show s∈Iic (1+u) from hs)]
      simp only [indicator_of_mem (show s∈Iic (1+u) from hs)]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    · simp [hs]
  simp_rw [hOuter]
  rw [←integral_indicator measurableSet_Ioc]
  change (∫ s,(Iic (1+u)).indicator (fun z=>cis2pi (z*t)*G (y,z)) s)=
    ∫ s,(Ioc (-4) (1+u)).indicator (fun z=>cis2pi (z*t)*G (y,z)) s
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs:s≤1+u
  · by_cases hlow:-4<s
    · simp [hs,hlow]
    · have hz:G (y,s)=0:=partialLineInverse_zero_of_s_outside j k g y s (by
        have hh:s≤ -4:=le_of_not_gt hlow;rw [abs_of_nonpos (by linarith)];linarith)
      simp [hs,hlow,hz]
  · simp [hs]

/-- A list of radii is sent to the actual translated line cutoffs;
the finite order and the initial jump are both preserved. -/
lemma finiteVariation0_add_shift (D:Finset ℝ)(r:ℝ)(c:ℝ)(F:ℝ→ℂ):
    finiteVariation0Sq D r (fun u=>F (c+u))≤
      finiteVariation0Sq (D.image (fun u=>c+u)) r F:=by
  unfold finiteVariation0Sq
  apply iSup_le
  intro l
  let f:{u:ℝ//u∈D}→{v:ℝ//v∈D.image (fun u=>c+u)}:=fun u=>⟨c+u.1,Finset.mem_image_of_mem _ u.2⟩
  have hl:(l.1.map f).Pairwise (fun u v=>u.1<v.1):=by
    rw [List.pairwise_map]
    exact l.2.imp (fun h=>add_lt_add_left h c)
  refine le_iSup_of_le ⟨l.1.map f,hl⟩ ?_
  apply le_of_eq
  congr 1
  change initialJumpMass r (fun u:{v:ℝ//v∈D}=>F (c+u.1)) l.1=
    initialJumpMass r (fun u:{v:ℝ//v∈D.image (fun u=>c+u)}=>F u.1) (l.1.map f)
  have he(L:List {v:ℝ//v∈D}):initialJumpMass r (fun u:{v:ℝ//v∈D}=>F (c+u.1)) L=
      initialJumpMass r (fun u:{v:ℝ//v∈D.image (fun u=>c+u)}=>F u.1) (L.map f):=by
    cases L with
    | nil=>rfl
    | cons u rest=>
      change ENNReal.ofReal (‖F (c+u.1)‖^r)+jumpMass r (fun u:{v:ℝ//v∈D}=>F (c+u.1)) (u::rest)=
        ENNReal.ofReal (‖F (c+u.1)‖^r)+jumpMass r (fun u:{v:ℝ//v∈D.image (fun u=>c+u)}=>F u.1) ((u::rest).map f)
      rw [jumpMass_map] <;> rfl
  exact he l.1

/-- Genuine flat-cutoff finite variation, using actual line inverse
Plancherel, actual orthogonal chart and true Fubini. The only
external theorem is the exact original 1D OST variational result. -/
theorem actual_flat_sector_variation_of_OST (hOST:VariationCarlesonInput):
    ∀ r>2,∃ C>0,∀ j:ℕ,∀k:Fin (sectorCount j),∀g:ActualL2,sectorSupported j k g→
      (∫⁻ x,finiteVariation0Sq (meshValues j) r (fun u=>tangentPath j k g u x))≤
        ENNReal.ofReal (C^2)*energy volume g:=by
  intro r hr
  obtain ⟨C,hC,H⟩:=actual_line_initial_variation_of_OST hOST r hr
  refine ⟨C,hC,fun j k g hg=>?_⟩
  let e:=sectorProduct (centerAngle j k)
  let h:=chartSectorData j k g
  let G:=partialLineInverse h
  let D:=meshValues j
  let D':Finset ℝ:=D.image (fun u=>1+u)
  have hD(v:ℝ)(hv:v∈D'):-4<v:=by
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    linarith [meshValues_nonnegative j hu]
  have hSlice:∀ᵐ y∂(volume:Measure ℝ),
      (∫⁻ t,finiteVariation0Sq D r (fun u=>tangentPath j k g u (e.symm (y,t))))≤
        ENNReal.ofReal (C^2)*energy volume (fun s=>G (y,s)):=by
    filter_upwards [partialLineInverse_slice_l2 j k g] with y hy
    let v:LineL2:=hy.toLp (fun s=>G (y,s))
    have hv:v=ᵐ[volume](fun s=>G (y,s)):=MemLp.coeFn_toLp hy
    have hEq(u:ℝ)(t:ℝ):tangentPath j k g u (e.symm (y,t))=lineTruncated v (-4) (1+u) t:=by
      rw [actual_tangent_path_iterated,lineTruncated_integral]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hv] with s hs
      rw [hs]
    calc
      _≤∫⁻t,finiteVariation0Sq D' r (fun v'=>lineTruncated v (-4) v' t):=by
        apply lintegral_mono
        intro t
        change finiteVariation0Sq D r (fun u=>tangentPath j k g u (e.symm (y,t)))≤
          finiteVariation0Sq D' r (fun v'=>lineTruncated v (-4) v' t)
        rw [show (fun u=>tangentPath j k g u (e.symm (y,t)))=(fun u=>lineTruncated v (-4) (1+u) t) from funext (fun u=>hEq u t)]
        exact finiteVariation0_add_shift D r 1 (fun w=>lineTruncated v (-4) w t)
      _≤_:=by
        refine (H v (-4) D' hD).trans_eq ?_
        rw [energy_congr hv]
  have hE:MeasurePreserving e.symm (volume:Measure (ℝ×ℝ)) volume:=
    (sectorProduct_preserving (centerAngle j k)).symm
  have hMeas:Measurable (fun x:E=>finiteVariation0Sq D r (fun u=>tangentPath j k g u x)):=
    finiteVariation0Sq_measurable D r _ (fun u=>(tangentPath_continuous j k g u).measurable)
  rw [←hE.lintegral_comp_emb e.symm.measurableEmbedding (fun x:E=>finiteVariation0Sq D r (fun u=>tangentPath j k g u x))]
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hProdMeas:Measurable (fun p:ℝ×ℝ=>finiteVariation0Sq D r (fun u=>tangentPath j k g u (e.symm p))):=
    hMeas.comp e.symm.measurable
  rw [lintegral_prod _ hProdMeas.aemeasurable]
  refine (lintegral_mono_ae hSlice).trans_eq ?_
  have hG:=partialLineInverse_measurable (chartSectorData_measurable j k g)
  unfold energy
  rw [lintegral_const_mul _ ((hG.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'),
    ←lintegral_prod _ ((hG.norm.pow_const 2).ennreal_ofReal).aemeasurable]
  change ENNReal.ofReal (C^2)*energy (volume.prod volume) G=ENNReal.ofReal (C^2)*energy volume g
  rw [actual_partial_line_energy (chartSectorData_measurable j k g) (chartSectorData_integrable j k g)
    (chartSectorData_memLp j k g),chartSectorData_energy hg]

/-- Full exact original Lemma 2.2 receiver. The one-dimensional
carleson input is explicitly supplied by the actual OST proof,
not a substitute hypothesis for the planar claim. -/
theorem manuscript_lemma22_of_OST (hOST:VariationCarlesonInput):ManuscriptLemma22:=by
  intro r hr
  obtain ⟨C,hC,H⟩:=actual_flat_sector_variation_of_OST hOST r hr
  let K:ℝ≥0∞:=((2:ℝ≥0∞)^(r-1))^(2/r)
  have hK:K≠∞:=by unfold K;exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
  let C':ℝ:=Real.sqrt (K.toReal*(C^2+4))+1
  have hC':0<C':=by unfold C';positivity
  refine ⟨C',hC',fun j hj k g hg=>?_⟩
  have hT:=H j k g hg
  have hErr:=actual_tangent_error_variation j k g hr
  have hSplit(u:ℝ)(x:E):P g u x=tangentPath j k g u x-discrepancyPath j k g u x:=
    eq_sub_of_add_eq (actual_tangent_split hg u x).symm
  have hNeg(x:E):finiteVariation0Sq (meshValues j) r (fun u=>-discrepancyPath j k g u x)=
      finiteVariation0Sq (meshValues j) r (fun u=>discrepancyPath j k g u x):=by
    unfold finiteVariation0Sq
    congr 1
    funext l
    congr 1
    have hn(l:List {u:ℝ//u∈meshValues j}):
        jumpMass r (fun u=>-discrepancyPath j k g u.1 x) l=jumpMass r (fun u=>discrepancyPath j k g u.1 x) l:=by
      induction l using listTwoStepInduction with
      | empty=>rfl
      | singleton=>rfl
      | cons_cons u v rest ih₁ ih₂=>
        change ENNReal.ofReal (‖-discrepancyPath j k g v.1 x-(-discrepancyPath j k g u.1 x)‖^r)+
            jumpMass r (fun u=>-discrepancyPath j k g u.1 x) (v::rest)=
          ENNReal.ofReal (‖discrepancyPath j k g v.1 x-discrepancyPath j k g u.1 x‖^r)+
            jumpMass r (fun u=>discrepancyPath j k g u.1 x) (v::rest)
        rw [show -discrepancyPath j k g v.1 x-(-discrepancyPath j k g u.1 x)=
          -(discrepancyPath j k g v.1 x-discrepancyPath j k g u.1 x) by abel,norm_neg,ih₂]
    have hI(L:List {u:ℝ//u∈meshValues j}):
        initialJumpMass r (fun u=>-discrepancyPath j k g u.1 x) L=
        initialJumpMass r (fun u=>discrepancyPath j k g u.1 x) L:=by
      cases L with
      | nil=>rfl
      | cons u rest=>
        change ENNReal.ofReal (‖-discrepancyPath j k g u.1 x‖^r)+jumpMass r (fun u=>-discrepancyPath j k g u.1 x) (u::rest)=
          ENNReal.ofReal (‖discrepancyPath j k g u.1 x‖^r)+jumpMass r (fun u=>discrepancyPath j k g u.1 x) (u::rest)
        rw [norm_neg,hn]
    exact hI l.1
  have hpoint(x:E):finiteVariation0Sq (meshValues j) r (fun u=>P g u x)≤
      K*(finiteVariation0Sq (meshValues j) r (fun u=>tangentPath j k g u x)+
       finiteVariation0Sq (meshValues j) r (fun u=>discrepancyPath j k g u x)):=by
    simp_rw [hSplit,sub_eq_add_neg]
    exact (finiteVariation0_add_bound (meshValues j) hr _ _).trans_eq (by rw [hNeg])
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ ((finiteVariation0Sq_measurable _ _ _ (fun u=>(tangentPath_continuous j k g u).measurable)).add
      (finiteVariation0Sq_measurable _ _ _ (fun u=>(discrepancyPath_continuous j k g u).measurable))),
    lintegral_add_left (finiteVariation0Sq_measurable _ _ _ (fun u=>(tangentPath_continuous j k g u).measurable))]
  refine (mul_le_mul_left' (add_le_add hT hErr) K).trans ?_
  have h4:(4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ):=by norm_num
  rw [←add_mul,h4,←ENNReal.ofReal_add (sq_nonneg _) (by norm_num),
    ←ENNReal.ofReal_toReal hK,←mul_assoc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  unfold C'
  nlinarith [Real.sq_sqrt (show 0≤K.toReal*(C^2+4) by positivity),Real.sqrt_nonneg (K.toReal*(C^2+4))]

end
end PlanarFourier

