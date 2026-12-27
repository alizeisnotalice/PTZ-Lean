import Caloric.ActualBGPerronResolution
import Caloric.ActualEssentialBoundaryLimit
import Caloric.ActualBoundaryDataSandwich

/-! BG continuous essential-subspace data, which do not in general
extend continuously to ambient space. The monotone ambient lower
and upper approximants on the true Borel subspace allow resolutivity
from the independently established ambient BCF identification.
Exact analytic regularity follows from actual stochastic essential
boundary limits. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1600000

def bgEssentialDatum {n:ℕ}(Ω:Set (SpaceTime n))(f:bgEssentialBoundary Ω→ᵇℝ)
    (z:SpaceTime n):ℝ:=if hz:z∈bgEssentialBoundary Ω then f ⟨z,hz⟩ else 0

theorem bgEssentialDatum_inside {n:ℕ}(Ω:Set (SpaceTime n))(f:bgEssentialBoundary Ω→ᵇℝ)
    (z:bgEssentialBoundary Ω):bgEssentialDatum Ω f z.val=f z:=by
  simp [bgEssentialDatum,z.property]

theorem bgPerronUpper_mono_boundary {n:ℕ}{Ω:Set (SpaceTime n)}
    {f g:SpaceTime n→ℝ}(h:∀e∈bgEssentialBoundary Ω,f e≤g e)(z:SpaceTime n):
    bgPerronUpper Ω f z≤bgPerronUpper Ω g z:=by
  apply le_sInf
  rintro c ⟨v,hv,rfl⟩
  apply bgPerronUpper_le_member
  refine ⟨hv.1,hv.2.1,?_⟩
  intro e he η hη
  filter_upwards [hv.2.2 e he η hη] with w hw
  exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (h e he) _)).trans hw

theorem bgPerronLower_mono_boundary {n:ℕ}{Ω:Set (SpaceTime n)}
    {f g:SpaceTime n→ℝ}(h:∀e∈bgEssentialBoundary Ω,f e≤g e)(z:SpaceTime n):
    bgPerronLower Ω f z≤bgPerronLower Ω g z:=by
  simp only [bgPerronLower_neg_upper]
  apply EReal.neg_le_neg_iff.mpr
  exact bgPerronUpper_mono_boundary (fun e he=>neg_le_neg (h e he)) z

theorem bg_essential_measure_pushforward {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω):
    Measure.map (Subtype.val:bgEssentialBoundary Ω→SpaceTime n) (actualEssentialExitMeasure Ω z)=
      caloricMeasure (wienerMeasure n) .backward Ω z:=by
  let μ:=caloricMeasure (wienerMeasure n) .backward Ω z
  have hE:=MeasurableEmbedding.subtype_coe (bgEssentialBoundary_measurable Ω)
  ext A hA
  rw [Measure.map_apply hE.measurable hA,actualEssentialExitMeasure,hE.comap_apply]
  have he:(Subtype.val:bgEssentialBoundary Ω→SpaceTime n) ''
      ((Subtype.val:bgEssentialBoundary Ω→SpaceTime n)⁻¹' A)=A∩bgEssentialBoundary Ω:=by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hw,hE'⟩
      exact ⟨⟨w,hE'⟩,hw,rfl⟩
  rw [he]
  have hAE:∀ᵐw∂μ,w∈bgEssentialBoundary Ω:=by
    rw [ae_iff]
    exact actual_caloric_essential_support hΩ hz
  apply measure_congr
  filter_upwards [hAE] with w hw
  simp [hw]

theorem bg_ambient_integral_essential {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω)(f:SpaceTime n→ᵇℝ):
    (∫w,f w∂caloricMeasure (wienerMeasure n) .backward Ω z)=
      ∫e:bgEssentialBoundary Ω,f e.val∂actualEssentialExitMeasure Ω z:=by
  rw [←bg_essential_measure_pushforward hΩ hz,integral_map
    (MeasurableEmbedding.subtype_coe (bgEssentialBoundary_measurable Ω)).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]

/-- Actual ambient monotone minorants of a continuous essential
datum; convergence of the true subspace integrals follows by
ordinary dominated convergence, not any global extension theorem. -/
theorem bgEssentialDatum_lower_integrals {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {z:SpaceTime n}(hz:z∈Ω)(f:bgEssentialBoundary Ω→ᵇℝ):
    ∃g:ℕ→SpaceTime n→ᵇℝ,
      (∀j,∀e∈bgEssentialBoundary Ω,g j e≤bgEssentialDatum Ω f e) ∧
      Tendsto (fun j=>∫w,g j w∂caloricMeasure (wienerMeasure n) .backward Ω z) atTop
        (𝓝 (∫e,f e∂actualEssentialExitMeasure Ω z)):=by
  let E:=bgEssentialBoundary Ω
  let F:=bgEssentialDatum Ω f
  have hF:ContinuousOn F E:=by
    apply continuousOn_iff_continuous_restrict.mpr
    convert f.continuous using 1
    funext e
    exact bgEssentialDatum_inside Ω f e
  let L:ℝ:= -‖f‖
  have hL:∀e∈E,(L:EReal)≤(F e:EReal):=by
    intro e he
    apply EReal.coe_le_coe_iff.mpr
    have hh:=f.norm_coe_le_norm ⟨e,he⟩
    rw [Real.norm_eq_abs,abs_le] at hh
    change e∈bgEssentialBoundary Ω at he
    change -‖f‖≤bgEssentialDatum Ω f e
    rw [bgEssentialDatum,dif_pos he]
    exact hh.1
  have hLS:LowerSemicontinuousOn (fun e=>(F e:EReal)) E:=
    (continuous_coe_real_ereal.comp_continuousOn hF).lowerSemicontinuousOn
  obtain ⟨g,hgL,hgMono,hgLe,hgSup⟩:=bg_ereal_bcf_lower_approx hLS hL
  refine ⟨g,fun j e he=>EReal.coe_le_coe_iff.mp (hgLe j e he),?_⟩
  let μ:=actualEssentialExitMeasure Ω z
  letI:IsProbabilityMeasure μ:=actual_essential_exit_probability hΩ hab hTime hz
  simp_rw [bg_ambient_integral_essential hΩ hz]
  apply tendsto_integral_of_dominated_convergence (fun _ : E=>‖f‖)
  · exact fun j=>((g j).continuous.comp continuous_subtype_val).measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ fun e=>by
      have hL':L≤g j e.val:=hgL j e.val
      have hU:g j e.val≤f e:=by
        have hh:=EReal.coe_le_coe_iff.mp (hgLe j e.val e.property)
        change g j e.val≤bgEssentialDatum Ω f e.val at hh
        rwa [bgEssentialDatum_inside Ω f e] at hh
      rw [Real.norm_eq_abs,abs_le]
      have hf:=f.norm_coe_le_norm e
      rw [Real.norm_eq_abs,abs_le] at hf
      exact ⟨hL',hU.trans hf.2⟩
  · exact ae_of_all _ fun e=>by
      let a(j:ℕ):ℝ≥0∞:=ENNReal.ofReal (g j e.val-L)
      have hM:Monotone a:=fun j k hjk=>ENNReal.ofReal_le_ofReal (sub_le_sub_right (hgMono hjk _) _)
      have hSup:(⨆j,a j)=ENNReal.ofReal (f e-L):=by
        have h:=hgSup e.val e.property
        change (⨆j,ENNReal.ofReal (g j e.val-L))=((bgEssentialDatum Ω f e.val:EReal)-L).toENNReal at h
        rw [bgEssentialDatum_inside Ω f e,←EReal.coe_sub,EReal.real_coe_toENNReal] at h
        exact h
      have hA:Tendsto a atTop (𝓝 (ENNReal.ofReal (f e-L))):=hSup ▸ tendsto_atTop_iSup hM
      have hR:Tendsto (fun j=>(a j).toReal) atTop (𝓝 (ENNReal.ofReal (f e-L)).toReal):=
        (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hA
      have hF':0≤f e-L:=by
        have hh:=f.norm_coe_le_norm e
        rw [Real.norm_eq_abs,abs_le] at hh
        unfold L
        linarith [hh.1]
      simp only [a,ENNReal.toReal_ofReal (sub_nonneg.mpr (hgL _ _)),ENNReal.toReal_ofReal hF'] at hR
      simpa using hR.add_const L

/-- Exact PWB identification for continuous bounded essential
subspace data. Monotonicity and the previous true ambient
resolutivity supply both directions. -/
theorem bg_essential_resolutive {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {F:Set (SpaceTime (n+1))}(hF:F⊆frontier Ω)(hNull:μH[((n+1:ℕ):ℝ)] F=0)
    (hGood:∀f:SpaceTime (n+1)→ᵇℝ,∀e∈bgEssentialBoundary Ω \ F,
      Tendsto (bgExitValue Ω f) (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e)))
    {z:SpaceTime (n+1)}(hz:z∈Ω)(f:bgEssentialBoundary Ω→ᵇℝ):
    let I:EReal:=((∫e,f e∂actualEssentialExitMeasure Ω z):ℝ)
    bgPerronUpper Ω (bgEssentialDatum Ω f) z=I ∧ bgPerronLower Ω (bgEssentialDatum Ω f) z=I:=by
  intro I
  have hLow(g:bgEssentialBoundary Ω→ᵇℝ):
      (((∫e,g e∂actualEssentialExitMeasure Ω z):ℝ):EReal)≤bgPerronUpper Ω (bgEssentialDatum Ω g) z ∧
      (((∫e,g e∂actualEssentialExitMeasure Ω z):ℝ):EReal)≤bgPerronLower Ω (bgEssentialDatum Ω g) z:=by
    obtain ⟨u,huLe,huConv⟩:=bgEssentialDatum_lower_integrals hΩ hab hTime hz g
    have hT:=continuous_coe_real_ereal.continuousAt.tendsto.comp huConv
    refine ⟨?_,?_⟩
    · apply isClosed_Iic.mem_of_tendsto hT
      exact Eventually.of_forall fun j=>by
        change (((∫w,u j w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal)≤_
        rw [←(bg_ambient_resolutive hΩ hC hab hTime hF hNull hGood hz (u j)).1]
        exact bgPerronUpper_mono_boundary (huLe j) z
    · apply isClosed_Iic.mem_of_tendsto hT
      exact Eventually.of_forall fun j=>by
        change (((∫w,u j w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal)≤_
        rw [←(bg_ambient_resolutive hΩ hC hab hTime hF hNull hGood hz (u j)).2]
        exact bgPerronLower_mono_boundary (huLe j) z
  have hn:=hLow (-f)
  have hNeg:bgEssentialDatum Ω (-f)=fun e=>-bgEssentialDatum Ω f e:=by
    funext e
    unfold bgEssentialDatum
    split_ifs <;> simp
  rw [hNeg,show (((∫e,(-f) e∂actualEssentialExitMeasure Ω z):ℝ):EReal)= -I by
    simp [BoundedContinuousFunction.neg_apply,integral_neg,I]] at hn
  have hDualU:bgPerronLower Ω (fun e=>-bgEssentialDatum Ω f e) z=
      -bgPerronUpper Ω (bgEssentialDatum Ω f) z:=by
    rw [bgPerronLower_neg_upper];simp
  have hDualL:bgPerronUpper Ω (fun e=>-bgEssentialDatum Ω f e) z=
      -bgPerronLower Ω (bgEssentialDatum Ω f) z:=by
    rw [bgPerronLower_neg_upper,neg_neg]
  rw [hDualU,hDualL] at hn
  exact ⟨le_antisymm (EReal.neg_le_neg_iff.mp hn.2) (hLow f).1,
    le_antisymm (EReal.neg_le_neg_iff.mp hn.1) (hLow f).2⟩

end Caloric.Actual
