import R407.ActualLocalFieldExtraction
import R407.ActualTraceExhaustion
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
namespace R407
open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (Y:OrbitOp (Γ:=Γ) D)
  (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))

include hY in
/-- The actual diagonal matrix entry extracted on a finite measure cell
is globally integrable (its support is in that cell). -/
lemma actual_local_diagonal_integrable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    Integrable (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)) (orbitDomainMeasure D) := by
  have hi:= (orbitSlice_integrableOn D hD E hE hEf t (Y (orbitLocalBasis D hD E hE hEf t))).re
  change IntegrableOn (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x))
      (((↑):D→RealMat d)⁻¹' E) (orbitDomainMeasure D) at hi
  apply ((integrable_indicator_iff (measurable_subtype_coe hE)).2 hi).congr
  filter_upwards [extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx
  by_cases he:x.val∈E
  · exact indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from he) _
  · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from he), hx he]
    simp

include hY in
lemma actual_local_diagonal_inner (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    Complex.re ⟪orbitLocalBasis D hD E hE hEf t,Y (orbitLocalBasis D hD E hE hEf t)⟫_ℂ=
      ∫x:D,Complex.re (extractedLocalField D hD E hE hEf Y t t x) ∂orbitDomainMeasure D := by
  rw [orbitLocalBasis_inner D hD E hE hEf t]
  have hi:=orbitSlice_integrableOn D hD E hE hEf t (Y (orbitLocalBasis D hD E hE hEf t))
  rw [← RCLike.re_eq_complex_re, ← integral_re hi]
  change (∫x in (((↑):D→RealMat d)⁻¹' E),Complex.re (extractedLocalField D hD E hE hEf Y t t x) ∂orbitDomainMeasure D)=_
  rw [← integral_indicator (measurable_subtype_coe hE)]
  apply integral_congr_ae
  filter_upwards [extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx
  by_cases he:x.val∈E
  · exact indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from he) _
  · change (((↑):D→RealMat d)⁻¹' E).indicator
        (fun x=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)) x=_
    rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from he),hx he]
    simp

include hY in
lemma actual_local_diagonal_nonnegative (hpos:orbitNonnegative D Y)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    0≤ᵐ[orbitDomainMeasure D] fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x) := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (actual_local_diagonal_integrable D hD Y hY E hE hEf t)
  intro w hw hwf
  let W:Set (RealMat d):=((↑):D→RealMat d) '' w
  have hW:MeasurableSet W:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hw
  have hpre:((↑):D→RealMat d)⁻¹' W=w:=preimage_image_eq _ Subtype.coe_injective
  have hXf:volume (E∩W)<∞:=(measure_mono inter_subset_left).trans_lt hEf
  rw [← integral_indicator hw]
  have he:(w.indicator (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)))
      =ᵐ[orbitDomainMeasure D] fun x:D=>Complex.re (extractedLocalField D hD (E∩W) (hE.inter hW) hXf Y t t x) := by
    filter_upwards [extractedLocalField_restrict D hD E hE hEf Y hY W hW t t] with x hx
    rw [hx,←hpre]
    by_cases h:x.val∈W
    · rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' W) from h),if_pos h]
    · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' W) from h),if_neg h,Complex.zero_re]
  rw [integral_congr_ae he,←actual_local_diagonal_inner D hD Y hY _ _ _]
  exact hpos _

def actualPositiveDiagonal (t:Γ)(x:D):ℝ≥0∞ :=
  ⨆ n:ℕ, ENNReal.ofReal (Complex.re (extractedLocalField D hD
    (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y t t x))

lemma actualPositiveDiagonal_measurable (t:Γ):Measurable (actualPositiveDiagonal D hD Y t) :=
  Measurable.iSup (fun n=>ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp
    (extractedLocalField_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) Y t t)))

include hY in
/-- The global positive diagonal, obtained by increasing finite-cell
extraction, agrees with every actual local diagonal entry on its cell. -/
lemma actualPositiveDiagonal_local (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    (fun x:D=>(((↑):D→RealMat d)⁻¹' E).indicator (actualPositiveDiagonal D hD Y t) x)
      =ᵐ[orbitDomainMeasure D] fun x:D=>ENNReal.ofReal (Complex.re (extractedLocalField D hD E hE hEf Y t t x)) := by
  let T:=orbitExhaustionSet D
  let a:=extractedLocalField D hD E hE hEf Y t t
  let b:=fun n=>extractedLocalField D hD (T n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y t t
  have he (n:ℕ): (fun x:D=>if x.val∈E then b n x else 0)=ᵐ[orbitDomainMeasure D]
      fun x=>if x.val∈T n then a x else 0 := by
    have h1:=extractedLocalField_restrict D hD (T n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y hY E hE t t
    have h2:=extractedLocalField_restrict D hD E hE hEf Y hY (T n) (orbitExhaustionSet_measurable D hD n) t t
    have aux (U V:Set (RealMat d))(hU:MeasurableSet U)(hV:MeasurableSet V)(hUf:volume U<∞)(hVf:volume V<∞)(hUV:U=V):
        extractedLocalField D hD U hU hUf Y t t=extractedLocalField D hD V hV hVf Y t t := by
      subst V
      rfl
    have h3:extractedLocalField D hD (T n∩E) ((orbitExhaustionSet_measurable D hD n).inter hE)
          ((measure_mono inter_subset_left).trans_lt (orbitExhaustionSet_finite D n)) Y t t =
        extractedLocalField D hD (E∩T n) (hE.inter (orbitExhaustionSet_measurable D hD n))
          ((measure_mono inter_subset_left).trans_lt hEf) Y t t := by
      exact aux _ _ _ _ _ _ (inter_comm _ _)
    rw [h3] at h1
    exact h1.symm.trans h2
  filter_upwards [ae_all_iff.mpr he,extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx hz
  by_cases h:x.val∈E
  · rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from h)]
    change (⨆ n,ENNReal.ofReal (Complex.re (b n x)))=ENNReal.ofReal (Complex.re (a x))
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh:=hx n
      rw [if_pos h] at hh
      rw [hh]
      by_cases hh':x.val∈T n <;> simp [hh']
    · have hu:x.val∈⋃n,spanningSets (volume:Measure (RealMat d)) n := by rw [iUnion_spanningSets];simp
      obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      have hh:=hx n
      rw [if_pos h,if_pos (show x.val∈T n from ⟨x.property,hn⟩)] at hh
      exact le_iSup_of_le n (by rw [hh])
  · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from h),hz h,Complex.zero_re,ENNReal.ofReal_zero]

include hY in
/-- Proposition 3.1, actual integrated diagonal trace formula, on all
positive bounded operators of the genuine orbit von Neumann algebra. -/
theorem actual_integrated_diagonal_trace (hpos:orbitNonnegative D Y):
    localizedTraceWeight D hD Y=
    ∫⁻x:D,∑'t:Γ,actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
  have hlocal (E:localizedE d)(t:Γ):
      ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E.val E.property.1 E.property.2 t,
      Y (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)⟫_ℂ)
      =∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
    rw [actual_local_diagonal_inner D hD Y hY,ofReal_integral_eq_lintegral_ofReal
      (actual_local_diagonal_integrable D hD Y hY E.val E.property.1 E.property.2 t)
      (actual_local_diagonal_nonnegative D hD Y hY hpos E.val E.property.1 E.property.2 t),
      ←lintegral_indicator (measurable_subtype_coe E.property.1)]
    exact lintegral_congr_ae ((actualPositiveDiagonal_local D hD Y hY E.val E.property.1 E.property.2 t).symm)
  unfold localizedTraceWeight
  simp_rw [hlocal]
  rw [iSup_comm]
  have hsup (f:D→ℝ≥0∞)(hf:Measurable f):
      (⨆ E:localizedE d,∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),f x ∂orbitDomainMeasure D)=
       ∫⁻x:D,f x ∂orbitDomainMeasure D := by
    apply le_antisymm
    · apply iSup_le
      intro E
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ:=orbitDomainMeasure D) (f:=f) (subset_univ (((↑):D→RealMat d)⁻¹' E.val)))
    · let T:ℕ→Set (RealMat d):=spanningSets volume
      have hTm:∀n,MeasurableSet (((↑):D→RealMat d)⁻¹' T n):=
        fun n=>measurable_subtype_coe (measurableSet_spanningSets volume n)
      have hF:(fun x=>⨆n,(((↑):D→RealMat d)⁻¹' T n).indicator f x)=f := by
        funext x
        apply le_antisymm
        · exact iSup_le (fun n=>by by_cases h:x.val∈T n <;> simp [h])
        · have hx:x.val∈⋃n,T n := by rw [iUnion_spanningSets];simp
          obtain ⟨n,hn⟩:=mem_iUnion.mp hx
          exact le_iSup_of_le n (by rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' T n) from hn)])
      have hm:Monotone (fun n=>(((↑):D→RealMat d)⁻¹' T n).indicator f) := by
        intro n m hnm x
        exact indicator_le_indicator_of_subset (preimage_mono (monotone_spanningSets volume hnm)) (fun _=>zero_le _) x
      have hI:(∫⁻x:D,f x ∂orbitDomainMeasure D)=
          ⨆n,∫⁻x in (((↑):D→RealMat d)⁻¹' T n), f x ∂orbitDomainMeasure D := by
        conv_lhs=>rw [←hF]
        rw [lintegral_iSup (fun n=>hf.indicator (hTm n)) hm]
        congr 1
        funext n
        rw [lintegral_indicator (hTm n)]
      rw [hI]
      exact iSup_le (fun n=>le_iSup_of_le (⟨T n,measurableSet_spanningSets volume n,measure_spanningSets_lt_top volume n⟩:localizedE d) le_rfl)
  have h (F:Finset Γ):
      (⨆ E:localizedE d,∑t∈F,∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D)=
       ∑t∈F,∫⁻x:D,actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
    simp_rw [←lintegral_finset_sum F (fun t _=>actualPositiveDiagonal_measurable D hD Y t)]
    exact hsup _ (Finset.measurable_sum F (fun t _=>actualPositiveDiagonal_measurable D hD Y t))
  simp_rw [h,← ENNReal.tsum_eq_iSup_sum,←lintegral_tsum (fun t=>(actualPositiveDiagonal_measurable D hD Y t).aemeasurable)]

end
end R407
