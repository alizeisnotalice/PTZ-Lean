import R17.LayercakeStrong
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter Module
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual nonnegative radial integral formula with genuine Euclidean
Haar/polar normalization. Unlike a Bochner identity, this remains
valid before any integrability assertion, and so can establish it. -/
theorem radial_lintegral (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x:X d,f ‖x‖ ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(d-1))*f t ∂volume := by
  let μ:Measure (X d):=volume
  let k:=d-1
  have hdim : finrank ℝ (X d)=d:=finrank_euclideanSpace_fin
  have H1 : (∫⁻ x:X d,f ‖x‖ ∂μ)=
      ∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x=>f ‖x‖),
      restrict_compl_singleton]
  let F:sphere (0:X d) 1 × Ioi (0:ℝ)→ℝ≥0∞:=fun p=>f p.2
  have hF:Measurable F:=hf.comp (measurable_subtype_coe.comp measurable_snd)
  have H2 : (∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)))=
      ∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)) := by
    have H:=μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at H
    exact H.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
  have H3 : (∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)))=
      μ.toSphere univ*(∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k) := by
    rw [lintegral_prod F hF.aemeasurable]
    change (∫⁻ a:sphere (0:X d) 1,∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k ∂μ.toSphere)=_
    rw [lintegral_const,mul_comm]
  have H4 : (∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k)=
      ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^k)*f t ∂volume := by
    unfold volumeIoiPow
    exact (lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun t:Ioi (0:ℝ)=>ENNReal.ofReal ((t:ℝ)^k)) from (measurable_subtype_coe.pow_const k).ennreal_ofReal)
      (show Measurable (fun t:Ioi (0:ℝ)=>f (t:ℝ)) from hf.comp measurable_subtype_coe)).trans <|
      lintegral_subtype_comap measurableSet_Ioi (fun t=>ENNReal.ofReal (t^k)*f t)
  change (∫⁻ x:X d,f ‖x‖ ∂μ)=_
  rw [H1,H2,H3,H4,Measure.toSphere_apply_univ,hdim]

/-- Actual punctured-ball radial power integral. The exponent may be
negative, and finiteness is derived from the precise q+d>0 threshold. -/
theorem radial_power_inside {q R:ℝ} (hR:0<R) (hq:0<q+(d:ℝ)) :
    (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖<R},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioo)
  have he : (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖<R},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖ ∧ ‖x‖<R} from
      (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioo 0 R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioo 0 R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioo 0 R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self,restrict_Ioo_eq_restrict_Ioc]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht.1.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht.1,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI]
  have hInt:=truncated_power_integral (p:=q+(d:ℝ)+1) (a:=R) (by linarith) hR.le
  rw [show q+(d:ℝ)+1-2=q+(d:ℝ)-1 by ring,
    show q+(d:ℝ)+1-1=q+(d:ℝ) by ring] at hInt
  exact hInt

/-- True exterior integral of a sufficiently decaying radial power,
including its exact dimension-dependent coefficient. -/
theorem radial_power_outside {q R:ℝ} (hR:0<R) (hq:q+(d:ℝ)<0):
    (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioi R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioi)
  have he : (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from measurableSet_lt measurable_const measurable_norm)]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioi R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioi R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioi R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioi R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioi R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=hR.trans ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht0.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht0,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI,←ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR)]
  · rw [integral_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR,
      show q+(d:ℝ)-1+1=q+(d:ℝ) by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hR.trans ht).le _

end
end R17
