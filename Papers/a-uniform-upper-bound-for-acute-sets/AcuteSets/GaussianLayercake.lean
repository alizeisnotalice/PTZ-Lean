import AcuteSets.MillsMoment
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem Qe_eq_measure (t s : ℝ) : Qe t s=(gaussianReal 0 1) (Ici (s/t)) := by
  rw [Qe,normalQ,measureReal_def]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem outBand_eta_E (t h b r : ℝ) : outBand t h b r=∫⁻ η in Ioc (0:ℝ) (b*r),Qe t (h+η) := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) h
  have hpre : (fun x : ℝ=>h+x) ⁻¹' Ioo h (h+b*r)=Ioo 0 (b*r) := by
    ext x;change (h<h+x ∧ h+x<h+b*r)↔(0<x ∧ x<b*r);constructor <;> intro hx <;> constructor <;> linarith [hx.1,hx.2]
  rw [outBand,←hp.setLIntegral_comp_preimage (s:=Ioo h (h+b*r)) measurableSet_Ioo (Qe_measurable t),hpre,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ)))]

/-- Direct layer-cake identity for the original exterior gain interval:
no derivative/concavity interchange at infinity is needed. -/
theorem outBand_gaussian {t h b r : ℝ} (ht : 0<t) (hbr : 0≤b*r) :
    outBand t h b r=∫⁻ z,ENNReal.ofReal (min (b*r) (max (t*z-h) 0)) ∂gaussianReal 0 1 := by
  let F := fun z : ℝ=>min (b*r) (max (t*z-h) 0)
  have hF : Continuous F := by unfold F;fun_prop
  have hFn (z : ℝ) : 0≤F z := le_min hbr (le_max_right _ _)
  rw [outBand_eta_E,lintegral_eq_lintegral_meas_le (gaussianReal 0 1) (ae_of_all _ hFn) hF.measurable.aemeasurable]
  have he : Iic (b*r)∩Ioi (0:ℝ)=Ioc 0 (b*r) := by ext x;exact and_comm
  rw [←he,←Measure.restrict_restrict measurableSet_Iic,←lintegral_indicator measurableSet_Iic]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change (Iic (b*r)).indicator (fun η=>Qe t (h+η)) s=(gaussianReal 0 1) {z | s≤F z}
  by_cases hb : s≤b*r
  · rw [indicator_of_mem (show s∈Iic (b*r) from hb),Qe_eq_measure]
    congr 1
    ext z
    change (h+s)/t≤z↔s≤min (b*r) (max (t*z-h) 0)
    rw [div_le_iff₀ ht,le_min_iff,le_max_iff]
    have hs0 : ¬s≤0 := not_le_of_gt hs
    rw [or_iff_left hs0]
    constructor <;> intro hz
    · exact ⟨hb,by nlinarith⟩
    · nlinarith [hz.2]
  · rw [indicator_of_notMem (show s∉Iic (b*r) from hb)]
    have hempty : {z | s≤F z}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro z hz;exact hb (hz.trans (min_le_left _ _))
    rw [hempty,measure_empty]

theorem standardGaussian_tail_power_E {t : ℝ} (ht : 0<t) (k : ℕ) :
    (∫⁻ s in Ioi (0:ℝ),Qe t s*ENNReal.ofReal (s^k/(k.factorial:ℝ)))=
      ∫⁻ z,ENNReal.ofReal ((max (t*z) 0)^(k+1)/((k+1).factorial:ℝ)) ∂gaussianReal 0 1 := by
  let f := fun z : ℝ=>max (t*z) 0
  let g := fun s : ℝ=>s^k/(k.factorial:ℝ)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hpos (z : ℝ) : 0≤f z := le_max_right _ _
  have hgn : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),0≤g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact div_nonneg (pow_nonneg hs.le _) (by positivity)
  have hl := lintegral_comp_eq_lintegral_meas_le_mul (gaussianReal 0 1) (ae_of_all _ hpos) hf.measurable.aemeasurable
    (fun x _=>hg.intervalIntegrable 0 x) hgn
  have hprim (z : ℝ) : (∫ s in (0:ℝ)..f z,g s)=(f z)^(k+1)/((k+1).factorial:ℝ) := by
    dsimp only [g]
    rw [intervalIntegral.integral_div,integral_pow,zero_pow (by omega : k+1≠0),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hk : (k:ℝ)+1≠0 := by positivity
    have hf : (k.factorial:ℝ)≠0 := by positivity
    field_simp [hk,hf] <;> ring
  simp_rw [hprim] at hl
  change _=∫⁻ z,ENNReal.ofReal (f z^(k+1)/((k+1).factorial:ℝ)) ∂gaussianReal 0 1
  rw [hl]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have he : {z : ℝ | s≤f z}=Ici (s/t) := by
    ext z
    change s≤max (t*z) 0↔s/t≤z
    rw [le_max_iff,or_iff_left (not_le_of_gt hs),div_le_iff₀ ht,mul_comm t z]
  rw [Qe_eq_measure,he]

end AcuteSets
