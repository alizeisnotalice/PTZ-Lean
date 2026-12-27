import Caloric.ActualPointHitDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity

/-! Draft actual finite hitting-time law with the density p_b(t).
This upgrades the exact strict CDF and its derivative to equality of
Borel measures, rather than assuming an abstract ray density. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory intervalIntegral

def rayHitTimeLaw {n : ℕ} (P : Measure (SpatialPath n)) (i : Fin n) (b : ℝ) :
    Measure ℝ :=
  Measure.map (fun p=>(exitTime .forward (rayDomain i b) (rayPole n) p).toReal)
    (P.restrict (finiteExitSet .forward (rayDomain i b) (rayPole n)))

theorem rayHitTimeLaw_finite {n : ℕ} {P : Measure (SpatialPath n)}
    [IsFiniteMeasure P] (i : Fin n) (b : ℝ) : IsFiniteMeasure (rayHitTimeLaw P i b) := by
  unfold rayHitTimeLaw
  infer_instance

theorem rayHitTimeLaw_positive {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b : ℝ} (hb : 0<b) :
    rayHitTimeLaw P i b ((Ioi 0)ᶜ)=0 := by
  let Ω := rayDomain i b
  let z := rayPole n
  let T := exitTime .forward Ω z
  have hΩ := rayDomain_open i b
  have hMeas : Measurable (fun p : SpatialPath n=>(exitTime .forward (rayDomain i b) (rayPole n) p).toReal) :=
    ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) hΩ (rayPole n))
  unfold rayHitTimeLaw
  rw [Measure.map_apply hMeas measurableSet_Ioi.compl,
      Measure.restrict_apply (hMeas measurableSet_Ioi.compl)]
  apply measure_mono_null (t := {p : SpatialPath n | p 0≠0})
  · intro p hp
    change ¬0<(T p).toReal ∧ T p≠⊤ at hp
    change p 0≠0
    intro hp0
    have hf : T p≠⊤ := hp.2
    have hpos := exitTime_pos_of_start_inside (c:=.forward) hΩ (rayPole_mem i hb) hp0
    exact hp.1 (ENNReal.toReal_pos hpos.ne' hf)
  · exact ae_iff.mp (wiener_zero_ae hP)

theorem rayHitTimeLaw_Iio {n : ℕ} (P : Measure (SpatialPath n)) (i : Fin n)
    (b : ℝ) {t : ℝ≥0} (ht : 0<t) :
    rayHitTimeLaw P i b (Iio (t:ℝ))=
      P (exitBefore .forward (rayDomain i b) (rayPole n) t) := by
  let Ω := rayDomain i b
  let z := rayPole n
  let T := exitTime .forward Ω z
  have hΩ := rayDomain_open i b
  have hMeas : Measurable (fun p : SpatialPath n=>(exitTime .forward (rayDomain i b) (rayPole n) p).toReal) :=
    ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) hΩ (rayPole n))
  unfold rayHitTimeLaw
  rw [Measure.map_apply hMeas measurableSet_Iio,Measure.restrict_apply (hMeas measurableSet_Iio)]
  congr 1
  ext p
  change (T p).toReal<t ∧ T p≠⊤ ↔ T p<(t:ℝ≥0∞)
  constructor
  · rintro ⟨hp,hf⟩
    exact (ENNReal.toReal_lt_toReal hf ENNReal.coe_ne_top).mp hp
  · intro hp
    exact ⟨(ENNReal.toReal_lt_toReal (ne_top_of_lt hp) ENNReal.coe_ne_top).mpr hp,ne_top_of_lt hp⟩

theorem rayHitTimeLaw_Iio_real {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b : ℝ} (hb : 0<b) {t : ℝ} (ht : 0<t) :
    (rayHitTimeLaw P i b (Iio t)).toReal=rayCDFAnalytic b t := by
  let u := t.toNNReal
  have hu : 0<u := Real.toNNReal_pos.2 ht
  have huR : (u:ℝ)=t := Real.coe_toNNReal _ ht.le
  have h := rayHitTimeLaw_Iio P i b hu
  rw [huR] at h
  rw [h,actual_ray_CDF_analytic hP i hb hu,huR]

/-- Equality on strictly positive compact half-open intervals plus
concentration on positive time determines both Borel measures. -/
theorem measure_eq_of_positive_Ico (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ((Ioi 0)ᶜ)=0) (hν : ν ((Ioi 0)ᶜ)=0)
    (h : ∀ a b : ℝ,0<a→a<b→μ (Ico a b)=ν (Ico a b)) : μ=ν := by
  apply μ.ext_of_Ico' ν (fun _ _ _=>measure_ne_top μ _)
  intro a b hab
  let lo (k : ℕ) := max a (1/((k:ℝ)+1))
  let J (k : ℕ) := Ico (lo k) b
  have hmono : Monotone J := by
    intro k l hkl
    apply Ico_subset_Ico_left
    exact max_le_max_left _ (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1))
  have hPos (k : ℕ) : 0<lo k := (by positivity : (0:ℝ)<1/((k:ℝ)+1)).trans_le (le_max_right _ _)
  have hEq (k : ℕ) : μ (J k)=ν (J k) := by
    by_cases hk:lo k<b
    · exact h _ _ (hPos k) hk
    · have hEmpty : J k=∅ := Ico_eq_empty hk
      simp [hEmpty]
  have hUnion : (⋃ k,J k)=Ico a b∩Ioi 0 := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_Ioi]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨⟨(le_max_left _ _).trans hk.1,hk.2⟩,(hPos k).trans_le hk.1⟩
    · rintro ⟨hx,hx0⟩
      obtain ⟨k,hk⟩ := exists_nat_gt (1/x)
      have hden : (1:ℝ)/((k:ℝ)+1)≤x := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hh := (div_lt_iff₀ hx0).mp hk
        nlinarith
      exact ⟨k,⟨max_le hx.1 hden,hx.2⟩⟩
  have hμR : μ.restrict (Ioi 0)=μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hνR : ν.restrict (Ioi 0)=ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)
  have hμE : μ (Ico a b∩Ioi 0)=μ (Ico a b) := by
    rw [←Measure.restrict_apply measurableSet_Ico,hμR]
  have hνE : ν (Ico a b∩Ioi 0)=ν (Ico a b) := by
    rw [←Measure.restrict_apply measurableSet_Ico,hνR]
  rw [←hμE,←hνE,←hUnion,hmono.measure_iUnion,hmono.measure_iUnion]
  simp_rw [hEq]

/-- Genuine first-hit elapsed time of a continuous particle with
generator Delta has the stated ray density on all Borel sets. -/
theorem actual_ray_hitting_density {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b : ℝ} (hb : 0<b) :
    rayHitTimeLaw P i b=(volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (rayDensity b t)) := by
  letI := hP.probability
  let μ := rayHitTimeLaw P i b
  let ν := (volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (rayDensity b t))
  letI : IsFiniteMeasure μ := rayHitTimeLaw_finite i b
  have hνm : Measurable (fun t=>ENNReal.ofReal (rayDensity b t)) :=
    ENNReal.measurable_ofReal.comp (rayDensity_measurable _)
  have hμ := rayHitTimeLaw_positive hP i hb
  have hν : ν ((Ioi 0)ᶜ)=0 := by
    unfold ν
    rw [withDensity_apply _ measurableSet_Ioi.compl]
    calc
      _=∫⁻ _ : ℝ,0 ∂(volume.restrict ((Ioi 0)ᶜ)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx
        simp [rayDensity,show ¬0<x from hx]
      _=0 := lintegral_zero
  apply measure_eq_of_positive_Ico μ ν hμ hν
  intro a t ha hat
  have hD : IntegrableOn (rayDensity b) (Ico a t) :=
    ((rayDensity_continuousOn b).mono (show Icc a t⊆Ioi 0 from fun x hx=>ha.trans_le hx.1)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hνE : ν (Ico a t)=ENNReal.ofReal (∫ x in Ico a t,rayDensity b x) := by
    unfold ν
    rw [withDensity_apply _ measurableSet_Ico,
      ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ (rayDensity_nonneg hb.le))]
  have hνI : (∫ x in Ico a t,rayDensity b x)=rayCDFAnalytic b t-rayCDFAnalytic b a := by
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hat.le]
    exact rayDensity_integral_positive_interval b ha hat.le
  have hSet : Ico a t=Iio t \ Iio a := by ext x;simp [not_lt, and_comm]
  have hμI : (μ (Ico a t)).toReal=rayCDFAnalytic b t-rayCDFAnalytic b a := by
    rw [hSet,measure_sdiff (Iio_subset_Iio hat.le) measurableSet_Iio.nullMeasurableSet (measure_ne_top μ _),
      ENNReal.toReal_sub_of_le (measure_mono (Iio_subset_Iio hat.le)) (measure_ne_top μ _)]
    exact congrArg₂ (·-·) (rayHitTimeLaw_Iio_real hP i hb (ha.trans hat)) (rayHitTimeLaw_Iio_real hP i hb ha)
  rw [hνE,hνI,←hμI,ENNReal.ofReal_toReal (measure_ne_top μ _)]

end Caloric.Actual
