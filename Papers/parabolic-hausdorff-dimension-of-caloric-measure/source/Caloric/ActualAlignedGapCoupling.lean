import Caloric.ActualPocketReflection
import Caloric.ActualCouplingVariation
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-! Literal side-labelled, time-retaining coupling of one-dimensional
interval first exits with a common endpoint. Instead of invoking a
new strong Markov theorem after the nearer endpoint, monotonicity of
actual first-exit events gives domination of their time submeasures.
The exact difference of the two gambler's-ruin probabilities controls
its total variation, hence it accounts for the WHOLE time law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

lemma actual_ordered_submeasure_tv {Y:Type*}[MeasurableSpace Y]
    {μ ν:Measure Y}[IsFiniteMeasure μ][IsFiniteMeasure ν](h:μ≤ν):
    signedMeasureTV ν μ=ν univ-μ univ := by
  unfold signedMeasureTV SignedMeasure.totalVariation
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub]
  change ((ν-μ)+(μ-ν)) univ=_
  rw [Measure.sub_eq_zero_of_le h,add_zero,Measure.sub_apply MeasurableSet.univ h]

lemma signedMeasureTV_comm {Y:Type*}[MeasurableSpace Y]
    {μ ν:Measure Y}[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV μ ν=signedMeasureTV ν μ := by
  unfold signedMeasureTV
  rw [SignedMeasure.totalVariation_eq_variation,SignedMeasure.totalVariation_eq_variation,
    ←VectorMeasure.variation_neg (ν.toSignedMeasure-μ.toSignedMeasure)]
  congr 2;abel

lemma signedMeasureTV_congr {Y:Type*}[MeasurableSpace Y]
    {μ ν μ' ν':Measure Y}[IsFiniteMeasure μ][IsFiniteMeasure ν]
    [IsFiniteMeasure μ'][IsFiniteMeasure ν'](hμ:μ=μ')(hν:ν=ν'):
    signedMeasureTV μ ν=signedMeasureTV μ' ν':=by
  unfold signedMeasureTV
  rw [Measure.toSignedMeasure_congr hμ,Measure.toSignedMeasure_congr hν]

instance intervalLeftTimeLaw_finite (a b:ℝ)(z:SpaceTime 1):IsFiniteMeasure (intervalLeftTimeLaw a b z):=by
  unfold intervalLeftTimeLaw
  infer_instance

lemma actual_intervalRight_mass {a b:ℝ}{z:SpaceTime 1}(hz:z∈intervalDomain a b):
    intervalRightTimeLaw a b z univ=ENNReal.ofReal ((z.1 0-a)/(b-a)) := by
  let P:=wienerMeasure 1
  let τ (p:SpatialPath 1):=exitTime .forward (intervalDomain a b) z p
  let A:={p:SpatialPath 1 | τ p≠⊤∧exactIntervalEnd a b z p=b}
  let E:={p:SpatialPath 1 | exactIntervalEnd a b z p=b}
  have hτ:Measurable τ:=exitTime_measurable (intervalDomain_open a b) z
  change Measure.map (fun p=>(τ p).toReal) (P.restrict A) univ=_
  have hT:Measurable (fun p=>(τ p).toReal):=ENNReal.measurable_toReal.comp hτ
  rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ]
  have hAE:A=ᵐ[P]E:=by
    filter_upwards [actual_interval_exit_finite hz] with p hp
    simp [A,E,τ,hp]
  rw [measure_congr hAE,←ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact congrArg ENNReal.ofReal (actual_interval_right_probability hz)

lemma actual_intervalLeft_mass {a b:ℝ}{z:SpaceTime 1}(hz:z∈intervalDomain a b):
    intervalLeftTimeLaw a b z univ=ENNReal.ofReal ((b-z.1 0)/(b-a)) := by
  rw [intervalLeft_reflect_law]
  have hz':(-z.1,z.2)∈intervalDomain (-b) (-a):=by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  rw [actual_intervalRight_mass hz']
  congr 1
  simp only [PiLp.neg_apply]
  rw [show -(z.1 0)- -b=b-z.1 0 by ring,show -a- -b=b-a by ring]

/-- Same actual trajectory: if the smaller interval exits via the
common left endpoint, both exact exit times and endpoints agree. -/
theorem actual_common_left_exit {a b B:ℝ}(hb:b≤B)(z:SpaceTime 1)(p:SpatialPath 1)
    (hf:exitTime .forward (intervalDomain a b) z p≠⊤)
    (he:exactIntervalEnd a b z p=a):
    exitTime .forward (intervalDomain a B) z p=exitTime .forward (intervalDomain a b) z p ∧
      exactIntervalEnd a B z p=a := by
  let τ:=exitTime .forward (intervalDomain a b) z p
  have hm:τ≤exitTime .forward (intervalDomain a B) z p :=
    actual_exitTime_domain_mono (intervalDomain_open a b) (intervalDomain_open a B)
      (fun w hw=>⟨hw.1,hw.2.trans_le hb⟩) z p
  have hh:τ.toNNReal∈hitTimes .forward (intervalDomain a B) z p:=by
    change ¬(a<(trajectory .forward z p τ.toNNReal).1 0∧(trajectory .forward z p τ.toNNReal).1 0<B)
    have hEnd:(trajectory .forward z p τ.toNNReal).1 0=a:=he
    simp [hEnd]
  have hL:exitTime .forward (intervalDomain a B) z p≤(τ.toNNReal:ℝ≥0∞):=
    (exitTime_le_iff_hit (intervalDomain_open a B) z p τ.toNNReal).2 ⟨_,le_rfl,hh⟩
  rw [ENNReal.coe_toNNReal hf] at hL
  have hEq:=le_antisymm hL hm
  refine ⟨hEq,?_⟩
  unfold exactIntervalEnd
  rw [hEq]
  exact he

/-- The whole time sublaw at the common endpoint is monotone. -/
theorem actual_left_timeLaw_mono {a b B:ℝ}(hb:b≤B)(z:SpaceTime 1):
    intervalLeftTimeLaw a b z ≤ intervalLeftTimeLaw a B z := by
  let P:=wienerMeasure 1
  let τ (q:ℝ)(p:SpatialPath 1):=exitTime .forward (intervalDomain a q) z p
  let A(q:ℝ):={p:SpatialPath 1 | τ q p≠⊤∧exactIntervalEnd a q z p=a}
  have hA(q:ℝ):MeasurableSet (A q):=(measurableSet_eq_fun
    (exitTime_measurable (intervalDomain_open a q) z) measurable_const).compl.inter
    (measurableSet_eq_fun (exactIntervalEnd_measurable a q z) measurable_const)
  have hSub:A b⊆A B:=by
    intro p hp
    obtain ⟨ht,he⟩:=actual_common_left_exit hb z p hp.1 hp.2
    exact ⟨by change exitTime .forward (intervalDomain a B) z p ≠ ⊤;rw [ht];exact hp.1,he⟩
  have he:(fun p=>(τ b p).toReal)=ᵐ[P.restrict (A b)](fun p=>(τ B p).toReal):=by
    filter_upwards [ae_restrict_mem (μ:=P) (hA b)] with p hp
    exact congrArg ENNReal.toReal (actual_common_left_exit hb z p hp.1 hp.2).1.symm
  change Measure.map (fun p=>(τ b p).toReal) (P.restrict (A b))≤
    Measure.map (fun p=>(τ B p).toReal) (P.restrict (A B))
  rw [Measure.map_congr he]
  exact Measure.map_mono (Measure.restrict_mono hSub le_rfl)
    (ENNReal.measurable_toReal.comp (exitTime_measurable (intervalDomain_open a B) z))

/-- Quantitative exact source gap perturbation for one endpoint.
Only the displacement of the other endpoint contributes. -/
theorem actual_left_timeLaw_gap_tv {a b B:ℝ}{z:SpaceTime 1}
    (hz:z∈intervalDomain a b)(hb:b≤B):
    signedMeasureTV (intervalLeftTimeLaw a B z) (intervalLeftTimeLaw a b z)≤
      ENNReal.ofReal ((B-b)/(b-a)) := by
  have hz':z∈intervalDomain a B:=⟨hz.1,hz.2.trans_le hb⟩
  let P:=wienerMeasure 1
  letI : IsFiniteMeasure (intervalLeftTimeLaw a b z):=Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure (intervalLeftTimeLaw a B z):=Measure.isFiniteMeasure_map _ _
  have ha:a<b:=hz.1.trans hz.2
  have hA:a<B:=ha.trans_le hb
  rw [actual_ordered_submeasure_tv (actual_left_timeLaw_mono hb z),
    actual_intervalLeft_mass hz',actual_intervalLeft_mass hz,
    ←ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr ha.le))]
  apply ENNReal.ofReal_le_ofReal
  have he:(B-z.1 0)/(B-a)-(b-z.1 0)/(b-a)=
      (B-b)/(b-a)*((z.1 0-a)/(B-a)):=by
    field_simp [sub_ne_zero.mpr ha.ne',sub_ne_zero.mpr hA.ne']
    ring
  rw [he]
  calc _≤(B-b)/(b-a)*1:=mul_le_mul_of_nonneg_left ((div_le_one (sub_pos.mpr hA)).2 (by linarith [hz'.2])) (div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha.le))
       _=_:=mul_one _

/-- Right alignment is the same actual time-law identity after physical
reflection of the Wiener path, not a fresh independent travel time. -/
theorem actual_right_timeLaw_gap_tv {A a b:ℝ}{z:SpaceTime 1}
    (hz:z∈intervalDomain a b)(ha:A≤a):
    signedMeasureTV (intervalRightTimeLaw A b z) (intervalRightTimeLaw a b z)≤
      ENNReal.ofReal ((a-A)/(b-a)) := by
  have hz':(-z.1,z.2)∈intervalDomain (-b) (-a):=by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  have h:=actual_left_timeLaw_gap_tv hz' (neg_le_neg ha)
  rw [signedMeasureTV_congr (intervalLeft_reflect_law (-b) (-A) (-z.1,z.2))
    (intervalLeft_reflect_law (-b) (-a) (-z.1,z.2))] at h
  simpa [show -A- -a=a-A by ring,show -a- -b=b-a by ring] using h


/-- Actual spatial translation used to align a selected gap endpoint.
All path increments and elapsed time are exactly unchanged. -/
def translateIntervalStart (d:ℝ)(z:SpaceTime 1):SpaceTime 1:=
  (z.1+WithLp.toLp 2 (fun _:Fin 1=>d),z.2)

lemma translated_start_coordinate (d:ℝ)(z:SpaceTime 1):
    (translateIntervalStart d z).1 0=z.1 0+d:=by simp [translateIntervalStart]

lemma actual_interval_translation_time (a b d:ℝ)(z:SpaceTime 1)(p:SpatialPath 1):
    exitTime .forward (intervalDomain (a+d) (b+d)) (translateIntervalStart d z) p=
      exitTime .forward (intervalDomain a b) z p := by
  have he:hitTimes .forward (intervalDomain (a+d) (b+d)) (translateIntervalStart d z) p=
      hitTimes .forward (intervalDomain a b) z p:=by
    ext t
    change ¬((a+d)<(physicalPos (translateIntervalStart d z).1 t p) 0∧
      (physicalPos (translateIntervalStart d z).1 t p) 0<(b+d))↔
      ¬(a<(physicalPos z.1 t p) 0∧(physicalPos z.1 t p) 0<b)
    have h:(physicalPos (translateIntervalStart d z).1 t p) 0=(physicalPos z.1 t p) 0+d:=by
      simp [physicalPos,translateIntervalStart];ring
    rw [h]
    constructor <;> intro h0 h1 <;> exact h0 (by constructor <;> linarith [h1.1,h1.2])
  unfold exitTime
  rw [he]

lemma actual_interval_translation_end (a b d:ℝ)(z:SpaceTime 1)(p:SpatialPath 1):
    exactIntervalEnd (a+d) (b+d) (translateIntervalStart d z) p=exactIntervalEnd a b z p+d:=by
  unfold exactIntervalEnd
  rw [actual_interval_translation_time]
  simp [physicalPos,translateIntervalStart];ring

theorem actual_left_timeLaw_translate (a b d:ℝ)(z:SpaceTime 1):
    intervalLeftTimeLaw (a+d) (b+d) (translateIntervalStart d z)=intervalLeftTimeLaw a b z:=by
  unfold intervalLeftTimeLaw
  simp_rw [actual_interval_translation_time,actual_interval_translation_end,add_right_cancel_iff]

theorem actual_right_timeLaw_translate (a b d:ℝ)(z:SpaceTime 1):
    intervalRightTimeLaw (a+d) (b+d) (translateIntervalStart d z)=intervalRightTimeLaw a b z:=by
  unfold intervalRightTimeLaw
  simp_rw [actual_interval_translation_time,actual_interval_translation_end,add_right_cancel_iff]

end Caloric.Actual
