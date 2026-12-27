import Caloric.ActualJointMeasureJensen

/-! Exact disjoint output-slice disintegration for sigma-finite
transport, including singular instantaneous closed-start output.
Finiteness is required only of the literal row-marginal slices;
the full input/reference product may have infinite total mass. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]

def jointOutputSlice (ρ:Measure (Y×X)) (B:ℕ→Set Y) (i:ℕ) : Measure (Y×X) :=
  ρ.restrict (Prod.fst ⁻¹' B i)

lemma jointOutputSlice_fst (ρ:Measure (Y×X)) (B:ℕ→Set Y) (hB:∀i,MeasurableSet (B i))
    (i:ℕ) : (jointOutputSlice ρ B i).fst=ρ.fst.restrict (B i) := by
  unfold jointOutputSlice Measure.fst
  exact (Measure.restrict_map measurable_fst (hB i)).symm

lemma jointOutputSlice_isFinite (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    (hB:∀i,MeasurableSet (B i)) (hFinite:∀i,ρ.fst (B i)≠⊤) (i:ℕ) :
    IsFiniteMeasure (jointOutputSlice ρ B i) := ⟨by
  unfold jointOutputSlice
  rw [Measure.restrict_apply_univ]
  have h:=hFinite i
  change (Measure.map Prod.fst ρ) (B i)≠⊤ at h
  rw [Measure.map_apply measurable_fst (hB i)] at h
  exact h.lt_top⟩

lemma jointOutputSlice_sum (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    (hB:∀i,MeasurableSet (B i)) (hDis:Pairwise (Disjoint on B)) (hCover:⋃i,B i=univ) :
    Measure.sum (jointOutputSlice ρ B)=ρ := by
  let S (i:ℕ):Set (Y×X):=Prod.fst⁻¹' B i
  have hS (i:ℕ):MeasurableSet (S i) := measurable_fst (hB i)
  have hD:Pairwise (Disjoint on S) := fun i j hij=>(hDis hij).preimage Prod.fst
  have hU:⋃i,S i=univ := by
    unfold S
    rw [←preimage_iUnion,hCover,preimage_univ]
  change Measure.sum (fun i=>ρ.restrict (S i))=ρ
  rw [←Measure.restrict_iUnion hD hS,hU,Measure.restrict_univ]

def jointSlicedAction (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)] (a:Y→ℝ≥0∞) (f:X→ℝ≥0∞) (y:Y) : ℝ≥0∞ :=
  ∑'i,jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y

lemma jointSlicedAction_measurable (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hB:∀i,MeasurableSet (B i)) {a:Y→ℝ≥0∞} (ha:Measurable a) {f:X→ℝ≥0∞}
    (hf:Measurable f) : Measurable (jointSlicedAction ρ B a f) := by
  unfold jointSlicedAction
  exact Measurable.tsum fun i=>jointConditionalAction_measurable _ (ha.indicator (hB i)) hf

lemma jointOutputSlice_row (ρ:Measure (Y×X)) (ν:Measure Y) (B:ℕ→Set Y)
    (hB:∀i,MeasurableSet (B i)) {a:Y→ℝ≥0∞} (hRow:ρ.fst=ν.withDensity a) (i:ℕ) :
    (jointOutputSlice ρ B i).fst=ν.withDensity ((B i).indicator a) := by
  rw [jointOutputSlice_fst ρ B hB i,hRow,restrict_withDensity (hB i),←withDensity_indicator (hB i)]

/-- The literal entire weighted transport has an output density,
obtained by summing disintegrations on the actual output partition. -/
theorem actual_sliced_joint_density (ρ:Measure (Y×X)) (ν:Measure Y) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)] (hB:∀i,MeasurableSet (B i))
    (hDis:Pairwise (Disjoint on B)) (hCover:⋃i,B i=univ)
    {a:Y→ℝ≥0∞} (ha:Measurable a) (hRow:ρ.fst=ν.withDensity a)
    {f:X→ℝ≥0∞} (hf:Measurable f) :
    Measure.map Prod.fst (ρ.withDensity (f∘Prod.snd))=ν.withDensity (jointSlicedAction ρ B a f) := by
  have h := jointOutputSlice_sum ρ B hB hDis hCover
  have he : ρ.withDensity (f∘Prod.snd)=Measure.sum
      (fun i=>(jointOutputSlice ρ B i).withDensity (f∘Prod.snd)) := by
    conv_lhs => rw [←h]
    exact withDensity_sum _ _
  rw [he,Measure.map_sum measurable_fst.aemeasurable]
  have hSlice (i:ℕ) :
      Measure.map Prod.fst ((jointOutputSlice ρ B i).withDensity (f∘Prod.snd))=
        ν.withDensity (jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f) :=
    actual_joint_conditional_density _ ν (ha.indicator (hB i)) (jointOutputSlice_row ρ ν B hB hRow i) hf
  simp_rw [hSlice]
  unfold jointSlicedAction
  have hM (i:ℕ):Measurable (jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f) :=
    jointConditionalAction_measurable _ (ha.indicator (hB i)) hf
  have he:(fun y=>∑'i,jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y)=
      ∑'i,jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f:=by
    funext y
    exact ENNReal.tsum_apply.symm
  rw [he]
  exact (withDensity_tsum (μ:=ν) hM).symm

lemma jointConditionalAction_slice_zero (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)] (a:Y→ℝ≥0∞) (f:X→ℝ≥0∞)
    (i:ℕ) {y:Y} (hy:y∉B i) :
    jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y=0 := by
  simp [jointConditionalAction,hy]

lemma jointSlicedAction_power (ρ:Measure (Y×X)) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hDis:Pairwise (Disjoint on B)) (hCover:⋃i,B i=univ)
    (a:Y→ℝ≥0∞) (f:X→ℝ≥0∞) {p:ℝ} (hp:0<p) (y:Y) :
    (jointSlicedAction ρ B a f y)^p=
      ∑'i,(jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y)^p := by
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover.symm ▸ (mem_univ y))
  have hZ (i:ℕ) (hi:i≠j) :
      jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y=0 :=
    jointConditionalAction_slice_zero ρ B a f i
      (fun h=>Set.disjoint_left.mp (hDis hi) h hj)
  unfold jointSlicedAction
  rw [tsum_eq_single j hZ,tsum_eq_single j (fun i hi=>by rw [hZ i hi,ENNReal.zero_rpow_of_pos hp])]

theorem actual_sliced_joint_energy (ρ:Measure (Y×X)) (ν:Measure Y) (B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)] (hB:∀i,MeasurableSet (B i))
    (hDis:Pairwise (Disjoint on B)) (hCover:⋃i,B i=univ)
    {a:Y→ℝ≥0∞} (ha:Measurable a) (hRow:ρ.fst=ν.withDensity a)
    {p:ℝ} (hp:1<p) {f:X→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻ y,(jointSlicedAction ρ B a f y)^p ∂ν)≤
      ∫⁻ w,a w.1^(p-1)*f w.2^p ∂ρ := by
  let D (i:ℕ):=jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f
  have hD (i:ℕ):Measurable (D i) := jointConditionalAction_measurable _ (ha.indicator (hB i)) hf
  simp_rw [jointSlicedAction_power ρ B hDis hCover a f (zero_lt_one.trans hp)]
  change (∫⁻y,∑'i,(D i y)^p∂ν)≤_
  rw [lintegral_tsum (fun i=>((hD i).pow_const p).aemeasurable)]
  let H (w:Y×X):=a w.1^(p-1)*f w.2^p
  have hh (i:ℕ) : (∫⁻ y,(D i y)^p ∂ν)≤∫⁻w,H w ∂jointOutputSlice ρ B i := by
    apply (actual_joint_conditional_energy (jointOutputSlice ρ B i) ν (ha.indicator (hB i))
      (jointOutputSlice_row ρ ν B hB hRow i) hp hf).trans_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_fst (hB i))] with w hw
    unfold H
    rw [indicator_of_mem (show w.1∈B i from hw)]
  apply (ENNReal.tsum_le_tsum hh).trans_eq
  rw [←lintegral_sum_measure,jointOutputSlice_sum ρ B hB hDis hCover]

end Caloric.Actual
