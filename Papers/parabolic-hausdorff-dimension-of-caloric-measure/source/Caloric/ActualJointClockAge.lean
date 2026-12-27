import Caloric.ActualClosedAgeWeight

/-! Borel actual capped age on the joint environment × time space.
The infimum ranges over the actual clock endpoint indices, including
coincident endpoints, so no environment-dependent measurable choice
of a last merged endpoint is required. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Real

variable {N:ℕ} {W:Type*}[MeasurableSpace W]

def jointListOpen (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(z:W×ℝ):Prop :=
  z.2∈listWindowOpen len (u z.1)

lemma jointListOpen_measurableSet (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Measurable (fun w=>u w k i)):
    MeasurableSet {z:W×ℝ|jointListOpen len u z} := by
  have he:{z:W×ℝ|jointListOpen len u z}=
      ⋃k:Fin N,⋃i:ℤ,{z:W×ℝ|u z.1 k i<z.2∧z.2<u z.1 k i+len k} := by
    ext z;unfold jointListOpen listWindowOpen clockOpenWindows;simp
  rw [he]
  exact MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun i=>
    (measurableSet_lt ((hu k i).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (((hu k i).comp measurable_fst).add_const _))

def jointListSwitch (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(z:W×ℝ):Prop :=
  z.2∈listWindowStarts (u z.1) ∪ listWindowEnds len (u z.1)

lemma jointListSwitch_measurableSet (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Measurable (fun w=>u w k i)):
    MeasurableSet {z:W×ℝ|jointListSwitch len u z} := by
  have he:{z:W×ℝ|jointListSwitch len u z}=
      (⋃k:Fin N,⋃i:ℤ,{z:W×ℝ|u z.1 k i=z.2}) ∪
      (⋃k:Fin N,⋃i:ℤ,{z:W×ℝ|u z.1 k i+len k=z.2}) := by
    ext z;unfold jointListSwitch listWindowStarts listWindowEnds;simp
  rw [he]
  exact (MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun i=>
    measurableSet_eq_fun ((hu k i).comp measurable_fst) measurable_snd).union
      (MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun i=>
        measurableSet_eq_fun (((hu k i).comp measurable_fst).add_const _) measurable_snd)

def jointAgeCandidate (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(k:Fin N)(i:ℤ)(z:W×ℝ):ℝ≥0∞ := by
  classical
  let a:=u z.1 k i+len k
  exact if a≤z.2∧¬jointListOpen len u (z.1,a) then ENNReal.ofReal (min 1 (z.2-a)) else 1

def jointCappedAge (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(z:W×ℝ):ℝ≥0∞ :=
  min 1 (⨅k:Fin N,⨅i:ℤ,jointAgeCandidate len u k i z)

lemma jointAgeCandidate_measurable (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Measurable (fun w=>u w k i))(k:Fin N)(i:ℤ):
    Measurable (jointAgeCandidate len u k i) := by
  let A (z:W×ℝ):=u z.1 k i+len k
  have hA:Measurable A:=((hu k i).comp measurable_fst).add_const _
  have hO:MeasurableSet {z:W×ℝ|jointListOpen len u (z.1,A z)} :=
    (measurable_fst.prodMk hA) (jointListOpen_measurableSet len u hu)
  unfold jointAgeCandidate
  exact Measurable.ite ((measurableSet_le hA measurable_snd).inter hO.compl)
    (ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_snd.sub hA))) measurable_const

lemma jointCappedAge_measurable (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Measurable (fun w=>u w k i)):Measurable (jointCappedAge len u) := by
  unfold jointCappedAge
  exact measurable_const.min (Measurable.iInf fun k=>Measurable.iInf fun i=>jointAgeCandidate_measurable len u hu k i)

theorem jointCappedAge_eq_last (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(z:W×ℝ)
    {a:ℝ}(ha:a∈mergedClosureTimes len (u z.1))(hat:a≤z.2)
    (hLast:∀b∈mergedClosureTimes len (u z.1),b≤z.2→ b≤a):
    jointCappedAge len u z=ENNReal.ofReal (min 1 (z.2-a)) := by
  have h0:0≤min 1 (z.2-a):=le_min (by norm_num) (sub_nonneg.2 hat)
  unfold jointCappedAge
  apply le_antisymm
  · obtain ⟨k,i,hi⟩:=mem_iUnion.mp ha.1
    apply (min_le_right _ _).trans
    apply (iInf_le _ k).trans
    apply (iInf_le _ i).trans_eq
    unfold jointAgeCandidate jointListOpen
    change u z.1 k i+len k=a at hi
    rw [hi,if_pos ⟨hat,ha.2⟩]
  · apply le_min
    · exact ENNReal.ofReal_le_ofReal (min_le_left _ _) |>.trans_eq ENNReal.ofReal_one
    · apply le_iInf;intro k;apply le_iInf;intro i
      unfold jointAgeCandidate
      dsimp only
      split_ifs with h
      · have hm:u z.1 k i+len k∈mergedClosureTimes len (u z.1):=
          ⟨mem_iUnion.mpr ⟨k,i,rfl⟩,h.2⟩
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (sub_le_sub_left (hLast _ hm h.1) _))
      · exact ENNReal.ofReal_le_ofReal (min_le_left _ _) |>.trans_eq ENNReal.ofReal_one

def jointActualAgeWeight (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(γ:ℝ)(z:W×ℝ):ℝ≥0∞ := by
  classical
  exact if jointListOpen len u z∨jointListSwitch len u z then 0 else
    ENNReal.ofReal (((jointCappedAge len u z).toReal)^(-γ))

lemma jointActualAgeWeight_measurable (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Measurable (fun w=>u w k i))(γ:ℝ):Measurable (jointActualAgeWeight len u γ) := by
  classical
  unfold jointActualAgeWeight
  have hAge:Measurable (fun z:W×ℝ=>(jointCappedAge len u z).toReal) := ENNReal.measurable_toReal.comp (jointCappedAge_measurable len u hu)
  have hR:Measurable (fun t:ℝ=>t^(-γ)) := by fun_prop
  exact Measurable.ite ((jointListOpen_measurableSet len u hu).union (jointListSwitch_measurableSet len u hu))
    measurable_const (ENNReal.measurable_ofReal.comp (hR.comp hAge))

lemma jointActualAgeWeight_finite (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(γ:ℝ)(z:W×ℝ):
    jointActualAgeWeight len u γ z≠⊤ := by
  classical
  unfold jointActualAgeWeight
  split_ifs <;> simp

end Caloric.Actual
