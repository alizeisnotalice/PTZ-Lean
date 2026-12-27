import Caloric.ActualStaticPairExit

/-! Actual static endpoint-labelled time laws and their measures.
The proof transfers the previously proved physical pathwise identities,
including reflection, not merely formal, scalar density formulas. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def staticPairLaw (a b y:ℝ) (z:SpaceTime 1) : Measure ℝ :=
  Measure.map (fun p=>(staticPairTime a b z p).toReal)
    ((wienerMeasure 1).restrict {p|staticPairTime a b z p≠⊤∧staticPairEnd a b z p=y})

theorem actual_map_restrict_ae_congr {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P:Measure α} {E F:Set α} {f g:α→β} (hE:E=ᵐ[P]F) (hf:f=ᵐ[P]g) :
    Measure.map f (P.restrict E)=Measure.map g (P.restrict F) := by
  rw [Measure.restrict_congr_set hE]
  exact Measure.map_congr (hf.filter_mono ae_restrict_le)

theorem staticPairLaw_inside_right {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    staticPairLaw a b b z=intervalRightTimeLaw a b z := by
  unfold staticPairLaw intervalRightTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [staticPairTime_inside hz] with p hp
    simp [hp.1,hp.2]
  · exact (staticPairTime_inside hz).mono (fun p hp=>congrArg ENNReal.toReal hp.1)

theorem staticPairLaw_inside_left {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    staticPairLaw a b a z=intervalLeftTimeLaw a b z := by
  unfold staticPairLaw intervalLeftTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [staticPairTime_inside hz] with p hp
    simp [hp.1,hp.2]
  · exact (staticPairTime_inside hz).mono (fun p hp=>congrArg ENNReal.toReal hp.1)

theorem staticPairLaw_left_exterior {a b:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:z.1 0<a) :
    staticPairLaw a b a z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (a-z.1 0) := by
  unfold staticPairLaw rayHitTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [staticPairTime_left_exterior hab hz] with p hp
    simp [hp.1,hp.2,finiteExitSet]
  · exact (staticPairTime_left_exterior hab hz).mono (fun p hp=>congrArg ENNReal.toReal hp.1)

theorem staticPairLaw_left_exterior_other {a b y:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:z.1 0<a) (hy:y≠a) : staticPairLaw a b y z=0 := by
  have hE : {p|staticPairTime a b z p≠⊤∧staticPairEnd a b z p=y} =ᵐ[wienerMeasure 1] (∅:Set (SpatialPath 1)) := by
    filter_upwards [staticPairTime_left_exterior hab hz] with p hp
    simp [hp.2,Ne.symm hy]
  unfold staticPairLaw
  rw [Measure.restrict_congr_set hE,Measure.restrict_empty,Measure.map_zero]

theorem staticPairLaw_reflect (a b y:ℝ) (z:SpaceTime 1) :
    staticPairLaw a b y z=staticPairLaw (-b) (-a) (-y) (-z.1,z.2) := by
  let P := wienerMeasure 1
  let F (p:SpatialPath 1) := -p
  let A := {p:SpatialPath 1|staticPairTime a b z p≠⊤∧staticPairEnd a b z p=y}
  let A' := {p:SpatialPath 1|staticPairTime (-b) (-a) (-z.1,z.2) p≠⊤∧
    staticPairEnd (-b) (-a) (-z.1,z.2) p= -y}
  let τ (p:SpatialPath 1) := (staticPairTime a b z p).toReal
  let τ' (p:SpatialPath 1) := (staticPairTime (-b) (-a) (-z.1,z.2) p).toReal
  have hJ' := (staticPairTime_joint_measurable (-b) (-a)).comp
    (measurable_const.prodMk measurable_id : Measurable (fun p:SpatialPath 1=>((-z.1,z.2),p)))
  have hX' := (staticPairEnd_joint_measurable (-b) (-a)).comp
    (measurable_const.prodMk measurable_id : Measurable (fun p:SpatialPath 1=>((-z.1,z.2),p)))
  have hA' : MeasurableSet A' := (measurableSet_eq_fun hJ' measurable_const).compl.inter
    (measurableSet_eq_fun hX' measurable_const)
  have he : F ⁻¹' A'=A := by
    ext p
    simp [F,A,A',staticPairTime_reflect,staticPairEnd_reflect]
  have hF : Measurable F := spatialPath_neg_measurable
  have hτ' : Measurable τ' := ENNReal.measurable_toReal.comp hJ'
  have hm : Measure.map F P=P := actual_wiener_neg (wienerLaw_actual 1)
  change Measure.map τ (P.restrict A)=Measure.map τ' (P.restrict A')
  calc
    _=Measure.map (τ' ∘ F) (P.restrict A) := by
      congr 1
      funext p
      exact congrArg ENNReal.toReal (staticPairTime_reflect a b z p).symm
    _=Measure.map τ' (Measure.map F (P.restrict A)) := (Measure.map_map hτ' hF).symm
    _=Measure.map τ' ((Measure.map F P).restrict A') := by rw [Measure.restrict_map hF hA',he]
    _=_ := by rw [hm]

theorem staticPairLaw_right_exterior {a b:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:b<z.1 0) :
    staticPairLaw a b b z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (z.1 0-b) := by
  rw [staticPairLaw_reflect]
  have hz' : (-z.1:Spatial 1) 0< -b := by simpa using neg_lt_neg hz
  rw [staticPairLaw_left_exterior (a:=-b) (b:=-a) (neg_lt_neg hab) hz']
  congr 1
  simp;ring

theorem staticPairLaw_right_exterior_other {a b y:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:b<z.1 0) (hy:y≠b) : staticPairLaw a b y z=0 := by
  rw [staticPairLaw_reflect]
  exact staticPairLaw_left_exterior_other (neg_lt_neg hab)
    (by simpa using neg_lt_neg hz) (fun h=>hy (neg_inj.mp h))

theorem staticPairLaw_measurable (a b y:ℝ) : Measurable (staticPairLaw a b y) := by
  let P := wienerMeasure 1
  let J (w:SpaceTime 1×SpatialPath 1) := staticPairTime a b w.1 w.2
  let E (w:SpaceTime 1×SpatialPath 1) := staticPairEnd a b w.1 w.2
  have hJ : Measurable J := staticPairTime_joint_measurable a b
  have hE : Measurable E := staticPairEnd_joint_measurable a b
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let U : Set (SpaceTime 1×SpatialPath 1) := {w|(J w).toReal∈B∧J w≠⊤∧E w=y}
  have hU : MeasurableSet U := ((ENNReal.measurable_toReal.comp hJ) hB).inter
    ((measurableSet_eq_fun hJ measurable_const).compl.inter
      (measurableSet_eq_fun hE measurable_const))
  have he : (fun z=>staticPairLaw a b y z B)=(fun z=>P (Prod.mk z ⁻¹' U)) := by
    funext z
    unfold staticPairLaw
    have hh : Measurable (fun p:SpatialPath 1=>(staticPairTime a b z p).toReal) := by
      unfold staticPairTime
      exact ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (staticPairDomain_open a b) z)
    rw [Measure.map_apply hh hB,Measure.restrict_apply (hh hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left hU

def staticPairRightDensity (a b:ℝ) (z:SpaceTime 1) (t:ℝ) : ℝ≥0∞ :=
  if b<z.1 0 then ENNReal.ofReal (rayDensity (z.1 0-b) t)
  else if a<z.1 0∧z.1 0<b then pocketRightSafe a b z t
  else 0

def staticPairLeftDensity (a b:ℝ) (z:SpaceTime 1) (t:ℝ) : ℝ≥0∞ :=
  if z.1 0<a then ENNReal.ofReal (rayDensity (a-z.1 0) t)
  else if a<z.1 0∧z.1 0<b then pocketLeftSafe a b z t
  else 0

theorem joint_rayDensity_measurable :
    Measurable (fun w:ℝ×ℝ=>ENNReal.ofReal (rayDensity w.1 w.2)) := by
  unfold rayDensity
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const)

theorem staticPairRightDensity_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×ℝ=>staticPairRightDensity a b w.1 w.2) := by
  have hX : Measurable (fun w:SpaceTime 1×ℝ=>w.1.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp
      (measurable_fst.comp measurable_fst)
  unfold staticPairRightDensity
  exact Measurable.ite (measurableSet_lt measurable_const hX)
    (joint_rayDensity_measurable.comp ((hX.sub_const b).prodMk measurable_snd))
    (Measurable.ite ((measurableSet_lt measurable_const hX).inter (measurableSet_lt hX measurable_const))
      (pocketRightSafe_measurable a b) measurable_const)

theorem staticPairLeftDensity_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×ℝ=>staticPairLeftDensity a b w.1 w.2) := by
  have hX : Measurable (fun w:SpaceTime 1×ℝ=>w.1.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp
      (measurable_fst.comp measurable_fst)
  unfold staticPairLeftDensity
  exact Measurable.ite (measurableSet_lt hX measurable_const)
    (joint_rayDensity_measurable.comp ((measurable_const.sub hX).prodMk measurable_snd))
    (Measurable.ite ((measurableSet_lt measurable_const hX).inter (measurableSet_lt hX measurable_const))
      (pocketLeftSafe_measurable a b) measurable_const)

theorem staticPairRightDensity_actual {a b:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:z∈staticPairDomain a b) :
    volume.withDensity (staticPairRightDensity a b z)=staticPairLaw a b b z := by
  by_cases hR:b<z.1 0
  · unfold staticPairRightDensity
    simp only [if_pos hR]
    rw [staticPairLaw_right_exterior hab hR,
      actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hR)]
  · by_cases hL:z.1 0<a
    · have hn : ¬(a<z.1 0∧z.1 0<b) := fun h=>h.1.not_ge hL.le
      unfold staticPairRightDensity
      simp only [if_neg hR,if_neg hn,withDensity_zero]
      rw [staticPairLaw_left_exterior_other hab hL hab.ne']
      change volume.withDensity (0:ℝ→ℝ≥0∞)=0
      exact withDensity_zero
    · have hz' : z∈intervalDomain a b := ⟨lt_of_le_of_ne (le_of_not_gt hL) hz.1.symm,
        lt_of_le_of_ne (le_of_not_gt hR) hz.2⟩
      unfold staticPairRightDensity
      have hBoth : a<z.1 0∧z.1 0<b := hz'
      simp only [if_neg hR,if_pos hBoth]
      rw [pocketRightSafe_exact hz',staticPairLaw_inside_right hz']

theorem staticPairLeftDensity_actual {a b:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:z∈staticPairDomain a b) :
    volume.withDensity (staticPairLeftDensity a b z)=staticPairLaw a b a z := by
  by_cases hL:z.1 0<a
  · unfold staticPairLeftDensity
    simp only [if_pos hL]
    rw [staticPairLaw_left_exterior hab hL,
      actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hL)]
  · by_cases hR:b<z.1 0
    · have hn : ¬(a<z.1 0∧z.1 0<b) := fun h=>h.2.not_ge hR.le
      unfold staticPairLeftDensity
      simp only [if_neg hL,if_neg hn,withDensity_zero]
      rw [staticPairLaw_right_exterior_other hab hR hab.ne]
      change volume.withDensity (0:ℝ→ℝ≥0∞)=0
      exact withDensity_zero
    · have hz' : z∈intervalDomain a b := ⟨lt_of_le_of_ne (le_of_not_gt hL) hz.1.symm,
        lt_of_le_of_ne (le_of_not_gt hR) hz.2⟩
      unfold staticPairLeftDensity
      have hBoth : a<z.1 0∧z.1 0<b := hz'
      simp only [if_neg hL,if_pos hBoth]
      rw [pocketLeftSafe_exact hz',staticPairLaw_inside_left hz']

end Caloric.Actual
