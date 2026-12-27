import Caloric.ActualCountableObstacleExit
import Caloric.ActualJointExit

/-! Source bounded-strip transfer: a genuine first hit of the
open remainder that lies in an active open neighborhood is a
first hit of the full uncut obstacle after some rational elapsed
time. The deterministic full frame law transfers its null event.
No global comparison of different cut exit laws is asserted.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1700000

theorem actual_exitPoint_joint_measurable {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    Measurable (fun w:SpaceTime n×SpatialPath n=>exitPoint c Ω w.1 w.2):=by
  unfold exitPoint
  exact (actual_trajectory_all_continuous c).measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp (actual_exitTime_joint_measurable hΩ)))

/-- At any fixed elapsed time, if each legitimate exterior
origin has zero future hit law on E, then the genuine fresh
future hit event is null, without imposing survival before
that time. -/
theorem actual_local_future_null {n:ℕ}(c:Clock){U:Set (SpaceTime n)}(hU:IsOpen U)
    (z:SpaceTime n)(u:ℝ≥0){E:Set (SpaceTime n)}(hE:MeasurableSet E)
    (hNull:∀y∈U,caloricMeasure (wienerMeasure n) c U y E=0):
    wienerMeasure n {p|trajectory c z p u∈U∧
      exitTime c U (trajectory c z p u) (spatialPathShift u p)≠⊤∧
      exitPoint c U (trajectory c z p u) (spatialPathShift u p)∈E}=0:=by
  let P:=wienerMeasure n
  let F(p:SpatialPath n):=actualFrame z.1 p u
  let V(p:SpatialPath n):=actualState z.1 p u
  let J(w:StopFrame n):SpaceTime n×SpatialPath n:=((w.1.2,timeMake (clockTime c (timeValue z.2) u)),w.2)
  have hF:Measurable F:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hJ:Measurable J:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  let A:Set (StopFrame n):={w|(J w).1∈U∧exitTime c U (J w).1 (J w).2≠⊤∧exitPoint c U (J w).1 (J w).2∈E}
  have hA:MeasurableSet A:=(hJ.fst hU.measurableSet).inter
    (((((actual_exitTime_joint_measurable hU).comp hJ) (measurableSet_singleton _)).compl).inter
      (((actual_exitPoint_joint_measurable hU).comp hJ) hE))
  have hFrame:Measure.map F P=(Measure.map V P).prod (wienerMeasure n):=by
    simpa [F,V,P] using deterministic_full_frame_law (wienerLaw_actual n) z.1 u (A:=univ) MeasurableSet.univ
  have he:{p|trajectory c z p u∈U∧exitTime c U (trajectory c z p u) (spatialPathShift u p)≠⊤∧
      exitPoint c U (trajectory c z p u) (spatialPathShift u p)∈E}=F⁻¹' A:=by
    ext p
    change _↔(J (F p)).1∈U∧exitTime c U (J (F p)).1 (J (F p)).2≠⊤∧exitPoint c U (J (F p)).1 (J (F p)).2∈E
    rfl
  rw [he,←Measure.map_apply hF hA,hFrame,Measure.prod_apply hA]
  have hSection:∀v:StopState n,wienerMeasure n (Prod.mk v ⁻¹' A)=0:=by
    intro v
    let y:SpaceTime n:=(v.2,timeMake (clockTime c (timeValue z.2) u))
    by_cases hy:y∈U
    · have he:Prod.mk v ⁻¹' A=finiteExitTarget c U y E:=by
        ext p
        change (y∈U∧exitTime c U y p≠⊤∧exitPoint c U y p∈E)↔_
        simp [hy,finiteExitTarget]
      rw [he,←caloricMeasure_finiteExitTarget _ c hU y hE]
      exact hNull y hy
    · have he:Prod.mk v ⁻¹' A=∅:=by ext p;change (_∧_)↔False;simp [J,A,y,hy]
      rw [he,measure_empty]
  simp_rw [hSection,lintegral_zero]

/-- Exit equality on a true local active interval. Before its
endpoint the original path remains in Ω, and within V the
full open domain U contains Ω inside V, and the terminal hit lies outside U. The first U-exit of the
shifted future is exactly the original endpoint. -/
theorem actual_local_shifted_exit {n:ℕ}(c:Clock){Ω U V:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hU:IsOpen U)(z:SpaceTime n)(p:SpatialPath n)
    (hFin:exitTime c Ω z p≠⊤){u:ℝ≥0}(hu:u<(exitTime c Ω z p).toNNReal)
    (hPre:∀y∈V,y∈Ω→y∈U)
    (hEnd:exitPoint c Ω z p∉U)
    (hV:∀t∈Icc u (exitTime c Ω z p).toNNReal,trajectory c z p t∈V):
    let y:=trajectory c z p u
    let q:=spatialPathShift u p
    y∈U∧exitTime c U y q≠⊤∧exitPoint c U y q=exitPoint c Ω z p:=by
  intro y q
  let T:=(exitTime c Ω z p).toNNReal
  let v:=T-u
  have hT:(T:ℝ≥0∞)=exitTime c Ω z p:=ENNReal.coe_toNNReal hFin
  have huT:u+v=T:=add_tsub_cancel_of_le hu.le
  have hyV:y∈V:=hV u ⟨le_rfl,hu.le⟩
  have hyΩ:y∈Ω:=trajectory_before_exit_mem hΩ (by rw [←hT];exact_mod_cast hu)
  have hy:y∈U:=hPre y hyV hyΩ
  have hTnot:trajectory c z p T∉U:=hEnd
  have hvHit:v∈hitTimes c U y q:=by
    change trajectory c y q v∉U
    rw [show trajectory c y q v=trajectory c z p T by rw [←actual_trajectory_restart,huT]]
    exact hTnot
  have hF:exitTime c U y q≠⊤:=(exitTime_ne_top_iff _ _ _ _).2 ⟨v,hvHit⟩
  have hLe:(exitTime c U y q).toNNReal≤v:=(exitTime_isLeast hU hF).2 hvHit
  have hGe:v≤(exitTime c U y q).toNNReal:=by
    by_contra! hlt
    let r:=(exitTime c U y q).toNNReal
    have hLt:u+r<T:=by rw [←huT];exact add_lt_add_right hlt _
    have hRV:=hV (u+r) ⟨by exact le_add_of_nonneg_right (show 0≤r from bot_le),hLt.le⟩
    have hRΩ:=trajectory_before_exit_mem hΩ (p:=p) (z:=z) (u:=u+r)
      (by rw [←hT];exact_mod_cast hLt)
    have hRU:trajectory c y q r∈U:=by
      rw [←actual_trajectory_restart]
      exact hPre _ hRV hRΩ
    exact (exitTime_isLeast hU hF).1 hRU
  have hEq:(exitTime c U y q).toNNReal=v:=le_antisymm hLe hGe
  refine ⟨hy,hF,?_⟩
  unfold exitPoint
  rw [hEq,←actual_trajectory_restart,huT]

/-- Null hits in one open active neighborhood. The rational
time is selected pathwise only to embed into a countable
union of *fixed-time* genuine Markov events. -/
theorem actual_local_obstacle_null {n:ℕ}(c:Clock){Ω U V:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hU:IsOpen U)(hV:IsOpen V){z:SpaceTime n}(hz:z∈Ω)
    (hPre:∀y∈V,y∈Ω→y∈U){E:Set (SpaceTime n)}(hE:MeasurableSet E)
    (hEnd:E⊆Uᶜ)
    (hNull:∀y∈U,caloricMeasure (wienerMeasure n) c U y E=0):
    caloricMeasure (wienerMeasure n) c Ω z (E∩V)=0:=by
  let P:=wienerMeasure n
  let A(q:ℚ):Set (SpatialPath n):=
    let u:=Real.toNNReal (q:ℝ)
    {p|trajectory c z p u∈U∧exitTime c U (trajectory c z p u) (spatialPathShift u p)≠⊤∧
      exitPoint c U (trajectory c z p u) (spatialPathShift u p)∈E}
  have hA:∀q,P (A q)=0:=fun q=>actual_local_future_null c hU z (Real.toNNReal (q:ℝ)) hE hNull
  have hUnion:P (⋃q:ℚ,A q)=0:=measure_iUnion_null hA
  rw [caloricMeasure_finiteExitTarget _ c hΩ z (hE.inter hV.measurableSet)]
  apply le_antisymm _ zero_le
  refine (measure_mono_ae (μ:=P) (s:=finiteExitTarget c Ω z (E∩V)) (t:=⋃q:ℚ,A q) ?_).trans_eq hUnion
  filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp hHit
  obtain ⟨hFin,hEhit,hVhit⟩:=hHit
  let T:ℝ≥0:=(exitTime c Ω z p).toNNReal
  have hT:0<T:=ENNReal.toNNReal_pos (exitTime_pos_of_start_inside hΩ hz hp).ne' hFin
  have hOpen:IsOpen (trajectory c z p ⁻¹' V):=hV.preimage (continuous_trajectory c z p)
  have hMem:T∈trajectory c z p ⁻¹' V:=hVhit
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMem)
  have hTR:0<(T:ℝ):=hT
  obtain ⟨q,hq,hqT⟩:=exists_rat_btwn (max_lt hTR (show (T:ℝ)-ε<(T:ℝ) by linarith))
  have hq0:0<(q:ℝ):=(le_max_left _ _).trans_lt hq
  let u:=Real.toNNReal (q:ℝ)
  have huR:(u:ℝ)=(q:ℝ):=Real.coe_toNNReal _ hq0.le
  have hu:u<T:=by exact_mod_cast (show (u:ℝ)<T by simpa [huR] using hqT)
  have hLocal:∀t∈Icc u T,trajectory c z p t∈V:=by
    intro t ht
    apply hBall
    change dist t T<ε
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ht.2))]
    have hlo:(u:ℝ)≤t:=by exact_mod_cast ht.1
    linarith [((le_max_right (0:ℝ) ((T:ℝ)-ε)).trans_lt hq)]
  obtain ⟨hy,hF,hEq⟩:=actual_local_shifted_exit c hΩ hU z p hFin hu hPre (hEnd hEhit) hLocal
  refine mem_iUnion.mpr ⟨q,hy,hF,?_⟩
  rwa [hEq]

/-- Actual null target in the intersection of an active open
neighborhood and the full uncut obstacle. Other obstacles may
overlap it: only local inclusion Ω∩V⊆U is needed, not equality. -/
theorem actual_local_cut_obstacle_null {n:ℕ}(c:Clock){Ω V D:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hV:IsOpen V)(hD:IsClosed D){z:SpaceTime n}(hz:z∈Ω)
    (hLocal:Ω∩V⊆Dᶜ){E:Set (SpaceTime n)}(hE:MeasurableSet E)
    (hNull:∀y∉D,caloricMeasure (wienerMeasure n) c Dᶜ y E=0):
    caloricMeasure (wienerMeasure n) c Ω z (E∩D∩V)=0:=by
  apply actual_local_obstacle_null c hΩ hD.isOpen_compl hV hz
    (fun y hyV hyΩ=>hLocal ⟨hyΩ,hyV⟩) (hE.inter hD.measurableSet) (fun y hy=>not_not_intro hy.2)
  intro y hy
  exact measure_mono_null inter_subset_left (hNull y hy)

end Caloric.Actual
