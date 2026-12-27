import Caloric.ActualStaticPhaseRestart

/-! Actual static phase output law from the true killed positions via
deterministic full-future Wiener Markov, using a fixed restart time.
No moving-point evaluation of an a.e. Radon–Nikodym representative. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def phaseGroupHitTest (Ω:Set (SpaceTime 1))(U:Set (Spatial 1))(s:ℝ)(x:Spatial 1)
    (u v:ℝ≥0)(g:ℝ→ℝ≥0∞)(p:SpatialPath 1):ℝ≥0∞ := by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  exact if (u:ℝ≥0∞)<τ∧τ≤((u+v:ℝ≥0):ℝ≥0∞)∧(exitPoint .forward Ω (x,timeMake s) p).1∈U
  then g (τ.toReal-(u:ℝ)) else 0

lemma phaseGroupHitTest_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){U:Set (Spatial 1)}
    (hU:MeasurableSet U)(s:ℝ)(x:Spatial 1)(u v:ℝ≥0){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    Measurable (phaseGroupHitTest Ω U s x u v g) := by
  let τ:=exitTime .forward Ω (x,timeMake s)
  have hτ:Measurable τ:=exitTime_measurable hΩ _
  have hX:Measurable (fun p=>(exitPoint .forward Ω (x,timeMake s) p).1):=(exitPoint_measurable hΩ _).fst
  classical
  unfold phaseGroupHitTest
  exact Measurable.ite ((measurableSet_lt measurable_const hτ).inter
    ((measurableSet_le hτ measurable_const).inter (hX hU))) (hg.comp (hτ.ennreal_toReal.sub measurable_const)) measurable_const

lemma staticGroupTest_joint_measurable {C U:Set (Spatial 1)}(hC:IsClosed C)(hU:MeasurableSet U)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g):Measurable (fun w:Spatial 1×SpatialPath 1=>staticGroupTest C U w.1 g w.2) := by
  classical
  let F (w:Spatial 1×SpatialPath 1):SpaceTime 1×SpatialPath 1:=((w.1,timeMake 0),w.2)
  let T (w:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=renewalCompactReturnTime C w.1 w.2
  let X (w:Spatial 1×SpatialPath 1):Spatial 1:=staticContactPoint C w.1 w.2
  have hF:Measurable F:=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hT:Measurable T:=renewalCompactReturnTime_joint_measurable hC
  have hTF:Measurable (T∘F):=hT.comp hF
  have hX:Measurable X:=staticContactPoint_measurable hC
  change Measurable (fun w=>if (T∘F) w≠⊤∧X w∈U then g ((T∘F) w).toReal else 0)
  exact Measurable.ite ((measurableSet_eq_fun hTF measurable_const).compl.inter (hX hU))
    (hg.comp (ENNReal.measurable_toReal.comp hTF)) measurable_const

/-- The original actual phase output integrand is dominated by the
genuine static contacted label, with exactly the relative time. -/
lemma actual_phaseGroupHitTest_le {C:Set (Spatial 1)}(hC:IsClosed C)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(U:Set (Spatial 1))(s:ℝ)(x:Spatial 1)(u v:ℝ≥0)
    (p:SpatialPath 1)(g:ℝ→ℝ≥0∞)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈C):
    phaseGroupHitTest Ω U s x u v g p≤
      strictSurvivalWeight .forward Ω s u (x,p)*
        staticGroupTest C U (physicalPos x u p) g (spatialPathShift u p) := by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  let σ:=renewalCompactReturnTime C (physicalPos x u p,timeMake 0) (spatialPathShift u p)
  unfold phaseGroupHitTest
  change (if (u:ℝ≥0∞)<τ∧τ≤((u+v:ℝ≥0):ℝ≥0∞)∧(exitPoint .forward Ω (x,timeMake s) p).1∈U
    then g (τ.toReal-(u:ℝ)) else 0)≤_
  split_ifs with h
  · have hτf:=ne_top_of_le_ne_top ENNReal.coe_ne_top h.2.1
    obtain ⟨he,hAdd⟩:=actual_static_phase_first_time hC hΩ x s u v p hPhase h.1
    have hσf:σ≠⊤:=ne_top_of_le_ne_top ENNReal.coe_ne_top (he.mp h.2.1)
    have hX:=actual_static_phase_output_point hC hΩ x s u v p hPhase h.1 h.2.1
    have hXu:staticContactPoint C (physicalPos x u p) (spatialPathShift u p)∈U:=hX ▸ h.2.2
    have hAdd' : τ=(u:ℝ≥0∞)+σ := hAdd h.2.1
    have hTime:τ.toReal-(u:ℝ)=σ.toReal := by
      rw [hAdd',ENNReal.toReal_add ENNReal.coe_ne_top hσf,ENNReal.coe_toReal]
      ring
    unfold strictSurvivalWeight staticGroupTest
    rw [if_pos h.1,if_pos ⟨hσf,hXu⟩,one_mul,hTime]
  · exact zero_le

lemma killed_position_outside_static_phase {C:Set (Spatial 1)}(hC:IsClosed C){Ω:Set (SpaceTime 1)}
    (hΩ:IsOpen Ω)(s:ℝ)(x:Spatial 1)(u:ℝ≥0)
    (hPhase:∀y:Spatial 1,(y,timeMake (s+(u:ℝ)))∉Ω↔y∈C):
    ∀ᵐy∂killedPositionLaw .forward Ω ((x,timeMake s),u),y∉C := by
  rw [ae_iff]
  simp only [not_not]
  change killedPositionLaw .forward Ω ((x,timeMake s),u) C=0
  unfold killedPositionLaw
  rw [Measure.map_apply (physicalPos_variable_measurable x measurable_const) hC.measurableSet,
    Measure.restrict_apply ((physicalPos_variable_measurable x measurable_const) hC.measurableSet)]
  have hEmpty:(physicalPos x u ⁻¹' C)∩{p:SpatialPath 1|(u:ℝ≥0∞)<exitTime .forward Ω (x,timeMake s) p}=∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨hp,hs⟩
    exact ((hPhase (physicalPos x u p)).2 hp) ((strictSurvives_iff hΩ .forward s u x p).1 hs u le_rfl)
  rw [hEmpty,measure_empty]

/-- True actual post-restart output dominated by integral of the
exact static contact envelope against the true surviving state law.
This is a statement on all nonnegative Borel measurable tests. -/
theorem actual_phase_contact_bound {C:Set (Spatial 1)}(hC:IsCompact C)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    {U:Set (Spatial 1)}(hU:MeasurableSet U)(s:ℝ)(x:Spatial 1)(u v:ℝ≥0)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈C):
    (∫⁻p,phaseGroupHitTest Ω U s x u v g p∂wienerMeasure 1)≤
      ∫⁻y,(∫⁻r,staticGroupEnvelope U y r*g r)∂killedPositionLaw .forward Ω ((x,timeMake s),u) := by
  let P:=wienerMeasure 1
  let z:SpaceTime 1:=(x,timeMake s)
  let S:Set (SpatialPath 1):={p | (u:ℝ≥0∞)<exitTime .forward Ω z p}
  let A:=(pastHitEvent .forward Ω z u)ᶜ
  let R:=P.restrict S
  let frame(p:SpatialPath 1):=actualFrame x p u
  let state(p:SpatialPath 1):=actualState x p u
  let G (w:Spatial 1×SpatialPath 1):=staticGroupTest C U w.1 g w.2
  let J (w:StopFrame 1):Spatial 1×SpatialPath 1:=(w.1.2,w.2)
  let F := G∘J
  let H (y:Spatial 1):=∫⁻p,G (y,p)∂P
  have hA:MeasurableSet A:=(pastHitEvent_measurable .forward Ω z u).compl
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hState:Measurable state:=(actualState_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  have hFrame:Measurable frame:=(actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  have hG:Measurable G:=staticGroupTest_joint_measurable hC.isClosed hU hg
  have hJ:Measurable J:=measurable_fst.snd.prodMk measurable_snd
  have hF:Measurable F:=hG.comp hJ
  have hH:Measurable H:=hG.lintegral_prod_right'
  have hR:S=coordPast u ⁻¹' A:=strictSurvival_past_set .forward hΩ hΩc z u
  have hMark:Measure.map frame R=(Measure.map state R).prod P := by
    unfold R P;rw [hR]
    exact deterministic_full_frame_law (wienerLaw_actual 1) x u hA
  calc
    _≤∫⁻p,strictSurvivalWeight .forward Ω s u (x,p)*staticGroupTest C U (physicalPos x u p) g (spatialPathShift u p)∂P :=
      lintegral_mono (fun p=>actual_phaseGroupHitTest_le hC.isClosed hΩ U s x u v p g hPhase)
    _=∫⁻p,F (frame p)∂R:=by
      unfold R;rw [←lintegral_indicator hS]
      apply lintegral_congr
      intro p
      by_cases hp:p∈S
      · rw [indicator_of_mem hp];unfold F G J frame actualFrame actualState strictSurvivalWeight
        change (u:ℝ≥0∞)<exitTime .forward Ω (x,timeMake s) p at hp
        simp [hp]
      · rw [indicator_of_notMem hp]
        unfold strictSurvivalWeight
        change ¬(u:ℝ≥0∞)<exitTime .forward Ω (x,timeMake s) p at hp
        simp [hp]
    _=∫⁻w,H w.2∂Measure.map state R := by
      rw [←lintegral_map hF hFrame,hMark,lintegral_prod _ hF.aemeasurable]
      rfl
    _=∫⁻y,H y∂killedPositionLaw .forward Ω ((x,timeMake s),u):=by
      change (∫⁻w,(H∘Prod.snd) w∂Measure.map state R)=_
      rw [lintegral_map (hH.comp measurable_snd) hState]
      unfold killedPositionLaw
      rw [lintegral_map hH (physicalPos_variable_measurable x measurable_const)]
      rfl
    _≤_ := by
      apply lintegral_mono_ae
      have hY:=killed_position_outside_static_phase hC.isClosed hΩ s x u (fun y=>by simpa using hPhase 0 (by positivity) y)
      filter_upwards [hY] with y hy
      exact actual_static_group_density_bound hC hU hy hg

end Caloric.Actual
