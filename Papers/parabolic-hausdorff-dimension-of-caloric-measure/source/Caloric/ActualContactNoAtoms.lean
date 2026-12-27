import Caloric.ActualFullPhaseRow
import Caloric.ActualCantorNull

/-! The true clock-switch contact law has no mass at any fixed
deterministic time, because the initial state is in the open
chronological domain and every positive deterministic displacement
has the genuine Euclidean heat density, while the contact Cantor set
has Lebesgue measure zero. Then use countable actual switch times. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem actual_contact_time_no_atom {C:Set (Spatial 1)}(hC:MeasurableSet C)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    (hTarget:∀z:SpaceTime 1,z∉Ω→ z.1∈C)
    (s t:ℝ)(x:Spatial 1)(hStart:(x,timeMake s)∈Ω):
    ∀ᵐp∂wienerMeasure 1,exitTime .forward Ω (x,timeMake s) p≠⊤→
      s+(exitTime .forward Ω (x,timeMake s) p).toReal≠t := by
  let τ(p:SpatialPath 1):=exitTime .forward Ω (x,timeMake s) p
  rcases le_or_gt t s with hts|hst
  · filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp hfin he
    have hτ0:0<τ p := by
      by_contra! h
      have hHit:∃u≤(0:ℝ≥0),u∈hitTimes .forward Ω (x,timeMake s) p :=
        (exitTime_le_iff_hit hΩ (x,timeMake s) p 0).mp h
      obtain ⟨u,hu,hout⟩:=hHit
      have hu0:u=0:=le_antisymm hu zero_le
      rw [hu0] at hout
      change trajectory .forward (x,timeMake s) p 0∉Ω at hout
      rw [trajectory_zero _ _ _ hp] at hout
      exact hout hStart
    have hpos:0<(τ p).toReal:=ENNReal.toReal_pos hτ0.ne' hfin
    change s+(τ p).toReal=t at he
    linarith
  · let r:ℝ≥0:=(t-s).toNNReal
    have hr:0<r:=Real.toNNReal_pos.2 (sub_pos.2 hst)
    have hrE:(r:ℝ)=t-s:=Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
    have hLaw:Measure.map (physicalPos x r) (wienerMeasure 1)=
        volume.withDensity (fun y:Spatial 1=>heatWeight (y-x) (r:ℝ)) :=
      freePosition_heatLaw (wienerLaw_actual 1) x hr
    have hNo:∀ᵐp∂wienerMeasure 1,physicalPos x r p∉C := by
      rw [ae_iff]
      simp only [not_not]
      change (wienerMeasure 1) (physicalPos x r ⁻¹' C)=0
      rw [←Measure.map_apply (physicalPos_variable_measurable x measurable_const) hC,hLaw]
      exact (withDensity_absolutelyContinuous _ _) hNull
    filter_upwards [hNo] with p hp hfin he
    change s+(τ p).toReal=t at he
    have hR:(τ p).toNNReal=r := by
      apply NNReal.coe_injective
      rw [ENNReal.coe_toNNReal_eq_toReal,hrE]
      linarith
    have hHit:trajectory .forward (x,timeMake s) p (τ p).toNNReal∉Ω :=
      (exitTime_isLeast hΩ hfin).1
    rw [hR] at hHit
    exact hp (hTarget _ hHit)

/-- The actual finite first-hit time avoids every countable set of
switches, not just a finite sample or an assumed density. -/
theorem actual_contact_time_countable_null {C:Set (Spatial 1)}(hC:MeasurableSet C)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hTarget:∀z:SpaceTime 1,z∉Ω→ z.1∈C)
    (s:ℝ)(x:Spatial 1)(hStart:(x,timeMake s)∈Ω)
    {B:Set ℝ}(hB:B.Countable):
    ∀ᵐp∂wienerMeasure 1,exitTime .forward Ω (x,timeMake s) p≠⊤→
      s+(exitTime .forward Ω (x,timeMake s) p).toReal∉B := by
  letI : Countable B:=hB.to_subtype
  have hEach:∀b:B,∀ᵐp∂wienerMeasure 1,exitTime .forward Ω (x,timeMake s) p≠⊤→
      s+(exitTime .forward Ω (x,timeMake s) p).toReal≠b.val :=
    fun b=>actual_contact_time_no_atom hC hNull hΩ hTarget s b.val x hStart
  filter_upwards [ae_all_iff.mpr hEach] with p hp hfin hIn
  exact hp ⟨_,hIn⟩ hfin rfl

/-- Actual whole-line unit input cannot produce any output at a
countable switch set. Incoming locations are arbitrary, provided the
true newest-open times are contained in the domain for these starts. -/
theorem actual_full_group_unit_switch_zero {k:ℕ}{C U:Set (Spatial 1)}
    (hC:MeasurableSet C)(hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hTarget:∀z:SpaceTime 1,z∉Ω→ z.1∈C)
    (opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](hStart:∀s∈opened,∀x:Spatial 1,(x,timeMake s)∈Ω)
    {B:Set ℝ}(hB:B.Countable):
    fullGroupUnitAction Ω U opened κ (B.indicator (fun _=>1))=0 := by
  classical
  unfold fullGroupUnitAction
  apply Finset.sum_eq_zero
  intro e he
  have hAE:∀ᵐz∂fullUnitInput opened (κ e),
      (∫⁻p,fullGroupHitTest Ω U z.1 z.2 (B.indicator (fun _=>1)) p∂wienerMeasure 1)=0 := by
    filter_upwards [fullUnitInput_open_AE opened hOpen (κ e)] with z hz
    have hP:=actual_contact_time_countable_null hC hNull hΩ hTarget z.1 z.2 (hStart _ hz _) hB
    have h0:∀ᵐp∂wienerMeasure 1,fullGroupHitTest Ω U z.1 z.2 (B.indicator (fun _=>1)) p=0 := by
      filter_upwards [hP] with p hp
      unfold fullGroupHitTest
      dsimp only
      by_cases h:exitTime .forward Ω (z.2,timeMake z.1) p≠⊤∧(exitPoint .forward Ω (z.2,timeMake z.1) p).1∈U
      · rw [if_pos h]
        exact indicator_of_notMem (hp h.1) _
      · rw [if_neg h]
    rw [lintegral_congr_ae h0,lintegral_zero]
  rw [lintegral_congr_ae hAE,lintegral_zero]

end Caloric.Actual
