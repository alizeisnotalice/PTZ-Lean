import Caloric.ActualReferenceAliveLaw
import Caloric.ActualExitSupport
import Caloric.ActualContactNoAtoms

/-! Real all-pole entrance transfer. A rational time strictly
between both launches and the actual hit is chosen on each
finite path. The reference alive law dominates spatial Haar,
while the other launch's surviving spatial law is dominated
by free Gaussian. This proves true AC for the whole open
time block, then the prescribed deterministic faces have zero
mass. Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2200000

theorem actualDelayedHit_null_from_middle {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (z:SpaceTime 1){a:ℝ}(ha:timeValue z.2<a)
    {E:Set (SpaceTime 1)}(hE:MeasurableSet E)
    (hAE:∀ᵐx∂(volume:Measure (Spatial 1)),actualPhysicalHitKernel hΩ (x,timeMake a) E=0):
    actualDelayedHitLaw Ω z (Real.toNNReal (a-timeValue z.2)) E=0:=by
  let u:=Real.toNNReal (a-timeValue z.2)
  have huR:(u:ℝ)=a-timeValue z.2:=Real.coe_toNNReal _ (sub_nonneg.2 ha.le)
  have hu:0<u:=by exact_mod_cast (show 0<(u:ℝ) by rw [huR];linarith)
  let K:=killedPositionLaw .forward Ω (z,u)
  have hK:K≪(volume:Measure (Spatial 1)):=
    (Measure.absolutelyContinuous_of_le (killedPositionLaw_le_free .forward (Ω:=Ω) (z,u) hu)).trans
      (withDensity_absolutelyContinuous _ _)
  have hA:∀x,actualAdvanceTime z u x=(x,timeMake a):=by
    intro x
    unfold actualAdvanceTime clockTime
    rw [huR]
    congr 2
    ring
  rw [actualDelayedHit_eval hΩ hOn z u hE]
  simp_rw [hA]
  apply (lintegral_eq_zero_iff ((Kernel.measurable_coe _ hE).comp
    (measurable_id.prodMk measurable_const))).mpr
  exact hK.ae_le hAE

/-- For any measurable target carried at positive times, all
true finite exits of any interior pole have zero target mass
if the physical reference entrance has zero such mass.
The arbitrary launch can be either before or inside the
block, with no uniform density bound required. -/
theorem actualAllPole_positive_time_null {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)(hSub:actualStaticCarrierDomain C⊆Ω)
    {z:SpaceTime 1}(hz:z∈Ω){E:Set (SpaceTime 1)}(hE:MeasurableSet E)
    (hTime:∀y∈E,0<timeValue y.2)(hRef:actualReferenceHit hΩ C E=0):
    actualPhysicalHitKernel hΩ z E=0:=by
  let P:=wienerMeasure 1
  let s:=timeValue z.2
  let τ(p:SpatialPath 1):=exitTime .forward Ω z p
  let A(q:ℚ):Set (SpatialPath 1):=
    {p|0<(q:ℝ)∧s<(q:ℝ)∧
      ((Real.toNNReal ((q:ℝ)-s)):ℝ≥0∞)<τ p∧τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E}
  have hA(q:ℚ):P (A q)=0:=by
    by_cases hq:0<(q:ℝ)∧s<(q:ℝ)
    · let T:=Real.toNNReal (q:ℝ)
      have hT:(T:ℝ)=(q:ℝ):=Real.coe_toNNReal _ hq.1.le
      have hMiddle:=actualReference_null_middle_states hC hCn hNull hΩ hOn hSub T hE hRef
      rw [hT] at hMiddle
      have hDelay:=actualDelayedHit_null_from_middle hΩ hOn z hq.2 hE hMiddle
      rw [actualDelayedHit_apply hΩ z _ hE] at hDelay
      change P (A q)=_
      have he:A q={p|((Real.toNNReal ((q:ℝ)-s)):ℝ≥0∞)<τ p∧τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E}:=by
        ext p
        change (0<(q:ℝ)∧s<(q:ℝ)∧((Real.toNNReal ((q:ℝ)-s)):ℝ≥0∞)<τ p∧τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E)↔
          (((Real.toNNReal ((q:ℝ)-s)):ℝ≥0∞)<τ p∧τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E)
        exact ⟨fun h=>h.2.2,fun h=>⟨hq.1,hq.2,h⟩⟩
      rw [he]
      exact hDelay
    · have he:A q=∅:=by
        ext p
        simp only [A,mem_setOf_eq,mem_empty_iff_false]
        constructor
        · intro h;exact hq ⟨h.1,h.2.1⟩
        · exact False.elim
      rw [he,measure_empty]
  have hUnion:P (⋃q:ℚ,A q)=0:=measure_iUnion_null hA
  rw [actualPhysicalHitKernel_apply hΩ z hE]
  change P {p|τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E}=0
  apply le_antisymm _ zero_le
  apply (measure_mono_ae (μ:=P) (s:={p|τ p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E})
    (t:=⋃q:ℚ,A q) ?_).trans_eq hUnion
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp hHit
  obtain ⟨hFin,hMem⟩:=hHit
  let t:=timeValue (actualPhysicalExitRecord Ω (z,p)).2
  have ht0:0<t:=hTime _ hMem
  have hτ:0<τ p:=exitTime_pos_of_start_inside hΩ hz hp
  have hτR:0<(τ p).toReal:=ENNReal.toReal_pos hτ.ne' hFin
  have htEq:t=s+(τ p).toReal:=by
    unfold t s actualPhysicalExitRecord trajectory
    simp [τ,clockTime,ENNReal.coe_toNNReal_eq_toReal]
  have hst:s<t:=by rw [htEq];linarith
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (max_lt ht0 hst)
  have hq0:0<(q:ℝ):=(le_max_left _ _).trans_lt hq1
  have hsq:s<(q:ℝ):=(le_max_right _ _).trans_lt hq1
  have hBefore:((Real.toNNReal ((q:ℝ)-s)):ℝ≥0∞)<τ p:=by
    rw [←ENNReal.coe_toNNReal hFin,ENNReal.coe_lt_coe]
    exact_mod_cast (show ((Real.toNNReal ((q:ℝ)-s)):ℝ)<((τ p).toNNReal:ℝ) by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hsq.le),ENNReal.coe_toNNReal_eq_toReal]
      linarith)
  exact mem_iUnion.mpr ⟨q,hq0,hsq,hBefore,hFin,hMem⟩

/-- The independently verified genuine switch-time non-atom
receiver applies at every deterministic block face. -/
theorem actualAllPole_no_time_atom_ae {C:Set (Spatial 1)}(hC:MeasurableSet C)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hSub:actualStaticCarrierDomain C⊆Ω)
    {z:SpaceTime 1}(hz:z∈Ω)(a:ℝ):
    ∀ᵐp∂wienerMeasure 1,exitTime .forward Ω z p≠⊤→
      timeValue (actualPhysicalExitRecord Ω (z,p)).2≠a:=by
  have hZ:(z.1,timeMake (timeValue z.2))=z:=by simp
  have hTarget:∀y:SpaceTime 1,y∉Ω→y.1∈C:=by
    intro y hy
    by_contra hy'
    exact hy (hSub hy')
  have h:=actual_contact_time_no_atom hC hNull hΩ hTarget (timeValue z.2) a z.1 (hZ.symm ▸ hz)
  rw [hZ] at h
  filter_upwards [h] with p hp hFin
  have hEq:timeValue (actualPhysicalExitRecord Ω (z,p)).2=
      timeValue z.2+(exitTime .forward Ω z p).toReal:=by
    unfold actualPhysicalExitRecord trajectory
    simp [clockTime,ENNReal.coe_toNNReal_eq_toReal]
  rw [hEq]
  exact hp hFin

theorem actualAllPole_no_time_atom {C:Set (Spatial 1)}(hC:MeasurableSet C)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hSub:actualStaticCarrierDomain C⊆Ω)
    {z:SpaceTime 1}(hz:z∈Ω)(a:ℝ):
    actualPhysicalHitKernel hΩ z {y|timeValue y.2=a}=0:=by
  have hMeas:MeasurableSet {y:SpaceTime 1|timeValue y.2=a}:=
    measurableSet_eq_fun (continuous_timeValue.measurable.comp measurable_snd) measurable_const
  rw [actualPhysicalHitKernel_apply hΩ z hMeas]
  have hAE:∀ᵐp∂wienerMeasure 1,¬(exitTime .forward Ω z p≠⊤∧
      actualPhysicalExitRecord Ω (z,p)∈{y|timeValue y.2=a}):=by
    filter_upwards [actualAllPole_no_time_atom_ae hC hNull hΩ hSub hz a] with p hp
    intro h
    exact hp h.1 h.2
  simpa only [not_not] using (ae_iff.mp hAE)

/-- Literal oriented block transfer: if the obstacle is
contained in C×[0,∞), the law of every finite first hit
from any interior pole is absolutely continuous relative
to the original time-zero reference entrance. There is no
atom on the lower time face, and positive-time transfer
covers the entirety of any bounded block, including its
upper face (which also has zero mass). -/
theorem actualAllPole_reference_ac {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)(hSub:actualStaticCarrierDomain C⊆Ω)
    (hTime:∀y:SpaceTime 1,y∉Ω→0≤timeValue y.2)
    {z:SpaceTime 1}(hz:z∈Ω):
    actualPhysicalHitKernel hΩ z≪actualReferenceHit hΩ C:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hRef
  let T:Set (SpaceTime 1):={y|0<timeValue y.2}
  have hT:MeasurableSet T:=measurableSet_lt measurable_const (continuous_timeValue.measurable.comp measurable_snd)
  have hRefT:actualReferenceHit hΩ C (E∩T)=0:=
    le_antisymm ((measure_mono inter_subset_left).trans_eq hRef) zero_le
  have hOpen:=actualAllPole_positive_time_null hC hCn hNull hΩ hOn hSub hz
    (hE.inter hT) (fun y hy=>hy.2) hRefT
  rw [actualPhysicalHitKernel_apply hΩ z hE]
  rw [actualPhysicalHitKernel_apply hΩ z (hE.inter hT)] at hOpen
  apply le_antisymm _ zero_le
  apply (measure_mono_ae (μ:=wienerMeasure 1) (s:={p|exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E})
    (t:={p|exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E∩T}) ?_).trans_eq hOpen
  filter_upwards [actualAllPole_no_time_atom_ae hC.measurableSet hNull hΩ hSub hz 0] with p hp hHit
  obtain ⟨hFin,hMem⟩:=hHit
  have hn:(actualPhysicalExitRecord Ω (z,p))∉Ω:=(exitTime_isLeast hΩ hFin).1
  have h0:0≤timeValue (actualPhysicalExitRecord Ω (z,p)).2:=hTime _ hn
  exact ⟨hFin,hMem,lt_of_le_of_ne h0 (hp hFin).symm⟩

end Caloric.Actual
