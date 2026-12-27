import Caloric.ActualRenewalPreviousSource

/-! True previous-list physical entrance mixture. The independent
external variable is (physical entrance spacetime point, Wiener
path), with arbitrary finite entrance measure. The actual old
clock CDF is reconstructed from its genuine common past for each
entrance/path, including arbitrary absolute entrance time. Group
restriction, left density, conditional probability, actual joint
law, and Lemma9 adapted powers apply to this exact mixed kernel.
Source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

def renewalMixedHitSuccess {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ):
    Set (RenewalTailSample n):={v|renewalTailRunTime B a C m v≠⊤}

theorem renewalMixedHitSuccess_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ):
    MeasurableSet (renewalMixedHitSuccess (n:=n) B a C m):=
  (measurableSet_eq_fun (renewalTailRunTime_measurable (n:=n) hB ha hC m) measurable_const).compl

def renewalMixedHitRecord {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ)
    (L:Spatial 1→ℝ)(v:RenewalTailSample n):ℝ×ℝ:=
  renewalTailHitRecord B a C m v.2.1 L (v.1,v.2.2)

theorem renewalMixedHitRecord_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L):
    Measurable (renewalMixedHitRecord (n:=n) B a C m L):=by
  let T:=renewalTailRunTime (n:=n) B a C m
  have hT:=renewalTailRunTime_measurable (n:=n) hB ha hC m
  let F:RenewalTailSample n→(SpaceTime 1×SpatialPath 1)×ℝ≥0:=fun v=>
    (v.2,(T v).toNNReal)
  have hF:Measurable F:=measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp hT)
  -- Write explicitly the typed (entrance,path,duration) evaluation.
  have hZ:Measurable (fun v:RenewalTailSample n=>trajectory .forward v.2.1 v.2.2 (T v).toNNReal):=
    (actual_trajectory_all_continuous .forward).measurable.comp hF
  exact ((continuous_timeValue.measurable.comp measurable_snd.fst.snd).add
    (ENNReal.measurable_toReal.comp hT)).prodMk (hL.comp hZ.fst)

def renewalMixedHitKernel {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]:Kernel (RenewalFamily (n+1)) (ℝ×ℝ):=
  actualRenewalHitKernel (η.prod (wienerMeasure 1)) _
    (renewalMixedHitSuccess_measurable hB ha hC m) (renewalMixedHitRecord B a C m L)

instance {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsClosed C)
    (m:ℕ)(L:Spatial 1→ℝ)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    IsFiniteKernel (renewalMixedHitKernel (n:=n) hB ha hC m L η):=by
  unfold renewalMixedHitKernel
  infer_instance

/-- Exact integration of genuine individual physical first-hit
laws, with full spatial/time output. -/
theorem renewalMixedHitKernel_apply {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily (n+1))
    {S:Set (ℝ×ℝ)}(hS:MeasurableSet S):
    renewalMixedHitKernel hB ha hC m L η w S=
      ∫⁻z,renewalTailPhysicalHitKernel hB ha hC m z L w S∂η:=by
  let A:=renewalMixedHitSuccess (n:=n) B a C m
  let Z:=renewalMixedHitRecord (n:=n) B a C m L
  have hA:=renewalMixedHitSuccess_measurable (n:=n) hB ha hC m
  have hZ:=renewalMixedHitRecord_measurable (n:=n) hB ha hC m L hL
  change actualRenewalHitKernel (η.prod (wienerMeasure 1)) A hA Z w S=_
  rw [actualRenewalHitKernel_apply _ _ _ _ hZ _ hS]
  have hE:MeasurableSet {v:SpaceTime 1×SpatialPath 1|(w,v)∈A∧Z (w,v)∈S}:=
    (measurable_const.prodMk measurable_id) (hA.inter (hZ hS))
  rw [Measure.prod_apply hE]
  apply lintegral_congr
  intro z
  unfold renewalTailPhysicalHitKernel
  rw [actualRenewalHitKernel_apply _ _ _ _ (renewalTailHitRecord_measurable hB ha hC m z L hL) _ hS]
  rfl

def renewalMixedGroupedHitKernel {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G):
    Kernel (RenewalFamily (n+1)) (ℝ×ℝ):=
  (renewalMixedHitKernel hB ha hC m L η).restrict (MeasurableSet.univ.prod hG)

instance {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsClosed C)
    (m:ℕ)(L:Spatial 1→ℝ)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G):
    IsFiniteKernel (renewalMixedGroupedHitKernel (n:=n) hB ha hC m L η hG):=by
  unfold renewalMixedGroupedHitKernel
  infer_instance

theorem renewalMixedGroupedHitKernel_CDF_past {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
    let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC m L η hG
    (∀t,Measurable[renewalFamilyFiltration r hr t] (fun w=>κ.fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[renewalFamilyFiltration r hr t]
      (fun w=>renewalLocationRestricted κ q w (Iic t))):=by
  intro r hr κ
  have hHist:∀t,Measurable[renewalFamilyFiltration r hr t] (renewalFamilyHistory r t):=
    fun t=>measurable_iff_comap_le.mpr le_rfl
  exact actualHitKernel_group_CDF_past (renewalFamilyFiltration r hr) _ hHist _
    (renewalFamilyReconstruct_measurable r) (η.prod (wienerMeasure 1)) _
    (renewalMixedHitSuccess_measurable hB ha hC m) _ (renewalMixedHitRecord_measurable hB ha hC m L hL)
    (fun t w e=>(renewalTailHit_record_reconstruct hB ha w hC m e.1 e.2 t).1)
    (fun t w e hFin hTime=>by
      unfold renewalMixedHitRecord renewalTailHitRecord
      rw [←(renewalTailHit_record_reconstruct hB ha w hC m e.1 e.2 t).2 hFin hTime]) hG

theorem renewalMixedGroupedHitKernel_time_le {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G)
    (w:RenewalFamily (n+1)):
    (renewalMixedGroupedHitKernel hB ha hC m L η hG w).fst≤
      (renewalMixedHitKernel hB ha hC m L η w).fst:=by
  rw [renewalMixedGroupedHitKernel,Kernel.restrict_apply]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

theorem renewalMixedHitKernel_closed_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily (n+1)):
    ∀ᵐt∂(renewalMixedHitKernel hB ha hC m L η w).fst,
      ∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j):=by
  let κ:=renewalMixedHitKernel (n:=n) hB ha hC m L η
  let A:Set ℝ:={t|∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j)}
  have hA:MeasurableSet A:=by
    have he:A=⋂j∈{j:Fin (n+1)|m ≤ j.val},{t:ℝ|¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j)}:=by
      ext t;simp [A]
    rw [he]
    exact MeasurableSet.biInter (to_countable _) (fun j _=>
      (((measurable_id.div_const _).prodMk measurable_const) renewalActualOpenAt_joint_measurable).compl)
  change ∀ᵐt∂(κ w).fst,t∈A
  apply ae_iff.mpr
  change (κ w).fst Aᶜ=0
  rw [←renewalTimeMarginal_apply,Kernel.fst_apply' _ _ hA.compl]
  change renewalMixedHitKernel hB ha hC m L η w (Prod.fst ⁻¹' Aᶜ)=0
  rw [renewalMixedHitKernel_apply hB ha hC m L hL η w (measurable_fst hA.compl)]
  have hZero:∀z,renewalTailPhysicalHitKernel hB ha hC m z L w (Prod.fst ⁻¹' Aᶜ)=0:=by
    intro z
    have hS:=renewalTailPhysicalHitKernel_closed_support hB ha hC m z L hL w
    change ∀ᵐt∂(renewalTailPhysicalHitKernel hB ha hC m z L w).fst,t∈A at hS
    have h0:(renewalTailPhysicalHitKernel hB ha hC m z L w).fst Aᶜ=0:=ae_iff.mp hS
    rwa [←renewalTimeMarginal_apply,Kernel.fst_apply' _ _ hA.compl] at h0
  simp_rw [hZero,lintegral_zero]

theorem renewalMixedGroupedHitKernel_closed_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G)
    (w:RenewalFamily (n+1)):
    ∀ᵐt∂(renewalMixedGroupedHitKernel hB ha hC m L η hG w).fst,
      ∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j):=
  (Measure.absolutelyContinuous_of_le (renewalMixedGroupedHitKernel_time_le hB ha hC m L η hG w)).ae_le
    (renewalMixedHitKernel_closed_support hB ha hC m L hL η w)

theorem renewalMixedGroupedHitKernel_group_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G)
    (w:RenewalFamily (n+1)):
    renewalMixedGroupedHitKernel hB ha hC m L η hG w (univ×ˢ Gᶜ)=0:=by
  rw [renewalMixedGroupedHitKernel,Kernel.restrict_apply' _ _ _ (MeasurableSet.univ.prod hG.compl)]
  rw [show (univ×ˢ Gᶜ:Set (ℝ×ℝ))∩(univ×ˢ G)=∅ from by ext x;simp,measure_empty]

end Caloric.Actual
