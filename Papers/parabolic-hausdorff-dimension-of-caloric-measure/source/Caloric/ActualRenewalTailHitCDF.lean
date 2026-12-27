import Caloric.ActualRenewalTailContact
import Caloric.ActualRenewalHitKernel

/-! Exact physical fixed-pole hit-time/location CDF in manuscript
paragraph after Lemma9, not a gate assumed from another stopping
process. Actual original Wiener first exit from the finite
contiguous scaled accepted-clock domain; arbitrary absolute
starting time, including negative times. Reconstructing every
clock from its actual common past through t leaves true first
contact membership/time/location up to t unchanged. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

abbrev RenewalTailHitInput (n:ℕ):=RenewalFamily (n+1)×SpatialPath 1

def renewalTailHitElapsed {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ)
    (z:SpaceTime 1)(v:RenewalTailHitInput n):ℝ≥0∞:=
  renewalTailRunTime B a C m (v.1,z,v.2)

theorem renewalTailHitElapsed_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1):
    Measurable (renewalTailHitElapsed (n:=n) B a C m z):=by
  let F:RenewalTailHitInput n→ RenewalTailSample n:=fun v=>(v.1,z,v.2)
  have hF:Measurable F:=measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  change Measurable (renewalTailRunTime B a C m∘F)
  exact (renewalTailRunTime_measurable hB ha hC m).comp hF

/-- Exact preservation of the actual physical nonabsorbing domain
through absolute time t under the reconstructed common history. -/
theorem renewalTailDomain_reconstruct_before {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1))(m:ℕ)(t:ℝ)(z:SpaceTime 1)
    (hz:timeValue z.2 ≤ t):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    z∉renewalTailDomain B a w C m↔
      z∉renewalTailDomain B a (renewalFamilyReconstruct r t (renewalFamilyHistory r t w)) C m:=by
  intro r
  let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
  rw [renewalTailDomain_notMem_iff hB ha w C m z,renewalTailDomain_notMem_iff hB ha _ C m z]
  apply and_congr_right
  intro hx
  constructor
  · intro h i hi ho
    exact (h i hi) ((renewalFamilyReconstruct_windows r hr hz w i).mp ho)
  · intro h i hi ho
    exact (h i hi) ((renewalFamilyReconstruct_windows r hr hz w i).mpr ho)

theorem renewalTailHit_sublevel_reconstruct {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (p:SpatialPath 1)(t:ℝ)(u:ℝ≥0)(hu:timeValue z.2+(u:ℝ)≤t):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    renewalTailHitElapsed B a C m z (w,p)≤(u:ℝ≥0∞)↔
      renewalTailHitElapsed B a C m z
        (renewalFamilyReconstruct r t (renewalFamilyHistory r t w),p)≤(u:ℝ≥0∞):=by
  intro r
  let w':=renewalFamilyReconstruct r t (renewalFamilyHistory r t w)
  change exitTime .forward (renewalTailDomain B a w C m) z p≤(u:ℝ≥0∞)↔
    exitTime .forward (renewalTailDomain B a w' C m) z p≤(u:ℝ≥0∞)
  rw [exitTime_le_iff_hit (renewalTailDomain_open B a w hC m),
    exitTime_le_iff_hit (renewalTailDomain_open B a w' hC m)]
  constructor
  · rintro ⟨v,hv,hHit⟩
    have ht:timeValue (trajectory .forward z p v).2 ≤ t:=by
      change timeValue z.2+(v:ℝ)≤t
      exact (add_le_add_right (show (v:ℝ)≤(u:ℝ) from hv) _).trans hu
    exact ⟨v,hv,(renewalTailDomain_reconstruct_before hB ha w C m t _ ht).mp hHit⟩
  · rintro ⟨v,hv,hHit⟩
    have ht:timeValue (trajectory .forward z p v).2 ≤ t:=by
      change timeValue z.2+(v:ℝ)≤t
      exact (add_le_add_right (show (v:ℝ)≤(u:ℝ) from hv) _).trans hu
    exact ⟨v,hv,(renewalTailDomain_reconstruct_before hB ha w C m t _ ht).mpr hHit⟩

/-- Success by an absolute deterministic time is preserved, and
on that event the true finite elapsed time is equal. -/
theorem renewalTailHit_record_reconstruct {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (p:SpatialPath 1)(t:ℝ):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    let T:=renewalTailHitElapsed B a C m z (w,p)
    let U:=renewalTailHitElapsed B a C m z
        (renewalFamilyReconstruct r t (renewalFamilyHistory r t w),p)
    (T≠⊤∧timeValue z.2+T.toReal ≤ t↔U≠⊤∧timeValue z.2+U.toReal ≤ t)∧
      (T≠⊤→ timeValue z.2+T.toReal ≤ t→ T=U):=by
  intro r T U
  have hLe:∀v:ℝ≥0,timeValue z.2+(v:ℝ)≤t→
      (T≤(v:ℝ≥0∞)↔U≤(v:ℝ≥0∞)):=fun v hv=>
    renewalTailHit_sublevel_reconstruct hB ha w hC m z p t v hv
  have hImp: T≠⊤→ timeValue z.2+T.toReal ≤ t→
      U≠⊤∧timeValue z.2+U.toReal ≤ t∧U ≤ T:=by
    intro hT hTime
    have h:= (hLe T.toNNReal (by exact hTime)).mp
      (show T≤(T.toNNReal:ℝ≥0∞) from by rw [ENNReal.coe_toNNReal hT])
    rw [ENNReal.coe_toNNReal hT] at h
    exact ⟨ne_top_of_le_ne_top hT h,(add_le_add_right (ENNReal.toReal_mono hT h) _).trans hTime,h⟩
  have hRev: U≠⊤→ timeValue z.2+U.toReal ≤ t→
      T≠⊤∧timeValue z.2+T.toReal ≤ t∧T ≤ U:=by
    intro hU hTime
    have h:=(hLe U.toNNReal (by exact hTime)).mpr
      (show U≤(U.toNNReal:ℝ≥0∞) from by rw [ENNReal.coe_toNNReal hU])
    rw [ENNReal.coe_toNNReal hU] at h
    exact ⟨ne_top_of_le_ne_top hU h,(add_le_add_right (ENNReal.toReal_mono hU h) _).trans hTime,h⟩
  refine ⟨⟨fun h=>⟨(hImp h.1 h.2).1,(hImp h.1 h.2).2.1⟩,
    fun h=>⟨(hRev h.1 h.2).1,(hRev h.1 h.2).2.1⟩⟩,?_⟩
  intro hT hTime
  obtain ⟨hU,hUtime,hUT⟩:=hImp hT hTime
  exact le_antisymm (hRev hU hUtime).2.2 hUT

def renewalTailHitSuccess {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ)
    (z:SpaceTime 1):Set (RenewalTailHitInput n):=
  {v|renewalTailHitElapsed B a C m z v≠⊤}

def renewalTailHitRecord {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ)
    (z:SpaceTime 1)(L:Spatial 1→ℝ)(v:RenewalTailHitInput n):ℝ×ℝ:=
  let T:=renewalTailHitElapsed B a C m z v
  (timeValue z.2+T.toReal,L ((trajectory .forward z v.2 T.toNNReal).1))

theorem renewalTailHitSuccess_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1):
    MeasurableSet (renewalTailHitSuccess (n:=n) B a C m z):=
  (measurableSet_eq_fun (renewalTailHitElapsed_measurable hB ha hC m z) measurable_const).compl

theorem renewalTailHitRecord_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L):
    Measurable (renewalTailHitRecord (n:=n) B a C m z L):=by
  let T:=renewalTailHitElapsed (n:=n) B a C m z
  have hT:=renewalTailHitElapsed_measurable (n:=n) hB ha hC m z
  have hP:Measurable (fun v:RenewalTailHitInput n=>trajectory .forward z v.2 (T v).toNNReal):=
    (actual_trajectory_all_continuous .forward).measurable.comp
      ((measurable_const.prodMk measurable_snd).prodMk (ENNReal.measurable_toNNReal.comp hT))
  exact (measurable_const.add (ENNReal.measurable_toReal.comp hT)).prodMk (hL.comp hP.fst)

/-- True fixed-pole actual finite first contact kernel, with
arbitrary Borel spatial coordinate/report (e.g. physical x). -/
def renewalTailPhysicalHitKernel {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ):
    Kernel (RenewalFamily (n+1)) (ℝ×ℝ):=
  actualRenewalHitKernel (wienerMeasure 1) _ (renewalTailHitSuccess_measurable hB ha hC m z)
    (renewalTailHitRecord B a C m z L)

instance {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsClosed C)
    (m:ℕ)(z:SpaceTime 1)(L:Spatial 1→ℝ):
    IsFiniteKernel (renewalTailPhysicalHitKernel (n:=n) hB ha hC m z L):=by
  unfold renewalTailPhysicalHitKernel
  infer_instance

/-- EXACT manuscript stopping CDF causality in absolute physical
time, for the genuine Wiener hit and each actual rational spatial
interval. Independent newest clock extension can subsequently
be performed without changing the constructed past law. -/
theorem renewalTailPhysicalHitKernel_CDF_past {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    let hr:∀i,0<r i:=fun i=>renewalListScale_pos hB ha i.val
    let κ:=renewalTailPhysicalHitKernel (n:=n) hB ha hC m z L
    (∀t,Measurable[renewalFamilyFiltration r hr t] (fun w=>κ.fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[renewalFamilyFiltration r hr t]
      (fun w=>renewalLocationRestricted κ q w (Iic t))):=by
  intro r hr κ
  have hHist:∀t,Measurable[renewalFamilyFiltration r hr t] (renewalFamilyHistory r t):=
    fun t=>measurable_iff_comap_le.mpr le_rfl
  exact actualHitKernel_CDF_past (renewalFamilyFiltration r hr) _ hHist _
    (renewalFamilyReconstruct_measurable r) (wienerMeasure 1) _
    (renewalTailHitSuccess_measurable hB ha hC m z) _ (renewalTailHitRecord_measurable hB ha hC m z L hL)
    (fun t w p=>(renewalTailHit_record_reconstruct hB ha w hC m z p t).1)
    (fun t w p hFin hTime=>by
      unfold renewalTailHitRecord
      rw [←(renewalTailHit_record_reconstruct hB ha w hC m z p t).2 hFin hTime])


/-- Actual previous physical time marginal is supported where
every tested older accepted clock is CLOSED. This follows from
finite true contact, not a claimed support of an arbitrary density
version. -/
theorem renewalTailPhysicalHitKernel_closed_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L)(w:RenewalFamily (n+1)):
    ∀ᵐt∂(renewalTailPhysicalHitKernel hB ha hC m z L w).fst,
      ∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j):=by
  let κ:=renewalTailPhysicalHitKernel (n:=n) hB ha hC m z L
  let A:Set ℝ:={t|∀j:Fin (n+1),m ≤ j.val→
        ¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j)}
  have hA:MeasurableSet A:=by
    have he:A=⋂j∈{j:Fin (n+1)|m ≤ j.val},{t:ℝ|¬renewalActualOpenAt (t/renewalListScale B a j.val) (w j)}:=by
      ext t;simp [A]
    rw [he]
    exact MeasurableSet.biInter (to_countable _) (fun j _=>
      (((measurable_id.div_const _).prodMk measurable_const) renewalActualOpenAt_joint_measurable).compl)
  let E:=renewalTailHitSuccess (n:=n) B a C m z
  let Z:=renewalTailHitRecord (n:=n) B a C m z L
  have hE:=renewalTailHitSuccess_measurable (n:=n) hB ha hC m z
  have hZ:=renewalTailHitRecord_measurable (n:=n) hB ha hC m z L hL
  change ∀ᵐt∂(κ w).fst,t∈A
  apply ae_iff.mpr
  change (κ w).fst Aᶜ=0
  rw [←renewalTimeMarginal_apply,Kernel.fst_apply' _ _ hA.compl]
  change actualRenewalHitKernel (wienerMeasure 1) E hE Z w (Prod.fst ⁻¹' Aᶜ)=0
  rw [actualRenewalHitKernel_apply _ _ _ _ hZ _ (measurable_fst hA.compl)]
  have hEmpty:{p:SpatialPath 1|(w,p)∈E∧Z (w,p)∈Prod.fst ⁻¹' Aᶜ}=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    let T:=renewalTailHitElapsed B a C m z (w,p)
    have hFin:T≠⊤:=hp.1
    let y:=trajectory .forward z p T.toNNReal
    have hY:y∉renewalTailDomain B a w C m:=
      (exitTime_isLeast (renewalTailDomain_open B a w hC m) hFin).1
    have hClosed:∀j:Fin (n+1),m ≤ j.val→
      ¬renewalActualOpenAt ((timeValue z.2+T.toReal)/renewalListScale B a j.val) (w j):=
      ((renewalTailDomain_notMem_iff hB ha w C m y).mp hY).2
    exact hp.2 hClosed
  rw [hEmpty,measure_empty]

/-- The actual joint hit law is supported in the spatial group
whenever the actual reported coordinate sends C into that group. -/
theorem renewalTailPhysicalHitKernel_group_support {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ)(z:SpaceTime 1)
    (L:Spatial 1→ℝ)(hL:Measurable L){G:Set ℝ}(hG:MeasurableSet G)(hLG:MapsTo L C G)
    (w:RenewalFamily (n+1)):
    renewalTailPhysicalHitKernel hB ha hC m z L w (univ×ˢ Gᶜ)=0:=by
  let E:=renewalTailHitSuccess (n:=n) B a C m z
  let Z:=renewalTailHitRecord (n:=n) B a C m z L
  have hE:=renewalTailHitSuccess_measurable (n:=n) hB ha hC m z
  have hZ:=renewalTailHitRecord_measurable (n:=n) hB ha hC m z L hL
  change actualRenewalHitKernel (wienerMeasure 1) E hE Z w (univ×ˢ Gᶜ)=0
  rw [actualRenewalHitKernel_apply _ _ _ _ hZ _ (MeasurableSet.univ.prod hG.compl)]
  have hEmpty:{p:SpatialPath 1|(w,p)∈E∧Z (w,p)∈univ×ˢ Gᶜ}=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    let T:=renewalTailHitElapsed B a C m z (w,p)
    have hFin:T≠⊤:=hp.1
    let y:=trajectory .forward z p T.toNNReal
    have hY:y∉renewalTailDomain B a w C m:=
      (exitTime_isLeast (renewalTailDomain_open B a w hC m) hFin).1
    have hy:y.1∈C:=renewalTailDomain_outside_C hB ha w C m y hY
    exact hp.2.2 (hLG hy)
  rw [hEmpty,measure_empty]

end Caloric.Actual
