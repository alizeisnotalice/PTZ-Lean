import Caloric.ActualAnchorLiteralDelay
import Caloric.ActualRenewalContactPast
import Caloric.ActualJointExit

/-! The actual manuscript Lemma5 fixed-clock delay estimate applied
to physical accepted renewal windows, with no assumption that the
clock realization is typical. Includes genuine joint measurability
of every finite-list contact as a function of clocks, real initial
time/location and entire continuous Wiener path. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Metric Function
set_option maxHeartbeats 850000

abbrev RenewalInfiniteFamily:=ℕ→RenewalPhase

def renewalListScale (B:ℕ)(a:ℝ≥0)(j:ℕ):ℝ:=
  (a:ℝ)*anchorRad B j

def renewalPhysicalOnsets (B:ℕ)(a:ℝ≥0)(w:RenewalInfiniteFamily):ℕ→ℤ→ℝ:=
  fun j i=>renewalListScale B a j*renewalOnset (w j) i

theorem renewalListScale_pos {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(j:ℕ):
    0<renewalListScale B a j:=mul_pos ha (anchorRad_pos hB _)

/-- Deterministic physical gap condition exactly matches the verified
source anchor theorem. No further probability statement is used. -/
theorem renewalPhysicalOnsets_sep {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(w:RenewalInfiniteFamily)
    (k:ℕ)(i j:ℤ)(hij:i<j):
    26*(a:ℝ)*anchorRad B k≤renewalPhysicalOnsets B a w k j-renewalPhysicalOnsets B a w k i:=by
  have hGap:=palmOnset_gap (w k).1 hij
  have hInt:(1:ℤ)≤j-i:=by omega
  have hR:(1:ℝ)≤((j-i):ℝ):=by exact_mod_cast hInt
  have hGap':26≤renewalOnset (w k) j-renewalOnset (w k) i:=by
    unfold renewalOnset
    linarith
  have H:=mul_le_mul_of_nonneg_left hGap' (renewalListScale_pos hB ha k).le
  unfold renewalPhysicalOnsets renewalListScale at *
  nlinarith only [H]

/-- True physical open predicate under rescaling. Strict endpoints
are retained exactly. -/
theorem renewalPhysicalOnsets_open_iff {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily)(k:ℕ)(s:ℝ):
    s∈clockOpenWindows (renewalListScale B a k) (renewalPhysicalOnsets B a w k)↔
       renewalActualOpenAt (s/renewalListScale B a k) (w k):=by
  have hr:=renewalListScale_pos hB ha k
  unfold renewalActualOpenAt clockOpenWindows renewalPhysicalOnsets
  simp only [mem_iUnion,mem_Ioo]
  apply exists_congr
  intro j
  rw [lt_div_iff₀ hr,div_lt_iff₀ hr]
  constructor
  · rintro ⟨h1,h2⟩
    constructor <;> linarith only [h1,h2]
  · rintro ⟨h1,h2⟩
    constructor <;> linarith only [h1,h2]

def renewalListDomain (B:ℕ)(a:ℝ≥0)(w:RenewalInfiniteFamily)
    (C:Set (Spatial 1))(N:ℕ):Set (SpaceTime 1):=
  (compactAbsorbingTarget C B a (renewalPhysicalOnsets B a w) (some N))ᶜ

theorem renewalListDomain_open (B:ℕ)(a:ℝ≥0)(w:RenewalInfiniteFamily)
    {C:Set (Spatial 1)}(hC:IsClosed C)(N:ℕ):
    IsOpen (renewalListDomain B a w C N):=
  (compactAbsorbingTarget_closed hC B a _ (some N)).isOpen_compl

theorem renewalListDomain_notMem_iff {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily)(C:Set (Spatial 1))(N:ℕ)(z:SpaceTime 1):
    z∉renewalListDomain B a w C N↔
       z.1∈C∧∀k<N,¬renewalActualOpenAt (timeValue z.2/renewalListScale B a k) (w k):=by
  classical
  simp only [renewalListDomain,mem_compl_iff,not_not,compactAbsorbingTarget,mem_setOf_eq]
  constructor
  · rintro ⟨hx,ht⟩
    exact ⟨hx,fun k hk ho=>ht k hk ((renewalPhysicalOnsets_open_iff hB ha w k _).mpr ho)⟩
  · rintro ⟨hx,ht⟩
    exact ⟨hx,fun k hk ho=>ht k hk ((renewalPhysicalOnsets_open_iff hB ha w k _).mp ho)⟩

/-- Joint closed absorbing target, including all phase variables.
Finite list need not be represented by a countable rational
time approximation to contact; the exact closed gate is used. -/
theorem renewalListJointTarget_closed {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(N:ℕ):
    IsClosed {v:RenewalInfiniteFamily×SpaceTime 1|v.2∉renewalListDomain B a v.1 C N}:=by
  let A:Set (RenewalInfiniteFamily×SpaceTime 1):={v|v.2.1∈C}
  let D (k:ℕ):Set (RenewalInfiniteFamily×SpaceTime 1):=
    {v|¬renewalActualOpenAt (timeValue v.2.2/renewalListScale B a k) (v.1 k)}
  have he:{v:RenewalInfiniteFamily×SpaceTime 1|v.2∉renewalListDomain B a v.1 C N}=
      A∩⋂k∈Iio N,D k:=by
    ext v
    rw [mem_setOf_eq,renewalListDomain_notMem_iff hB ha _ _ _ _]
    simp [A,D]
  rw [he]
  apply (hC.preimage continuous_snd.fst).inter
  apply isClosed_biInter
  intro k hk
  let f:RenewalInfiniteFamily×SpaceTime 1→RenewalPhase×ℝ:=
    fun v=>(v.1 k,timeValue v.2.2/renewalListScale B a k)
  have hf:Continuous f:=((continuous_apply k).comp continuous_fst).prodMk
    ((continuous_timeValue.comp continuous_snd.snd).div_const _)
  exact (renewalActualOpenAt_joint_open.preimage hf).isClosed_compl

abbrev RenewalListSample:=RenewalInfiniteFamily×(SpaceTime 1×SpatialPath 1)

def renewalListRunTime (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(N:ℕ)
    (v:RenewalListSample):ℝ≥0∞:=
  exitTime .forward (renewalListDomain B a v.1 C N) v.2.1 v.2.2

theorem renewalListRunTime_joint_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(N:ℕ):
    Measurable (renewalListRunTime B a C N):=by
  apply measurable_of_Iic
  intro R
  by_cases hR:R=⊤
  · rw [hR,Iic_top,preimage_univ]
    exact MeasurableSet.univ
  · let I:=Icc (0:ℝ≥0) R.toNNReal
    letI:CompactSpace I:=isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
    let F:RenewalListSample×I→RenewalInfiniteFamily×SpaceTime 1:=
      fun v=>(v.1.1,trajectory .forward v.1.2.1 v.1.2.2 v.2.val)
    have hF:Continuous F:=continuous_fst.fst.prodMk
      ((actual_trajectory_all_continuous .forward).comp
        (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)))
    let A:Set (RenewalListSample×I):=
      F ⁻¹' {v|v.2∉renewalListDomain B a v.1 C N}
    have hA:IsClosed A:=(renewalListJointTarget_closed hB ha hC N).preimage hF
    have he:renewalListRunTime B a C N ⁻¹' Iic R=Prod.fst '' A:=by
      ext v
      change exitTime .forward (renewalListDomain B a v.1 C N) v.2.1 v.2.2≤R↔_
      rw [←ENNReal.coe_toNNReal hR,exitTime_le_iff_hit (renewalListDomain_open B a _ hC N)]
      constructor
      · rintro ⟨u,hu,hHit⟩
        exact ⟨(v,⟨u,zero_le,hu⟩),hHit,rfl⟩
      · rintro ⟨⟨v,u⟩,hHit,rfl⟩
        exact ⟨u.val,u.property.2,hHit⟩
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ hA).measurableSet

/-- Exact finite-list transform at selected older-clock scale H.
Every deterministic realized clock list is allowed, every initial
pole x∈C, and every positive H; no factor of the list length. -/
theorem renewalList_actual_delay {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {z:SpaceTime 1}(hx:z.1∈C){H:ℝ}(hH:0<H):
    actualExpectedDefect .forward (renewalListDomain (2*K) a w C N) H z≤
      65536*√(a:ℝ)/H:=by
  have hB:0<2*K:=by omega
  have h:=actual_literal_anchor_delay hK Clock.forward ha (renewalPhysicalOnsets (2*K) a w)
    (renewalPhysicalOnsets_sep hB ha w) hC hCn (some N) z hH
  rw [infDist_zero_of_mem hx,add_zero] at h
  exact h.trans (min_le_right _ _)

/-- Every fixed clock list returns almost surely under the actual
Wiener measure. Uniform θ-dependent clocks do not alter the
measurable full run law. -/
theorem renewalList_actual_finite {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalInfiniteFamily){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (z:SpaceTime 1):
    ∀ᵐp∂wienerMeasure 1,renewalListRunTime (2*K) a C N (w,z,p)≠⊤:=by
  have hB:0<2*K:=by omega
  exact (actual_anchor_finite_list (N:=N) hK Clock.forward ha (renewalPhysicalOnsets (2*K) a w)
    (fun k _=>renewalPhysicalOnsets_sep hB ha w k) hC hCn).2.2 z

end Caloric.Actual
