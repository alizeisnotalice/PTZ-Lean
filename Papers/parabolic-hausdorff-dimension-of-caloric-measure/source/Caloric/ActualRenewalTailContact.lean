import Caloric.ActualRenewalEnvironment
import Caloric.ActualRenewalListDelay

/-! Actual finite contiguous tail list m,...,newest in the source.
Relabeling and physical scale rescaling are exact, not an estimate.
A selected older omitted phase cannot affect any such first hit
except through the initially sampled position, which is precisely
the source's joint past-measurable conditional location. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

/-- Relabel contiguous tail m,...,n of the actual n+1 clocks.
Only indices <n+1−m are used; filler is never tested. -/
def renewalTailFamily {n:ℕ}(m:ℕ)(w:RenewalFamily (n+1)):RenewalInfiniteFamily:=
  fun j=>if h:m+j<n+1 then w ⟨m+j,h⟩ else w 0

theorem renewalTailFamily_measurable {n:ℕ}(m:ℕ):
    Measurable (renewalTailFamily (n:=n) m):=by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h:m+j<n+1
  · simpa [renewalTailFamily,h] using
      (measurable_pi_apply (⟨m+j,h⟩:Fin (n+1)))
  · simpa [renewalTailFamily,h] using
      (measurable_pi_apply (0:Fin (n+1)))

def renewalTailA (B:ℕ)(a:ℝ≥0)(m:ℕ):ℝ≥0:=
  (renewalListScale B a m).toNNReal

theorem renewalTailA_pos {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(m:ℕ):
    0<renewalTailA B a m:=Real.toNNReal_pos.mpr (renewalListScale_pos hB ha m)

theorem renewalTailA_scale {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(m j:ℕ):
    renewalListScale B (renewalTailA B a m) j=renewalListScale B a (m+j):=by
  unfold renewalTailA renewalListScale
  rw [Real.coe_toNNReal _ (mul_nonneg a.coe_nonneg (anchorRad_pos hB _).le)]
  simp only [anchorRad,pow_add]
  ring

def renewalTailDomain {n:ℕ}(B:ℕ)(a:ℝ≥0)(w:RenewalFamily (n+1))
    (C:Set (Spatial 1))(m:ℕ):Set (SpaceTime 1):=
  renewalListDomain B (renewalTailA B a m) (renewalTailFamily m w) C (n+1-m)

theorem renewalTailDomain_open {n:ℕ}(B:ℕ)(a:ℝ≥0)(w:RenewalFamily (n+1))
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ):
    IsOpen (renewalTailDomain B a w C m):=
  renewalListDomain_open B _ _ hC _

/-- Literal membership in the original tail list, without any added
filler phase. Every selected clock must actually be closed. -/
theorem renewalTailDomain_notMem_iff {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1))(m:ℕ)(z:SpaceTime 1):
    z∉renewalTailDomain B a w C m↔z.1∈C∧
      ∀i:Fin (n+1),m≤(i:ℕ)→
        ¬renewalActualOpenAt (timeValue z.2/renewalListScale B a i.val) (w i):=by
  change z∉renewalListDomain B (renewalTailA B a m) (renewalTailFamily m w) C (n+1-m)↔_
  rw [renewalListDomain_notMem_iff hB (renewalTailA_pos hB ha m)]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro i hi
    let j:=i.val-m
    have hJ:j<n+1-m:=by have :=i.isLt;omega
    have hMJ:m+j<n+1:=by omega
    have he:m+j=i.val:=by omega
    have he':(⟨m+j,hMJ⟩:Fin (n+1))=i:=Fin.ext he
    have H:=h j hJ
    rw [renewalTailA_scale hB ha m j,he,renewalTailFamily,dif_pos hMJ,he'] at H
    exact H
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro j hj
    have hMJ:m+j<n+1:=by omega
    rw [renewalTailA_scale hB ha m j,renewalTailFamily,dif_pos hMJ]
    exact h ⟨m+j,hMJ⟩ (by dsimp;omega)

theorem renewalTailDomain_nested {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)){l m:ℕ}(hlm:l≤m):
    renewalTailDomain B a w C m⊆renewalTailDomain B a w C l:=by
  intro z hz
  by_cases h:z∈renewalTailDomain B a w C l
  · exact h
  · have h1:=(renewalTailDomain_notMem_iff hB ha w C l z).mp h
    exact False.elim (((renewalTailDomain_notMem_iff hB ha w C m z).mpr
      ⟨h1.1,fun i hi=>h1.2 i (hlm.trans hi)⟩) hz)

theorem renewalTailDomain_outside_C {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1))(m:ℕ)(z:SpaceTime 1)
    (hz:z∉renewalTailDomain B a w C m):z.1∈C:=
  ((renewalTailDomain_notMem_iff hB ha w C m z).mp hz).1

/-- Omission of any strictly older selected phase is literal
equality of the domains, so the entrance/exit time cannot inspect
that phase's future. -/
theorem renewalTailDomain_omit {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w w':RenewalFamily (n+1))(i:Fin (n+1))(hSame:∀j,j≠i→w j=w' j)
    (C:Set (Spatial 1)){m:ℕ}(hi:i.val<m):
    renewalTailDomain B a w C m=renewalTailDomain B a w' C m:=by
  classical
  ext z
  have he:z∉renewalTailDomain B a w C m↔z∉renewalTailDomain B a w' C m:=by
    rw [renewalTailDomain_notMem_iff hB ha w C m z,
      renewalTailDomain_notMem_iff hB ha w' C m z]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro j hj
      have hne:j≠i:=by intro he;subst j;omega
      rw [←hSame j hne]
      exact h j hj
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro j hj
      have hne:j≠i:=by intro he;subst j;omega
      rw [hSame j hne]
      exact h j hj
  simpa only [not_not] using not_congr he

abbrev RenewalTailSample (n:ℕ):=RenewalFamily (n+1)×(SpaceTime 1×SpatialPath 1)

def renewalTailRunTime {n:ℕ}(B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(m:ℕ)
    (v:RenewalTailSample n):ℝ≥0∞:=
  exitTime .forward (renewalTailDomain B a v.1 C m) v.2.1 v.2.2

theorem renewalTailRunTime_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(m:ℕ):
    Measurable (renewalTailRunTime (n:=n) B a C m):=by
  let F:RenewalTailSample n→RenewalInfiniteFamily×(SpaceTime 1×SpatialPath 1):=
    fun v=>(renewalTailFamily m v.1,v.2)
  have hF:Measurable F:=((renewalTailFamily_measurable m).comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun v:RenewalInfiniteFamily×(SpaceTime 1×SpatialPath 1)=>
    renewalListRunTime B (renewalTailA B a m) C (n+1-m) v)∘F)
  exact (renewalListRunTime_joint_measurable hB (renewalTailA_pos hB ha m) hC (n+1-m)).comp hF

theorem renewalTailRunTime_nested {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C){l m:ℕ}(hlm:l≤m)(v:RenewalTailSample n):
    renewalTailRunTime B a C m v≤renewalTailRunTime B a C l v:=
  exitTime_mono_domain (renewalTailDomain_open B a _ hC _) (renewalTailDomain_open B a _ hC _)
    (renewalTailDomain_nested hB ha v.1 C hlm) _ _

/-- Every actual omitted-selected tail time is Borel measurable in
the selected older clock's initial past, provided the initial
position itself is past-measurable. Fix all external phases and
continuous Wiener sample; this proves the causality premise of
the actual older-clock hazard rather than assuming it. -/
theorem renewalTailRunTime_selected_past {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(i:Fin (n+1))(g:RenewalFamily n)
    (w₀:RenewalPhase)(t₀:ℝ)(p:SpatialPath 1)(x:RenewalPhase→Spatial 1)
    (hx:Measurable[renewalPastFiltration (t₀/renewalListScale B a i.val)] x)
    {m:ℕ}(hi:i.val<m):
    Measurable[renewalPastFiltration (t₀/renewalListScale B a i.val)]
      (fun w=>renewalTailRunTime B a C m (renewalInsertClock i g w,(x w,timeMake t₀),p)):=by
  let d:=renewalTailDomain B a (renewalInsertClock i g w₀) C m
  have hD:IsOpen d:=renewalTailDomain_open B a _ hC m
  have hEq:(fun w=>renewalTailRunTime B a C m (renewalInsertClock i g w,(x w,timeMake t₀),p))=
      (fun w=>exitTime .forward d (x w,timeMake t₀) p):=by
    funext w
    unfold renewalTailRunTime
    have he:renewalTailDomain B a (renewalInsertClock i g w) C m=d:=by
      apply renewalTailDomain_omit hB ha _ _ i _ C hi
      intro j hj
      obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      rw [renewalInsertClock_other,renewalInsertClock_other]
    rw [he]
  rw [hEq]
  let F:RenewalPhase→SpaceTime 1×SpatialPath 1:=fun w=>((x w,timeMake t₀),p)
  have hF:Measurable[renewalPastFiltration (t₀/renewalListScale B a i.val)] F:=
    (hx.prodMk measurable_const).prodMk measurable_const
  change Measurable[renewalPastFiltration (t₀/renewalListScale B a i.val)]
    ((fun v:SpaceTime 1×SpatialPath 1=>exitTime .forward d v.1 v.2)∘F)
  exact (actual_exitTime_joint_measurable hD).comp hF

end Caloric.Actual
