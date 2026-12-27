import Caloric.ActualRenewalClockProductScale
import Caloric.ActualNormalizedClockList

/-! Exact interface between the original physical renewalTailDomain
and the primary lane's literal normalized Lemma7 actualListDomain.
Only the retained contiguous clock coordinates appear. This
source is intended for primary integration once its uncompiled
normalized list dependencies are actually available. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 900000

lemma normalizedListScale_eq_pow (B l:ℕ):
    normalizedListScale B (l+1)=(B:ℝ≥0)^l:=by
  apply NNReal.eq
  simp [normalizedListScale]
  rfl

theorem normalizedListDomain_eq_renewalTail {l B:ℕ}(hB:0<B)
    (g:RenewalFamily (l+1))(C:Set (Spatial 1)):
    actualListDomain C (normalizedListLength B (l+1))
      (normalizedListOnset B (l+1)) g=
      renewalTailDomain B ((B:ℝ≥0)^l) g C 0:=by
  let a:ℝ≥0:=(B:ℝ≥0)^l
  let w:=renewalTailFamily 0 g
  have ha:0<a:=by unfold a;positivity
  have hScale:normalizedListScale B (l+1)=a:=normalizedListScale_eq_pow B l
  ext z
  have hOpen (i:Fin (l+1)):
      timeValue z.2∈clockOpenWindows (normalizedListLength B (l+1) i)
        (normalizedListOnset B (l+1) g i)↔
        renewalActualOpenAt (timeValue z.2/renewalListScale B a i.val) (g i):=by
    have hLen:normalizedListLength B (l+1) i=renewalListScale B a i.val:=by
      unfold normalizedListLength renewalListScale
      rw [hScale]
    have hPhase:w i.val=g i:=by simp [w,renewalTailFamily,i.isLt]
    have hOn:normalizedListOnset B (l+1) g i=renewalPhysicalOnsets B a w i.val:=by
      funext j
      unfold normalizedListOnset renewalPhysicalOnsets
      rw [hLen,hPhase]
    rw [hLen,hOn,renewalPhysicalOnsets_open_iff hB ha,hPhase]
  have he:z∉actualListDomain C (normalizedListLength B (l+1))
      (normalizedListOnset B (l+1)) g↔z∉renewalTailDomain B a g C 0:=by
    rw [renewalTailDomain_notMem_iff hB ha]
    change ¬(z.1∉C∨timeValue z.2∈listWindowOpen (normalizedListLength B (l+1))
      (normalizedListOnset B (l+1) g))↔_
    unfold listWindowOpen
    simp only [mem_iUnion,not_or,not_not,not_exists]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun i _ hh=>h i ((hOpen i).mpr hh)⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun i hh=>h i (Nat.zero_le i.val) ((hOpen i).mp hh)⟩
  simpa only [not_not] using not_congr he

/-- The actual physical finite list, normalized by newest true
length, is exactly the actual normalized list in Lemma7. -/
theorem actualPhysicalTailDomain_eq_normalizedList {n B:ℕ}(hB:0<B)
    {a:ℝ≥0}(ha:0<a)(w:RenewalFamily (n+1))(C:Set (Spatial 1)){m:ℕ}(hm:m≤n):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    actualParabolicNormalizedDomain d (renewalTailDomain B a w C m)=
      actualListDomain (renewalNormalizedCarrier d C) (normalizedListLength B (n-m+1))
        (normalizedListOnset B (n-m+1)) g:=by
  intro d g
  rw [renewalTailDomain_youngest_normalization hB ha w C hm,
    normalizedListDomain_eq_renewalTail hB]

theorem actualPhysicalTailExit_eq_normalizedList {n B:ℕ}(hB:0<B)
    {a:ℝ≥0}(ha:0<a)(w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsClosed C)
    {m:ℕ}(hm:m≤n)(z:SpaceTime 1)(p:SpatialPath 1):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    renewalTailRunTime B a C m (w,z,p)=(d:ℝ≥0∞)*
      actualListExitTime (renewalNormalizedCarrier d C) (normalizedListLength B (n-m+1))
        (normalizedListOnset B (n-m+1)) g (actualParabolicNormalize d z,spatialPathScale d p):=by
  intro d g
  have hd:=renewalYoungestLength_pos hB ha n
  unfold renewalTailRunTime actualListExitTime
  rw [actualParabolicExit_scale hd (renewalTailDomain_open B a w hC m),
    actualPhysicalTailDomain_eq_normalizedList hB ha w C hm]

theorem actualPhysicalTailKernel_eq_normalizedList {n B:ℕ}(hB:0<B)
    {a:ℝ≥0}(ha:0<a)(w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsClosed C)
    {m:ℕ}(hm:m≤n)(z:SpaceTime 1):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    Measure.map (actualParabolicNormalize d)
      (actualPhysicalHitKernel (renewalTailDomain_open B a w hC m) z)=
    actualPhysicalHitKernel (actualListDomain_open (renewalNormalizedCarrier_closed d hC)
      (normalizedListLength B (n-m+1)) (normalizedListOnset B (n-m+1)) g)
      (actualParabolicNormalize d z):=by
  intro d g
  have hd:=renewalYoungestLength_pos hB ha n
  have h:=actualPhysicalHitKernel_parabolic_scale hd (renewalTailDomain_open B a w hC m) z
  -- Kernel proof arguments are proof-irrelevant, and domain equality is exact.
  have he:=actualPhysicalTailDomain_eq_normalizedList hB ha w C hm
  have hk (A D:Set (SpaceTime 1))(hA:IsOpen A)(hD:IsOpen D)(hEq:A=D)(x:SpaceTime 1):
      actualPhysicalHitKernel hA x=actualPhysicalHitKernel hD x:=by subst D;rfl
  exact h.trans (hk _ _ _ _ he (actualParabolicNormalize d z))

end Caloric.Actual
