import Caloric.ActualRenewalOnsets
import Mathlib.MeasureTheory.Group.Measure

/-! Draft measure-preserving renewal suspension flow. The proof
uses countable measurable branches of the true random gap sequence
and genuine Lebesgue translation, not assumed stationarity. -/
noncomputable section
open scoped ENNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Function

abbrev RenewalPhase := RenewalSample×ℝ

def renewalBranch (j : ℤ) (h : ℝ) (w : RenewalPhase) : RenewalPhase :=
  (palmShift j w.1,w.2+h-palmOnset w.1 j)

theorem renewalBranch_measurable (j : ℤ) (h : ℝ) :
    Measurable (renewalBranch j h) :=
  ((palmShift_measurable j).comp measurable_fst).prodMk
    ((measurable_snd.add_const h).sub ((palmOnset_measurable j).comp measurable_fst))

theorem renewalBranch_inverse (j : ℤ) (h : ℝ) (w : RenewalPhase) :
    renewalBranch (-j) (-h) (renewalBranch j h w)=w := by
  obtain ⟨ω,u⟩:=w
  apply Prod.ext
  · change palmShift (-j) (palmShift j ω)=ω
    rw [palmShift_shift,neg_add_cancel,palmShift_zero]
  · change (u+h-palmOnset ω j)+ -h-palmOnset (palmShift j ω) (-j)=u
    have hh := palmOnset_cocycle ω j (-j)
    rw [add_neg_cancel,palmOnset_zero] at hh
    linarith

def renewalBranchEquiv (j : ℤ) (h : ℝ) : RenewalPhase≃ᵐRenewalPhase where
  toFun:=renewalBranch j h
  invFun:=renewalBranch (-j) (-h)
  left_inv:=renewalBranch_inverse j h
  right_inv:=by intro w;simpa only [neg_neg] using renewalBranch_inverse (-j) (-h) w
  measurable_toFun:=renewalBranch_measurable j h
  measurable_invFun:=renewalBranch_measurable (-j) (-h)

/-- Each fixed-index suspension branch preserves the unrestricted
Palm-times-Lebesgue measure exactly. -/
theorem renewalBranch_preserving (j : ℤ) (h : ℝ) :
    MeasurePreserving (renewalBranch j h) (renewalPalm.prod volume) (renewalPalm.prod volume) := by
  constructor
  · exact renewalBranch_measurable j h
  · ext E hE
    rw [Measure.map_apply (renewalBranch_measurable j h) hE,
      Measure.prod_apply ((renewalBranch_measurable j h) hE),Measure.prod_apply hE]
    let F (ω : RenewalSample) := volume (Prod.mk ω ⁻¹' E)
    have hF : Measurable F := measurable_measure_prodMk_left hE
    have he (ω : RenewalSample) :
        volume (Prod.mk ω ⁻¹' (renewalBranch j h ⁻¹' E))=F (palmShift j ω) := by
      let d := h-palmOnset ω j
      let T := (fun u : ℝ=>u+d)
      have hP := measurePreserving_add_right (volume : Measure ℝ) d
      have hS : Prod.mk ω ⁻¹' (renewalBranch j h ⁻¹' E)=T ⁻¹' (Prod.mk (palmShift j ω) ⁻¹' E) := by
        ext u
        change (palmShift j ω,u+h-palmOnset ω j)∈E ↔ (palmShift j ω,u+d)∈E
        unfold d
        rw [add_sub_assoc]
      rw [hS,←Measure.map_apply hP.measurable (measurable_prodMk_left hE),hP.map_eq]
    simp_rw [he]
    rw [←lintegral_map hF (palmShift_measurable j),palmShift_map j]

def renewalCell (h : ℝ) (j : ℤ) : Set RenewalPhase :=
  renewalPhaseDomain∩{w | palmCycle w.1 (w.2+h)=j}

theorem renewalCell_measurable (h : ℝ) (j : ℤ) : MeasurableSet (renewalCell h j) := by
  unfold renewalCell
  apply renewalPhaseDomain_measurable.inter
  exact (palmCycle_measurable.comp (measurable_fst.prodMk (measurable_snd.add_const h)))
    (measurableSet_singleton j)

theorem renewalCell_union (h : ℝ) : (⋃ j : ℤ,renewalCell h j)=renewalPhaseDomain := by
  ext w
  simp only [renewalCell,mem_iUnion,mem_inter_iff,mem_setOf_eq]
  exact ⟨fun ⟨j,hw,_⟩=>hw,fun hw=>⟨palmCycle w.1 (w.2+h),hw,rfl⟩⟩

theorem renewalCell_disjoint (h : ℝ) : Pairwise (Disjoint on renewalCell h) := by
  intro i j hij
  change Disjoint (renewalCell h i) (renewalCell h j)
  rw [Set.disjoint_left]
  intro w hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- Branch membership in the phase domain is exactly the actual
half-open cycle selection. -/
theorem renewalBranch_mem_phase_iff (w : RenewalPhase) (h : ℝ) (j : ℤ) :
    renewalBranch j h w∈renewalPhaseDomain↔palmCycle w.1 (w.2+h)=j := by
  rw [palmCycle_eq_iff]
  change (0≤w.2+h-palmOnset w.1 j ∧
    w.2+h-palmOnset w.1 j<renewalGap (palmShift j w.1) 0) ↔
    (palmOnset w.1 j≤w.2+h ∧ w.2+h<palmOnset w.1 (j+1))
  rw [renewalGap_shift,zero_add,palmOnset_succ]
  constructor
  · rintro ⟨h1,h2⟩;constructor <;> linarith
  · rintro ⟨h1,h2⟩;constructor <;> linarith

theorem renewalCell_branch_image (h : ℝ) (j : ℤ) :
    renewalBranch j h '' renewalCell h j=renewalCell (-h) (-j) := by
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(renewalBranch_mem_phase_iff u h j).mpr hu.2,?_⟩
    exact (renewalBranch_mem_phase_iff _ _ _).mp (by rw [renewalBranch_inverse];exact hu.1)
  · intro hw
    let u := renewalBranch (-j) (-h) w
    have hInv : renewalBranch j h u=w := by
      unfold u
      simpa using renewalBranch_inverse (-j) (-h) w
    refine ⟨u,⟨(renewalBranch_mem_phase_iff _ _ _).mpr hw.2,?_⟩,hInv⟩
    exact (renewalBranch_mem_phase_iff _ _ _).mp (by rw [hInv];exact hw.1)

def renewalPhaseShift (h : ℝ) (w : RenewalPhase) : RenewalPhase :=
  renewalBranch (palmCycle w.1 (w.2+h)) h w

theorem renewalPhaseShift_measurable (h : ℝ) : Measurable (renewalPhaseShift h) := by
  -- Countable measurable branches, locally determined by the exact cycle.
  let N (w : RenewalPhase) := palmCycle w.1 (w.2+h)
  have hN : Measurable N := palmCycle_measurable.comp
    (measurable_fst.prodMk (measurable_snd.add_const h))
  intro E hE
  have he : renewalPhaseShift h ⁻¹' E=⋃ j : ℤ,({w | N w=j}∩renewalBranch j h ⁻¹' E) := by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hw
      exact ⟨N w,rfl,hw⟩
    · rintro ⟨j,hj,hw⟩
      simpa [renewalPhaseShift,N] using (by rwa [←hj] at hw)
  rw [he]
  exact MeasurableSet.iUnion fun j=>(hN (measurableSet_singleton j)).inter
    ((renewalBranch_measurable j h) hE)

theorem renewalPhaseShift_restrict_preserving (h : ℝ) :
    MeasurePreserving (renewalPhaseShift h)
      ((renewalPalm.prod volume).restrict renewalPhaseDomain)
      ((renewalPalm.prod volume).restrict renewalPhaseDomain) := by
  let μ := renewalPalm.prod (volume : Measure ℝ)
  let S := renewalPhaseShift h
  have hm : Measurable S := renewalPhaseShift_measurable h
  refine ⟨hm,?_⟩
  ext E hE
  rw [Measure.map_apply hm hE,Measure.restrict_apply (hm hE),Measure.restrict_apply hE]
  change μ (S ⁻¹' E∩renewalPhaseDomain)=μ (E∩renewalPhaseDomain)
  let A (j : ℤ) := renewalCell h j∩renewalBranch j h ⁻¹' E
  let B (j : ℤ) := renewalCell (-h) (-j)∩E
  have hA : (⋃ j,A j)=S ⁻¹' E∩renewalPhaseDomain := by
    ext w
    simp only [A,renewalCell,mem_iUnion,mem_inter_iff,mem_preimage,mem_setOf_eq]
    constructor
    · rintro ⟨j,⟨hw,hj⟩,he⟩
      exact ⟨by simpa [S,renewalPhaseShift,hj] using he,hw⟩
    · rintro ⟨he,hw⟩
      exact ⟨palmCycle w.1 (w.2+h),⟨hw,rfl⟩,he⟩
  have hB : (⋃ j,B j)=E∩renewalPhaseDomain := by
    ext w
    simp only [B,renewalCell,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · rintro ⟨j,⟨hw,hj⟩,he⟩;exact ⟨he,hw⟩
    · rintro ⟨he,hw⟩
      exact ⟨-palmCycle w.1 (w.2+(-h)),⟨hw,by simp⟩,he⟩
  have hAM (j) : MeasurableSet (A j) :=
    (renewalCell_measurable h j).inter ((renewalBranch_measurable j h) hE)
  have hBM (j) : MeasurableSet (B j) := (renewalCell_measurable (-h) (-j)).inter hE
  have hAD : Pairwise (Disjoint on A) := by
    intro i j hij
    exact (renewalCell_disjoint h hij).mono inter_subset_left inter_subset_left
  have hBD : Pairwise (Disjoint on B) := by
    intro i j hij
    exact (renewalCell_disjoint (-h) (show -i≠-j from fun he=>hij (neg_injective he))).mono
      inter_subset_left inter_subset_left
  have hEq (j) : μ (A j)=μ (B j) := by
    have hSet : A j=renewalBranch j h ⁻¹' B j := by
      ext w
      change (w∈renewalCell h j ∧ renewalBranch j h w∈E)↔
        (renewalBranch j h w∈renewalCell (-h) (-j) ∧ renewalBranch j h w∈E)
      have he : w∈renewalCell h j ↔ renewalBranch j h w∈renewalCell (-h) (-j) := by
        rw [←renewalCell_branch_image]
        constructor
        · exact fun hw=>⟨w,hw,rfl⟩
        · rintro ⟨u,hu,he⟩
          exact ((renewalBranchEquiv j h).injective he) ▸ hu
      rw [he]
    rw [hSet]
    exact (renewalBranch_preserving j h).measure_preimage (hBM j).nullMeasurableSet
  rw [←hA,←hB,measure_iUnion hAD hAM,measure_iUnion hBD hBM]
  simp_rw [hEq]

theorem renewalClock_stationary (h : ℝ) :
    Measure.map (renewalPhaseShift h) renewalClockMeasure=renewalClockMeasure := by
  unfold renewalClockMeasure
  rw [Measure.map_smul, (renewalPhaseShift_restrict_preserving h).map_eq]
  exact (renewalPhaseShift_measurable h).aemeasurable

/-- Actual physical window onsets after moving the origin by h:
the integer cycle reindexing leaves the union of open windows
exactly translated in physical time. -/
def renewalOnset (w : RenewalPhase) (j : ℤ) := palmOnset w.1 j-w.2

theorem renewalOnset_shift (w : RenewalPhase) (h : ℝ) (j : ℤ) :
    renewalOnset (renewalPhaseShift h w) j=
      renewalOnset w (palmCycle w.1 (w.2+h)+j)-h := by
  unfold renewalOnset renewalPhaseShift renewalBranch
  rw [palmOnset_cocycle]
  ring

end Caloric.Actual
