import Caloric.ActualMarkovTests
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-! Upper grid approximations to the true first exit, retaining the
strict τ<t convention. The stopping grid events depend on the past
at their right endpoint, even when the boundary contact is tangential.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def pastRestriction {n : ℕ} {r s : ℝ≥0} (h : r≤s) (q : CoordinatePast n s) :
    CoordinatePast n r :=
  fun i t=>q i ⟨t.val,t.property.trans h⟩

theorem pastRestriction_measurable {n : ℕ} {r s : ℝ≥0} (h : r≤s) :
    Measurable (@pastRestriction n r s h) :=
  measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (fun t=>
    (measurable_pi_apply (⟨t.val,t.property.trans h⟩ : PastClock s)).comp (measurable_pi_apply i)))

@[simp] theorem pastRestriction_coordPast {n : ℕ} {r s : ℝ≥0} (h : r≤s) (p : SpatialPath n) :
    pastRestriction h (coordPast s p)=coordPast r p := rfl

def exitGridTime (t : ℝ≥0) (N j : ℕ) : ℝ≥0 :=
  t*(j:ℝ≥0)/(N+1:ℕ)

@[simp] theorem exitGridTime_zero (t : ℝ≥0) (N : ℕ) : exitGridTime t N 0=0 := by simp [exitGridTime]

theorem exitGridTime_mono (t : ℝ≥0) (N : ℕ) : Monotone (exitGridTime t N) := by
  intro i j hij
  unfold exitGridTime
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) zero_le) zero_le

theorem exitGridTime_strictMono {t : ℝ≥0} (ht : 0<t) (N : ℕ) :
    StrictMono (exitGridTime t N) := by
  intro i j hij
  unfold exitGridTime
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) ht) (by positivity)

@[simp] theorem exitGridTime_end (t : ℝ≥0) (N : ℕ) : exitGridTime t N (N+1)=t := by
  unfold exitGridTime
  exact mul_div_cancel_right₀ _ (by positivity)

theorem exitGridTime_lt_end {t : ℝ≥0} (ht : 0<t) {N j : ℕ} (hj : j≤N) :
    exitGridTime t N j<t := by
  calc
    _<exitGridTime t N (N+1) := exitGridTime_strictMono ht N (show j < N+1 by omega)
    _=t := exitGridTime_end t N

def exitGridCell {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) (N j : ℕ) : Set (SpatialPath n) :=
  {p | (exitGridTime t N (j-1):ℝ≥0∞)<exitTime c Ω z p ∧
    exitTime c Ω z p≤(exitGridTime t N j:ℝ≥0∞)}

theorem exitGridCell_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) (N j : ℕ) :
    MeasurableSet (exitGridCell c Ω z t N j) := by
  exact (measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_le (exitTime_measurable hΩ z) measurable_const)

theorem exitGridCell_past {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n)
    (t : ℝ≥0) (N j : ℕ) :
    ∃ A : Set (CoordinatePast n (exitGridTime t N j)),MeasurableSet A ∧
      exitGridCell c Ω z t N j=coordPast (exitGridTime t N j) ⁻¹' A := by
  let s := exitGridTime t N j
  let r := exitGridTime t N (j-1)
  have hrs : r≤s := exitGridTime_mono t N (Nat.sub_le _ _)
  let A := pastHitEvent c Ω z s \ (pastRestriction hrs ⁻¹' pastHitEvent c Ω z r)
  refine ⟨A,(pastHitEvent_measurable _ _ _ _).diff ((pastRestriction_measurable hrs) (pastHitEvent_measurable _ _ _ _)),?_⟩
  have he₁ := finite_exit_event_past_preimage (c:=c) hΩ hC z s
  have he₂ := finite_exit_event_past_preimage (c:=c) hΩ hC z r
  ext p
  have hs : coordPast s p∈pastHitEvent c Ω z s↔exitTime c Ω z p≤(s:ℝ≥0∞) := by
    change p∈coordPast s ⁻¹' pastHitEvent c Ω z s↔_
    rw [←he₁]
    rfl
  have hr : coordPast r p∈pastHitEvent c Ω z r↔exitTime c Ω z p≤(r:ℝ≥0∞) := by
    change p∈coordPast r ⁻¹' pastHitEvent c Ω z r↔_
    rw [←he₂]
    rfl
  simp [exitGridCell,A,pastRestriction_coordPast,hs,hr,and_comm,r,s]

def exitGridCovered {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) (N : ℕ) : Set (SpatialPath n) :=
  {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p≤(exitGridTime t N N:ℝ≥0∞)}

theorem exitGridCovered_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) :
    MeasurableSet (exitGridCovered c Ω z t N) :=
  (measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_le (exitTime_measurable hΩ z) measurable_const)

theorem exitGridCell_disjoint {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) {i j : ℕ} (hij : i≠j) :
    Disjoint (exitGridCell c Ω z t N i) (exitGridCell c Ω z t N j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · have h := exitGridTime_mono t N (show i ≤ j-1 by omega)
    exact hj.1.not_ge (hi.2.trans (by exact_mod_cast h))
  · have h := exitGridTime_mono t N (show j ≤ i-1 by omega)
    exact hi.1.not_ge (hj.2.trans (by exact_mod_cast h))

/-- The union of all interior grid cells is the true nonzero exit
event through the last interior time; proof by finite telescoping,
without a chosen deterministic path hitting time. -/
theorem exitGridCovered_eq_union {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) :
    exitGridCovered c Ω z t N=⋃ j∈Finset.Icc 1 N,exitGridCell c Ω z t N j := by
  classical
  ext p
  constructor
  · intro hp
    let T := exitTime c Ω z p
    let S : Set ℕ := {j | T≤(exitGridTime t N j:ℝ≥0∞)}
    have hS : S.Nonempty := ⟨N,hp.2⟩
    let j := Nat.find hS
    have hj : T≤(exitGridTime t N j:ℝ≥0∞) := Nat.find_spec hS
    have hjN : j≤N := Nat.find_min' hS hp.2
    have hj1 : 1≤j := by
      by_contra! h
      have hz : j=0 := by omega
      rw [hz,exitGridTime_zero] at hj
      exact hp.1.not_ge hj
    have hpast : (exitGridTime t N (j-1):ℝ≥0∞)<T := by
      apply lt_of_not_ge
      intro hh
      have hh' := Nat.find_min' hS hh
      omega
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj1,hjN⟩,hpast,hj⟩
  · intro hp
    obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp hp
    have h := exitGridTime_mono t N (Finset.mem_Icc.mp hj).2
    exact ⟨zero_le.trans_lt hh.1,hh.2.trans (by exact_mod_cast h)⟩

/-- Ceiling of the physical exit ratio. Capped by t when outside.
The measurable map serves only as the grid approximation, not the
definition of the true first exit. -/
def exitGridIndex {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) (N : ℕ) (p : SpatialPath n) : ℕ :=
  if exitTime c Ω z p=∞ then N+1 else
    min (N+1) ⌈((exitTime c Ω z p).toReal/(t:ℝ))*((N:ℝ)+1)⌉₊

def exitGridApprox {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (t : ℝ≥0) (N : ℕ) (p : SpatialPath n) : ℝ≥0 :=
  exitGridTime t N (exitGridIndex c Ω z t N p)

theorem exitGridIndex_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) :
    Measurable (exitGridIndex c Ω z t N) := by
  unfold exitGridIndex
  have hm := exitTime_measurable (c:=c) hΩ z
  apply Measurable.ite (hm (measurableSet_singleton ∞)) measurable_const
  apply measurable_const.min
  exact Nat.measurable_ceil.comp (((ENNReal.measurable_toReal.comp hm).div_const _).mul_const _)

theorem exitGridApprox_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) :
    Measurable (exitGridApprox c Ω z t N) :=
  (measurable_of_countable (exitGridTime t N)).comp (exitGridIndex_measurable hΩ z t N)

/-- The actual ceiling rounding equals the right endpoint on each
proved grid event. -/
theorem exitGridApprox_on_cell {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) {N j : ℕ} (hj : 1≤j ∧ j≤N)
    {p : SpatialPath n} (hp : p∈exitGridCell c Ω z t N j) :
    exitGridApprox c Ω z t N p=exitGridTime t N j := by
  have hf : exitTime c Ω z p≠∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hp.2
  let T := (exitTime c Ω z p).toReal
  have hT : 0≤T := ENNReal.toReal_nonneg
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hN : 0<(N:ℝ)+1 := by positivity
  have h₁ : (exitGridTime t N (j-1):ℝ)<T := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hf).2 hp.1
    simpa using h
  have h₂ : T≤(exitGridTime t N j:ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top hp.2
    simpa using h
  have hl : ((j-1:ℕ):ℝ)<T/(t:ℝ)*((N:ℝ)+1) := by
    unfold exitGridTime at h₁
    push_cast at h₁
    rw [NNReal.coe_sub (show (1:ℝ≥0)≤(j:ℝ≥0) by exact_mod_cast hj.1)] at h₁
    push_cast at h₁
    rw [Nat.cast_sub hj.1]
    rw [div_lt_iff₀ hN] at h₁
    rw [div_mul_eq_mul_div,lt_div_iff₀ htR,mul_comm ((j:ℝ)-((1:ℕ):ℝ))]
    simpa using h₁
  have hu : T/(t:ℝ)*((N:ℝ)+1)≤(j:ℝ) := by
    unfold exitGridTime at h₂
    push_cast at h₂
    rw [le_div_iff₀ hN] at h₂
    rw [div_mul_eq_mul_div,div_le_iff₀ htR]
    nlinarith
  have hceil : ⌈T/(t:ℝ)*((N:ℝ)+1)⌉₊=j := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr hu
    · have hh : j-1<⌈T/(t:ℝ)*((N:ℝ)+1)⌉₊ := (Nat.lt_ceil).mpr hl
      omega
  unfold exitGridApprox exitGridIndex
  rw [if_neg hf,show (exitTime c Ω z p).toReal=T from rfl,hceil,min_eq_right (by omega)]


/-- The retained grid event never includes deterministic terminal
exits; every positive earlier exit is eventually retained. -/
theorem exitGridCovered_subset_strict {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) (N : ℕ) :
    exitGridCovered c Ω z t N⊆{p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)} := by
  intro p hp
  exact ⟨hp.1,hp.2.trans_lt (by exact_mod_cast exitGridTime_lt_end ht (le_rfl : N≤N))⟩

theorem exitGridCovered_eventually {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) (p : SpatialPath n)
    (hp : 0<exitTime c Ω z p) (hp' : exitTime c Ω z p<(t:ℝ≥0∞)) :
    ∀ᶠ N in atTop,p∈exitGridCovered c Ω z t N := by
  have hfin : exitTime c Ω z p≠∞ := ne_top_of_lt hp'
  let T := (exitTime c Ω z p).toReal
  have hT : T<(t:ℝ) := by
    exact_mod_cast (ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top).2 hp'
  have hT0 : 0≤T := ENNReal.toReal_nonneg
  obtain ⟨M,hM⟩ := exists_nat_gt (T/((t:ℝ)-T))
  filter_upwards [eventually_ge_atTop M] with N hN
  refine ⟨hp,?_⟩
  have hgap : 0<(t:ℝ)-T := sub_pos.mpr hT
  have h := (div_lt_iff₀ hgap).mp hM
  have hh : (t:ℝ)-T≥0 := hgap.le
  have hb : T≤(N:ℝ)*((t:ℝ)-T) :=
    h.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hh)
  have hgrid : T≤(exitGridTime t N N:ℝ) := by
    unfold exitGridTime
    push_cast
    apply (le_div_iff₀ (by positivity : 0<(N:ℝ)+1)).mpr
    linarith
  have hreal : (exitTime c Ω z p).toNNReal≤exitGridTime t N N := by
    exact_mod_cast hgrid
  rw [←ENNReal.coe_toNNReal hfin]
  exact_mod_cast hreal

/-- On an interior grid cell, strict rounding from above differs
from the actual exit by at most one mesh width. -/
theorem exitGridApprox_error {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) {N : ℕ} {p : SpatialPath n}
    (hp : p∈exitGridCovered c Ω z t N) :
    dist (exitGridApprox c Ω z t N p) (exitTime c Ω z p).toNNReal≤(t:ℝ)/((N:ℝ)+1) := by
  rw [exitGridCovered_eq_union] at hp
  obtain ⟨j,hj,hcell⟩ := mem_iUnion₂.mp hp
  have hj' := Finset.mem_Icc.mp hj
  have hfin : exitTime c Ω z p≠∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hcell.2
  have hl := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).2 hcell.1
  have hu := ENNReal.toReal_mono ENNReal.coe_ne_top hcell.2
  have hl' : (exitGridTime t N (j-1):ℝ)<(exitTime c Ω z p).toReal := by simpa using hl
  have hu' : (exitTime c Ω z p).toReal≤(exitGridTime t N j:ℝ) := by simpa using hu
  rw [exitGridApprox_on_cell ht hj' hcell]
  change |(exitGridTime t N j:ℝ)-((exitTime c Ω z p).toNNReal:ℝ)|≤_
  rw [ENNReal.coe_toNNReal_eq_toReal,abs_of_nonneg (sub_nonneg.mpr hu')]
  have hwidth : (exitGridTime t N j:ℝ)-(exitGridTime t N (j-1):ℝ)=(t:ℝ)/((N:ℝ)+1) := by
    unfold exitGridTime
    push_cast
    rw [NNReal.coe_sub (show (1:ℝ≥0)≤(j:ℝ≥0) by exact_mod_cast hj'.1)]
    push_cast
    field_simp
    ring
  linarith

theorem exitGridApprox_tendsto {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) (p : SpatialPath n)
    (hp : 0<exitTime c Ω z p) (hp' : exitTime c Ω z p<(t:ℝ≥0∞)) :
    Tendsto (fun N=>exitGridApprox c Ω z t N p) atTop (𝓝 (exitTime c Ω z p).toNNReal) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT : Tendsto (fun N : ℕ=>(t:ℝ)/((N:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ hT
  filter_upwards [exitGridCovered_eventually ht p hp hp'] with N hN
  exact exitGridApprox_error ht hN

end Caloric.Actual
