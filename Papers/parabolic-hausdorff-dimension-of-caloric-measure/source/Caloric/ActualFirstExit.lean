import Caloric.ActualDimensions
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-! Actual first-exit infimum, Borel-law receiver, and continuous
path-space Brownian law. Existence of the latter and its strong Markov
property are separate obligations, not imposed on the paper's claims. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open ProbabilityTheory MeasureTheory Set Filter Metric

abbrev SpatialPath (n : ℕ) := C(ℝ≥0,Spatial n)
abbrev RealPath := C(ℝ≥0,ℝ)

def scalarPath {n : ℕ} (i : Fin n) (p : SpatialPath n) : RealPath where
  toFun := fun t=>p t i
  continuous_toFun := by fun_prop

@[simp] theorem scalarPath_apply {n : ℕ} (i : Fin n) (p : SpatialPath n) (t : ℝ≥0) :
    scalarPath i p t=p t i := rfl

theorem scalarPath_measurable {n : ℕ} (i : Fin n) :
    Measurable (@scalarPath n i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [scalarPath_apply]
  exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)

/-- The usual independent-coordinate n-dimensional standard
Brownian law on genuine continuous paths. This only defines the law
class; it is not an assumption of any analytic/dimension conclusion. -/
structure WienerLaw {n : ℕ} (P : Measure (SpatialPath n)) : Prop where
  probability : IsProbabilityMeasure P
  scalarBrownian : ∀ i : Fin n, IsBrownianReal (fun t p=>p t i) P
  independent : iIndepFun (fun i : Fin n=>scalarPath i) P

theorem wiener_zero_ae {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P) :
    ∀ᵐ p ∂P,p 0=0 := by
  have h : ∀ᵐ p ∂P,∀ i : Fin n,p 0 i=0 :=
    ae_all_iff.mpr (fun i=>(hP.scalarBrownian i).eval_zero_ae_eq_zero)
  filter_upwards [h] with p hp
  ext i
  simpa using hp i

inductive Clock where
  | backward
  | forward
deriving DecidableEq

def clockTime (c : Clock) (T : ℝ) (u : ℝ≥0) : ℝ :=
  match c with
  | .backward => T-(u:ℝ)
  | .forward => T+(u:ℝ)

@[simp] theorem clockTime_zero (c : Clock) (T : ℝ) :
    clockTime c T 0=T := by cases c <;> simp [clockTime]

@[fun_prop] theorem continuous_clockTime (c : Clock) (T : ℝ) :
    Continuous (clockTime c T) := by
  cases c <;> unfold clockTime <;> fun_prop

/-- Generator Δ, exactly X+√2 B_u and T±u. -/
def trajectory {n : ℕ} (c : Clock) (z : SpaceTime n) (p : SpatialPath n) (u : ℝ≥0) :
    SpaceTime n :=
  (z.1+√(2:ℝ) • p u,timeMake (clockTime c (timeValue z.2) u))

@[fun_prop] theorem continuous_trajectory {n : ℕ} (c : Clock) (z : SpaceTime n)
    (p : SpatialPath n) : Continuous (trajectory c z p) := by
  unfold trajectory
  fun_prop

@[fun_prop] theorem continuous_trajectory_joint {n : ℕ} (c : Clock) (z : SpaceTime n) :
    Continuous (fun pu : SpatialPath n×ℝ≥0=>trajectory c z pu.1 pu.2) := by
  unfold trajectory
  fun_prop

theorem trajectory_zero {n : ℕ} (c : Clock) (z : SpaceTime n)
    (p : SpatialPath n) (hp : p 0=0) : trajectory c z p 0=z := by
  simp [trajectory,hp]

/-- Outside-hitting set for an actual continuous trajectory. Starting
inside means adding t=0 to the infimum makes no difference. -/
def hitTimes {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (p : SpatialPath n) : Set ℝ≥0 := {u | trajectory c z p u∉Ω}

theorem hitTimes_closed {n : ℕ} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    (c : Clock) (z : SpaceTime n) (p : SpatialPath n) :
    IsClosed (hitTimes c Ω z p) :=
  hΩ.isClosed_compl.preimage (continuous_trajectory c z p)

/-- First actual exit, with +∞ for a path that never exits. -/
def exitTime {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (p : SpatialPath n) : ℝ≥0∞ := by
  classical
  exact if (hitTimes c Ω z p).Nonempty then ↑(sInf (hitTimes c Ω z p)) else ∞

theorem exitTime_of_nonempty {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {p : SpatialPath n} (h : (hitTimes c Ω z p).Nonempty) :
    exitTime c Ω z p=↑(sInf (hitTimes c Ω z p):ℝ≥0) := by
  simp [exitTime,h]

theorem exitTime_ne_top_iff {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) :
    exitTime c Ω z p≠∞ ↔ (hitTimes c Ω z p).Nonempty := by
  unfold exitTime
  split_ifs <;> simp_all

theorem exitTime_isLeast {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) {z : SpaceTime n} {p : SpatialPath n}
    (h : exitTime c Ω z p≠∞) :
    IsLeast (hitTimes c Ω z p) (exitTime c Ω z p).toNNReal := by
  have hh := (exitTime_ne_top_iff c Ω z p).1 h
  rw [exitTime_of_nonempty hh,ENNReal.toNNReal_coe]
  exact (hitTimes_closed hΩ c z p).isLeast_csInf hh (OrderBot.bddBelow _)

theorem exitTime_le_iff_hit {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (p : SpatialPath n) (R : ℝ≥0) :
    exitTime c Ω z p≤(R:ℝ≥0∞) ↔ ∃ u≤R,u∈hitTimes c Ω z p := by
  constructor
  · intro h
    have hfin : exitTime c Ω z p≠∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hleast := exitTime_isLeast hΩ hfin
    refine ⟨(exitTime c Ω z p).toNNReal,?_,hleast.1⟩
    exact_mod_cast (show ((exitTime c Ω z p).toNNReal:ℝ≥0∞)≤R by rw [ENNReal.coe_toNNReal hfin];exact h)
  · rintro ⟨u,hu,hout⟩
    have hfin := (exitTime_ne_top_iff c Ω z p).2 ⟨u,hout⟩
    have hleast := exitTime_isLeast hΩ hfin
    rw [←ENNReal.coe_toNNReal hfin]
    exact_mod_cast (hleast.2 hout).trans hu

/-- Finite-horizon closed hit event, projected along the compact
time interval. This proves actual path-law Borel first exits. -/
theorem closed_hit_by {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (R : ℝ≥0) :
    IsClosed {p : SpatialPath n | ∃ u≤R,u∈hitTimes c Ω z p} := by
  let I : Set ℝ≥0 := Icc 0 R
  letI : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let F (pu : SpatialPath n×I) : SpaceTime n := trajectory c z pu.1 pu.2.val
  have hF : Continuous F := by unfold F; fun_prop
  let A : Set (SpatialPath n×I) := F ⁻¹' Ωᶜ
  have hA : IsClosed A := hΩ.isClosed_compl.preimage hF
  have he : {p : SpatialPath n | ∃ u≤R,u∈hitTimes c Ω z p}=Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨u,hu,hout⟩
      exact ⟨(p,⟨u,zero_le,hu⟩),hout,rfl⟩
    · rintro ⟨⟨q,u⟩,hout,rfl⟩
      exact ⟨u.val,u.property.2,hout⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem exitTime_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) : Measurable (exitTime c Ω z) := by
  apply measurable_of_Iic
  intro T
  by_cases hT : T=∞
  · rw [hT,Iic_top,preimage_univ]
    exact MeasurableSet.univ
  · have he : exitTime c Ω z ⁻¹' Iic T=
        {p : SpatialPath n | ∃ u≤T.toNNReal,u∈hitTimes c Ω z p} := by
      ext p
      rw [←ENNReal.coe_toNNReal hT]
      exact exitTime_le_iff_hit hΩ z p T.toNNReal
    rw [he]
    exact (closed_hit_by hΩ z T.toNNReal).measurableSet

def finiteExitSet {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n) :
    Set (SpatialPath n) := {p | exitTime c Ω z p≠∞}

theorem finiteExitSet_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) :
    MeasurableSet (finiteExitSet c Ω z) :=
  (exitTime_measurable hΩ z (measurableSet_singleton ∞)).compl

/-- Value at first exit (arbitrary when τ=∞; the law is restricted to
finite exits, so no artificial cemetery mass is retained). -/
def exitPoint {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (p : SpatialPath n) : SpaceTime n :=
  trajectory c z p (exitTime c Ω z p).toNNReal

set_option maxHeartbeats 800000 in
theorem exitPoint_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) : Measurable (exitPoint c Ω z) := by
  let g (p : SpatialPath n) := (p,(exitTime c Ω z p).toNNReal)
  have hg : Measurable g := measurable_id.prodMk
    (ENNReal.measurable_toNNReal.comp (exitTime_measurable hΩ z))
  have ht : Measurable (fun pu : SpatialPath n×ℝ≥0=>trajectory c z pu.1 pu.2) :=
    (continuous_trajectory_joint c z).measurable
  change Measurable ((fun pu : SpatialPath n×ℝ≥0=>trajectory c z pu.1 pu.2) ∘ g)
  exact ht.comp hg

/-- Literal distribution of the actual first exit on τ<∞. -/
def caloricMeasure {n : ℕ} (P : Measure (SpatialPath n)) (c : Clock)
    (Ω : Set (SpaceTime n)) (z : SpaceTime n) : Measure (SpaceTime n) :=
  Measure.map (exitPoint c Ω z) (P.restrict (finiteExitSet c Ω z))

theorem caloricMeasure_apply {n : ℕ} (P : Measure (SpatialPath n)) {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n)
    {E : Set (SpaceTime n)} (hE : MeasurableSet E) :
    caloricMeasure P c Ω z E =
      P (exitPoint c Ω z ⁻¹' E ∩ finiteExitSet c Ω z) := by
  rw [caloricMeasure,Measure.map_apply (exitPoint_measurable hΩ z) hE,
    Measure.restrict_apply (exitPoint_measurable hΩ z hE)]

theorem caloricMeasure_total {n : ℕ} (P : Measure (SpatialPath n)) {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n) :
    caloricMeasure P c Ω z univ=P (finiteExitSet c Ω z) := by
  rw [caloricMeasure_apply P hΩ z MeasurableSet.univ,preimage_univ,univ_inter]

theorem caloricMeasure_inside_zero {n : ℕ} (P : Measure (SpatialPath n)) {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n) :
    caloricMeasure P c Ω z Ω=0 := by
  rw [caloricMeasure_apply P hΩ z hΩ.measurableSet]
  have hz : exitPoint c Ω z ⁻¹' Ω∩finiteExitSet c Ω z=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (exitTime_isLeast hΩ hp.2).1 hp.1
  rw [hz,measure_empty]

end Caloric.Actual
