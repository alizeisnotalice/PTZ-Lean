import Caloric.ActualHarmonicDisk
import Caloric.ActualBourgainGap
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Exact reduction of the plane harmonic upper-dimension problem from
arbitrary open domains to bounded open domains. An actual path with a
finite first exit remains in some large ball until that exit, so its
exit agrees with that of one bounded truncation. Full dimension-one
Borel carriers from all bounded truncations may be joined countably.

This does not prove the geometric/complex-analytic Jones–Wolff
dimension theorem on bounded domains. That precise external
mathematical obligation is explicitly retained below. No new axiom
asserts it. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Filter Metric

def harmonicTruncated {n : ℕ} (D : Set (Spatial n)) (N : ℕ) : Set (Spatial n) :=
  D ∩ ball 0 (N:ℝ)

theorem harmonicTruncated_open {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) (N : ℕ) : IsOpen (harmonicTruncated D N) :=
  hD.inter isOpen_ball

theorem harmonicTruncated_bounded {n : ℕ} (D : Set (Spatial n)) (N : ℕ) :
    Bornology.IsBounded (harmonicTruncated D N) :=
  isBounded_ball.subset inter_subset_right

/-- Actual first exit is unchanged whenever the finite initial path
including the exit location lies inside the truncation ball. -/
theorem harmonicTruncated_same_exit {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    (x : Spatial n) (p : SpatialPath n) {N : ℕ}
    (hτ : harmonicExitTime D x p≠∞)
    (hBound : ∀ u≤(harmonicExitTime D x p).toNNReal,
      x+√(2:ℝ) • p u∈ball 0 (N:ℝ)) :
    harmonicExitTime (harmonicTruncated D N) x p=harmonicExitTime D x p ∧
    harmonicExitPoint (harmonicTruncated D N) x p=harmonicExitPoint D x p := by
  let τ := (harmonicExitTime D x p).toNNReal
  have hDt := harmonicCylinder_open (harmonicTruncated_open hD N)
  have hout : x+√(2:ℝ) • p τ∉D := harmonic_exit_outside hD hτ
  have hout' : trajectory .forward (harmonicPole x) p τ∉harmonicCylinder
      (harmonicTruncated D N) := by
    intro h
    exact hout h.1
  have hle := exitTime_le_of_outside_at hDt (harmonicPole x) p τ hout'
  change harmonicExitTime (harmonicTruncated D N) x p≤(τ:ℝ≥0∞) at hle
  have hτ' : harmonicExitTime (harmonicTruncated D N) x p≠∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hback : harmonicExitTime D x p≤harmonicExitTime (harmonicTruncated D N) x p := by
    by_contra! hlt
    let u := (harmonicExitTime (harmonicTruncated D N) x p).toNNReal
    have hu : u<τ := by
      change harmonicExitTime (harmonicTruncated D N) x p<harmonicExitTime D x p at hlt
      rw [←ENNReal.coe_toNNReal hτ',←ENNReal.coe_toNNReal hτ] at hlt
      exact_mod_cast hlt
    have hmemD : x+√(2:ℝ) • p u∈D := by
      apply harmonic_before_exit hD
      rw [←ENNReal.coe_toNNReal hτ]
      exact_mod_cast hu
    have hmem : x+√(2:ℝ) • p u∈harmonicTruncated D N := ⟨hmemD,hBound u hu.le⟩
    exact harmonic_exit_outside (harmonicTruncated_open hD N) hτ' hmem
  have he : harmonicExitTime (harmonicTruncated D N) x p=harmonicExitTime D x p :=
    le_antisymm (hle.trans_eq (ENNReal.coe_toNNReal hτ)) hback
  exact ⟨he,by rw [harmonicExitPoint_formula,harmonicExitPoint_formula,he]⟩

theorem harmonicTruncated_exists_same_exit {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) {x : Spatial n} (hx : x∈D) (p : SpatialPath n)
    (hp : p 0=0) (hτ : harmonicExitTime D x p≠∞) :
    ∃ N : ℕ,x∈harmonicTruncated D N ∧
      harmonicExitTime (harmonicTruncated D N) x p=harmonicExitTime D x p ∧
      harmonicExitPoint (harmonicTruncated D N) x p=harmonicExitPoint D x p := by
  let τ := (harmonicExitTime D x p).toNNReal
  let F : ℝ≥0→Spatial n := fun u=>x+√(2:ℝ) • p u
  have hF : Continuous F := continuous_const.add (p.continuous.const_smul (√(2:ℝ)))
  have hC : IsCompact (F '' Icc 0 τ) := isCompact_Icc.image hF
  have hB : Bornology.IsBounded (F '' Icc 0 τ) := hC.isBounded
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:Spatial n)).mp hB
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have hBound : ∀ u≤τ,F u∈ball (0:Spatial n) (N:ℝ) := by
    intro u hu
    exact ball_subset_ball hN.le (hR (mem_image_of_mem F ⟨zero_le,hu⟩))
  have hxN : x∈harmonicTruncated D N := by
    refine ⟨hx,?_⟩
    simpa [F,hp] using hBound 0 (show 0≤τ from zero_le)
  exact ⟨N,hxN,harmonicTruncated_same_exit hD x p hτ hBound⟩

/-- Exact remaining independent JW upper-dimensional carrier statement
on bounded planar open sets, for the actual Brownian exit law. The
mathematical content must be supplied by proving the planar
Jones–Wolff theorem and the Brownian/Perron identification (including
positive capacity, or a proof that zero capacity gives zero measure).
No proof of this proposition is asserted here. -/
def JonesWolffBoundedBrownian : Prop :=
  ∀ (D : Set (Spatial 2)),IsOpen D → Bornology.IsBounded D →
    ∀ x∈D, ∃ E : Set (Spatial 2), MeasurableSet E ∧
      harmonicMeasure D x Eᶜ=0 ∧ dimH E≤1

/-- Genuine all-domain transfer, retaining the one exact external
bounded-domain theorem as an explicit premise. -/
theorem JonesWolff_all_domains_of_bounded (hJW : JonesWolffBoundedBrownian)
    {D : Set (Spatial 2)} (hD : IsOpen D) {x : Spatial 2} (hx : x∈D) :
    ∃ E : Set (Spatial 2),MeasurableSet E ∧ harmonicMeasure D x Eᶜ=0 ∧ dimH E≤1 := by
  classical
  have hE (N : ℕ) : ∃ E : Set (Spatial 2),MeasurableSet E ∧ dimH E≤1 ∧
      (x∈harmonicTruncated D N → harmonicMeasure (harmonicTruncated D N) x Eᶜ=0) := by
    by_cases hxN:x∈harmonicTruncated D N
    · obtain ⟨E,hB,hF,hDim⟩ := hJW _ (harmonicTruncated_open hD N)
        (harmonicTruncated_bounded D N) x hxN
      exact ⟨E,hB,hDim,fun _=>hF⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun H=>(hxN H).elim⟩
  choose E hEB hED hEF using hE
  let A := ⋃ N,E N
  refine ⟨A,MeasurableSet.iUnion hEB,?_,dimH_countable_carrier E hED⟩
  rw [harmonicMeasure_apply hD x (MeasurableSet.iUnion hEB).compl]
  let bad (N : ℕ) : Set (SpatialPath 2) :=
    if x∈harmonicTruncated D N then
      harmonicExitPoint (harmonicTruncated D N) x ⁻¹' (E N)ᶜ ∩
        {p | harmonicExitTime (harmonicTruncated D N) x p≠∞}
    else ∅
  have hbad (N : ℕ) : wienerMeasure 2 (bad N)=0 := by
    by_cases h:x∈harmonicTruncated D N
    · simp only [bad,if_pos h]
      rw [←harmonicMeasure_apply (harmonicTruncated_open hD N) _ (hEB N).compl]
      exact hEF N h
    · simp [bad,h]
  apply measure_mono_null (t:= {p : SpatialPath 2 | p 0≠0} ∪ ⋃ N,bad N)
  · intro p hp
    by_cases hp0:p 0=0
    · right
      obtain ⟨N,hxN,hτ,hpoint⟩ :=
        harmonicTruncated_exists_same_exit hD hx p hp0 hp.2
      apply mem_iUnion.mpr
      refine ⟨N,?_⟩
      simp only [bad,if_pos hxN]
      refine ⟨?_,?_⟩
      · change harmonicExitPoint (harmonicTruncated D N) x p∉E N
        rw [hpoint]
        intro h
        exact hp.1 (mem_iUnion.mpr ⟨N,h⟩)
      · rw [mem_setOf_eq,hτ]
        exact hp.2
    · exact Or.inl hp0
  · exact measure_union_null (ae_iff.mp (wiener_zero_ae (wienerLaw_actual 2)))
      (measure_iUnion_null_iff.mpr hbad)

theorem harmonicDimension_two_le_one_of_JW (hJW : JonesWolffBoundedBrownian) :
    harmonicDimension 2≤1 := by
  apply sSup_le
  rintro d ⟨D,x,hx,hD,hμ,rfl⟩
  obtain ⟨E,hE,hFull,hDim⟩ := JonesWolff_all_domains_of_bounded hJW hD hx
  exact (upperMeasureDim_le_carrier _ hE hFull).trans hDim

theorem harmonicGap_two_of_JW (hJW : JonesWolffBoundedBrownian) : harmonicGap 2=1 := by
  have hDim : harmonicDimension 2=1 :=
    le_antisymm (harmonicDimension_two_le_one_of_JW hJW) harmonicDimension_two_ge_one
  norm_num [harmonicGap,hDim]

theorem corollary_gap_strict_two_of_actual_witness_and_JW
    (hJW : JonesWolffBoundedBrownian)
    {eligible : Set (SpaceTime 2)→Prop} (c : Clock)
    {Ω : Set (SpaceTime 2)} {z : SpaceTime 2}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (hz : z∈Ω) (hclass : eligible Ω)
    (hμ : caloricMeasure (wienerMeasure 2) c Ω z≠0)
    (hLower : ENNReal.ofReal (3+1/26000)<
      lowerMeasureDim (caloricMeasure (wienerMeasure 2) c Ω z)) :
    caloricBourgainGap 2 eligible c < 1-1/26000 ∧
      (1-1/26000:ℝ)<harmonicGap 2 ∧ harmonicGap 2=1 := by
  refine ⟨caloricBourgainGap_strict_of_actual_witness (by norm_num) c hΩ hconn hz hclass hμ ?_,
    ?_,harmonicGap_two_of_JW hJW⟩
  · convert hLower using 1 <;> norm_num
  · rw [harmonicGap_two_of_JW hJW]
    norm_num

#print axioms harmonicTruncated_same_exit
#print axioms JonesWolff_all_domains_of_bounded
#print axioms harmonicGap_two_of_JW
#print axioms corollary_gap_strict_two_of_actual_witness_and_JW

end Caloric.Actual
