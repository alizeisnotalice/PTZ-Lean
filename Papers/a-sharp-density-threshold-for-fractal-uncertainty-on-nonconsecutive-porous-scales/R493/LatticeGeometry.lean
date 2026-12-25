import R493.WeightMass
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev LatticeIndex (d : ℕ) := Fin d → ℤ
def latticePoint {d : ℕ} (k : LatticeIndex d) : DVec d :=
  (WithLp.equiv 2 (Fin d→ℝ)).symm (fun j=>(k j:ℝ))

def latticeCell {d : ℕ} (k : LatticeIndex d) : Set (DVec d) :=
  {x|∀ j, (k j:ℝ)-1/2 ≤ x j ∧ x j < (k j:ℝ)+1/2}

lemma latticePoint_apply {d : ℕ} (k : LatticeIndex d) (j : Fin d) : latticePoint k j=k j := rfl

lemma latticeCell_preimage {d : ℕ} (k : LatticeIndex d) :
    latticeCell k=(WithLp.equiv 2 (Fin d→ℝ))⁻¹' Set.univ.pi (fun j=>Set.Ico ((k j:ℝ)-1/2) ((k j:ℝ)+1/2)) := by
  ext x
  simp [latticeCell,Set.mem_pi,Set.mem_Ico]

lemma latticeCell_measurable {d : ℕ} (k : LatticeIndex d) : MeasurableSet (latticeCell k) := by
  rw [latticeCell_preimage]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Ico)).preimage
    (PiLp.volume_preserving_equiv (Fin d)).measurable

lemma latticeCell_volume {d : ℕ} (k : LatticeIndex d) :
    volume (latticeCell k)=1 := by
  rw [latticeCell_preimage,(PiLp.volume_preserving_equiv (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Ico)).nullMeasurableSet,
    volume_pi,Measure.pi_pi]
  apply Finset.prod_eq_one
  intro j hj
  rw [Real.volume_Ico]
  norm_num [show (k j:ℝ)+1/2-((k j:ℝ)-1/2)=1 by ring]

lemma latticeCell_mem_floor {d : ℕ} (k : LatticeIndex d) (x : DVec d) :
    x ∈ latticeCell k ↔ ∀ j,⌊x j+1/2⌋=k j := by
  constructor
  · intro hx j
    rw [Int.floor_eq_iff]
    have hh := hx j
    constructor <;> linarith [hh.1,hh.2]
  · intro hx j
    have hh := (Int.floor_eq_iff.mp (hx j))
    constructor <;> linarith [hh.1,hh.2]

lemma latticeCell_pairwise {d : ℕ} :
    Pairwise (Function.onFun Disjoint (latticeCell (d:=d))) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hkl
  funext j
  exact ((latticeCell_mem_floor k x).mp hx j).symm.trans ((latticeCell_mem_floor l x).mp hy j)

lemma latticeCell_cover {d : ℕ} :
    (⋃ k : LatticeIndex d,latticeCell k)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨fun j=>⌊x j+1/2⌋, (latticeCell_mem_floor _ _).2 (by simp)⟩

lemma latticeCell_norm_bound {d : ℕ} (k : LatticeIndex d) (x : DVec d) (hx : x ∈ latticeCell k) :
    ‖x-latticePoint k‖ ≤ Real.sqrt d/2 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hsum : (∑ j,‖(x-latticePoint k) j‖^2)≤(d:ℝ)/4 := by
    calc
      _ ≤ ∑ _j:Fin d,(1/4:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := hx j
        change ‖x j-(k j:ℝ)‖^2≤1/4
        rw [Real.norm_eq_abs,sq_abs]
        nlinarith [mul_nonneg (show 0≤1/2+(x j-(k j:ℝ)) by linarith)
          (show 0≤1/2-(x j-(k j:ℝ)) by linarith)]
      _ = _ := by simp; ring
  have heq : (Real.sqrt (d:ℝ)/2)^2=(d:ℝ)/4 := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    norm_num
  rwa [heq]

lemma latticeCell_ball_inside {d : ℕ} (k : LatticeIndex d) :
    Metric.ball (latticePoint k) (1/4) ⊆ latticeCell k := by
  intro x hx j
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have hh := (PiLp.norm_apply_le (x-latticePoint k) j).trans_lt hx
  change ‖x j-(k j:ℝ)‖ < 1/4 at hh
  rw [Real.norm_eq_abs,abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2]

lemma latticeCell_outerBall {d : ℕ} (k : LatticeIndex d) (z : DVec d)
    (hz : z ∈ latticeCell k) : latticeCell k ⊆ Metric.ball z (1+Real.sqrt d) := by
  intro x hx
  rw [Metric.mem_ball]
  have h := dist_triangle x (latticePoint k) z
  have hx' := latticeCell_norm_bound k x hx
  have hz' := latticeCell_norm_bound k z hz
  rw [dist_eq_norm,dist_comm (latticePoint k) z,dist_eq_norm,dist_eq_norm] at h
  rw [dist_eq_norm]
  linarith

/-- Every normalized physical pore at diameter 1/2 supplies a genuine
radius ν/4 hole inside every cell, with entire inner hole far from X. -/
theorem allCellHoles {d : ℕ} {X : Set (DVec d)} {ν : ℝ} (hν : 0 < ν)
    (hX : X.Nonempty) (hPor : BallPorous X ν (1/2)) :
    ∃ z : LatticeIndex d→DVec d,∀ k,
      z k ∈ latticeCell k ∧ Metric.ball (z k) (ν/4) ⊆ latticeCell k ∧
      Metric.ball (z k) (ν/4) ⊆ farFrom X (ν/4) 1 := by
  have H : ∀ k : LatticeIndex d,∃ z,
      Metric.ball z (ν*(1/2)) ⊆ Metric.ball (latticePoint k) (1/4) ∧
      Disjoint (Metric.ball z (ν*(1/2))) X := by
    intro k
    obtain ⟨z,h1,h2⟩ := hPor (latticePoint k)
    refine ⟨z,?_,h2⟩
    convert h1 using 1 <;> norm_num
  choose z hz using H
  refine ⟨z,?_⟩
  intro k
  have hsub1 : Metric.ball (z k) (ν/4) ⊆ Metric.ball (z k) (ν*(1/2)) :=
    Metric.ball_subset_ball (by linarith)
  have hsub := hsub1.trans ((hz k).1.trans (latticeCell_ball_inside k))
  refine ⟨hsub (Metric.mem_ball_self (by positivity)),hsub,?_⟩
  conv_lhs => rw [←mul_one (ν/4)]
  apply innerHole_far X (z k) (ν/4) 1 (by positivity) (by norm_num) hX
  convert (hz k).2 using 1 <;> ring

end
end R493
