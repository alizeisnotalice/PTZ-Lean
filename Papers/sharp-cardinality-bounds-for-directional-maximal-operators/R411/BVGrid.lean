import R411.BVStep
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvGrid (j i : ℕ) : ℝ := -(j:ℝ)+(i:ℝ)/((j:ℝ)+1)
def bvGridCount (j : ℕ) : ℕ := 2*j*(j+1)
def bvGridIndex (j : ℕ) (x : ℝ) : ℕ := ⌈(x+(j:ℝ))*((j:ℝ)+1)⌉₊
def bvGridStep (m : ℝ→ℂ) (j : ℕ) : ℝ→ℂ := bvStep m (bvGrid j) (bvGridCount j)

lemma bvGrid_monotone (j : ℕ) : Monotone (bvGrid j) := by
  intro i k h
  unfold bvGrid
  gcongr

lemma bvGrid_index_le (j : ℕ) {x : ℝ} (hx : x≤(j:ℝ)) :
    bvGridIndex j x ≤ bvGridCount j := by
  rw [bvGridIndex,Nat.ceil_le]
  unfold bvGridCount
  push_cast
  have h : 0≤(j:ℝ)+1 := by positivity
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hx (j:ℝ)) h).trans_eq (by ring)

lemma bvGrid_prefix (j i : ℕ) (x : ℝ) :
    bvGrid j i<x ↔ i<bvGridIndex j x := by
  rw [bvGridIndex,Nat.lt_ceil]
  unfold bvGrid
  have h : 0<(j:ℝ)+1 := by positivity
  constructor
  · intro hi
    exact (div_lt_iff₀ h).mp (by linarith)
  · intro hi
    have H := (div_lt_iff₀ h).mpr hi
    linarith

lemma bvGrid_sample_bounds (j : ℕ) {x : ℝ} (hx : -(j:ℝ)≤x) :
    x≤bvGrid j (bvGridIndex j x) ∧
    bvGrid j (bvGridIndex j x) < x+1/((j:ℝ)+1) := by
  have h : 0 < (j:ℝ)+1 := by positivity
  have h0 : 0≤(x+(j:ℝ))*((j:ℝ)+1) := mul_nonneg (by linarith) h.le
  have h1 := Nat.le_ceil ((x+(j:ℝ))*((j:ℝ)+1))
  have h2 := Nat.ceil_lt_add_one h0
  unfold bvGrid bvGridIndex
  constructor
  · have H := (le_div_iff₀ h).mpr h1
    linarith
  · have H : ((⌈(x+(j:ℝ))*((j:ℝ)+1)⌉₊:ℕ):ℝ)/((j:ℝ)+1) < x+(j:ℝ)+1/((j:ℝ)+1) := by
      apply (div_lt_iff₀ h).mpr
      convert h2 using 1
      field_simp
    linarith

lemma bvGridStep_eq (m : ℝ→ℂ) (j : ℕ) {x : ℝ} (hx : x≤(j:ℝ)) :
    bvGridStep m j x = m (bvGrid j (bvGridIndex j x)) := by
  exact bvStep_eq_prefix m (bvGrid j) (bvGrid_index_le j hx) x
    (fun i hi=>bvGrid_prefix j i x)

lemma bvGridStep_tendsto (m : ℝ→ℂ)
    (hm : ∀ x, ContinuousWithinAt m (Ici x) x) (x : ℝ) :
    Tendsto (fun j : ℕ=>bvGridStep m j x) atTop (nhds (m x)) := by
  have hN : ∀ᶠ j : ℕ in atTop, |x|≤(j:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |x|)
  have hl : ∀ᶠ j : ℕ in atTop, x≤bvGrid j (bvGridIndex j x) := by
    filter_upwards [hN] with j hj
    exact (bvGrid_sample_bounds j (by linarith [neg_abs_le x])).1
  have hu : ∀ᶠ j : ℕ in atTop, bvGrid j (bvGridIndex j x)≤x+1/((j:ℝ)+1) := by
    filter_upwards [hN] with j hj
    exact (bvGrid_sample_bounds j (by linarith [neg_abs_le x])).2.le
  have ht : Tendsto (fun j : ℕ=>x+1/((j:ℝ)+1)) atTop (nhds x) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hsample := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hl hu
  have hWithin : Tendsto (fun j=>bvGrid j (bvGridIndex j x)) atTop (nhdsWithin x (Ici x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hsample,hl⟩
  have hmt : Tendsto m (nhdsWithin x (Ici x)) (nhds (m x)) := hm x
  apply (hmt.comp hWithin).congr' 
  filter_upwards [hN] with j hj
  exact (bvGridStep_eq m j (by linarith [le_abs_self x])).symm

end
end R411
