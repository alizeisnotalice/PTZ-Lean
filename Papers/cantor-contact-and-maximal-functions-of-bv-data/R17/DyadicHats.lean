import R17.RefinementDefect

namespace R17
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

/-- The genuine one-dimensional piecewise-linear hat. -/
def hat (x : ℝ) : ℝ := max 0 (1-|x|)

lemma hat_nonneg (x:ℝ) : 0≤hat x := le_max_left _ _
lemma hat_le_one (x:ℝ) : hat x≤1 := by
  apply max_le (by norm_num)
  linarith [abs_nonneg x]
lemma hat_eq_zero_of_one_le_abs {x:ℝ} (h:1≤|x|) : hat x=0 := by
  unfold hat
  rw [max_eq_left]
  linarith

/-- Exact adjacent-scale hat refinement, for every real argument. This is
literal interpolation, not a stipulated partition identity. -/
theorem hat_dyadic_refine (x:ℝ) :
    hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) := by
  have hneg : ∀ y:ℝ,hat (-y)=hat y := by intro y; simp [hat,abs_neg]
  suffices h : ∀ x:ℝ,0≤x → hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) by
    by_cases hx:0≤x
    · exact h x hx
    · have H:=h (-x) (by linarith)
      rw [hneg,show 2*(-x)=-(2*x) by ring,
        show -(2*x)-1=-(2*x+1) by ring,
        show -(2*x)+1=-(2*x-1) by ring,hneg,hneg,hneg] at H
      linarith
  intro y hy
  have hz : hat (2*y+1)=0 := by
    apply hat_eq_zero_of_one_le_abs
    rw [abs_of_nonneg (by linarith : 0≤2*y+1)]
    linarith
  rw [hz,mul_zero,add_zero]
  by_cases h1 : y≤1/2
  · have hA : hat y=1-y := by
      rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
    have hB : hat (2*y)=1-2*y := by
      rw [hat,abs_of_nonneg (by linarith : 0≤2*y),max_eq_right (by linarith)]
    have hC : hat (2*y-1)=2*y := by
      rw [hat,abs_of_nonpos (by linarith : 2*y-1≤0)]
      rw [max_eq_right (by linarith)]
      ring
    rw [hA,hB,hC];ring
  · by_cases h2:y≤1
    · have hA : hat y=1-y := by
        rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)]
        linarith
      have hC : hat (2*y-1)=2-2*y := by
        rw [hat,abs_of_nonneg (by linarith : 0≤2*y-1)]
        rw [max_eq_right (by linarith)]
        ring
      rw [hA,hB,hC];ring
    · have hA : hat y=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg hy];linarith
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)];linarith
      have hC : hat (2*y-1)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y-1)];linarith
      rw [hA,hB,hC];ring

/-- The two nonzero hats at any real grid phase sum to exactly one. -/
theorem hat_partition_two {x:ℝ} (hx0:0≤x) (hx1:x≤1) :
    hat x+hat (x-1)=1 := by
  rw [hat,hat,abs_of_nonneg hx0,abs_of_nonpos (by linarith : x-1≤0)]
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

/-- Outside the two integer neighbors of the floor, every real grid hat
is zero. -/
theorem hat_grid_zero_other (x:ℝ) (p:ℤ)
    (hp : p ≠ ⌊x⌋) (hp' : p ≠ ⌊x⌋+1) : hat (x-(p:ℝ))=0 := by
  apply hat_eq_zero_of_one_le_abs
  have h0 : (⌊x⌋:ℝ)≤x := Int.floor_le x
  have h1 : x<(⌊x⌋:ℝ)+1 := Int.lt_floor_add_one x
  by_cases hh:p<⌊x⌋
  · have hq : p+1≤⌊x⌋ := hh
    have hq' : (p:ℝ)+1≤(⌊x⌋:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonneg (by linarith : 0≤x-(p:ℝ))]
    linarith
  · have hq : ⌊x⌋+2≤p := by omega
    have hq' : (⌊x⌋:ℝ)+2≤(p:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonpos (by linarith : x-(p:ℝ)≤0)]
    linarith

theorem hat_grid_partition_finset (x:ℝ) (F:Finset ℤ)
    (h0 : ⌊x⌋∈F) (h1 : ⌊x⌋+1∈F) :
    ∑ p∈F,hat (x-(p:ℝ))=1 := by
  have hsub : ({⌊x⌋,⌊x⌋+1}:Finset ℤ)⊆F := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  rw [←sum_subset hsub (fun p hp hpn=>hat_grid_zero_other x p
    (by intro he;apply hpn;simp [he]) (by intro he;apply hpn;simp [he]))]
  rw [sum_insert (by simp),sum_singleton]
  have H:=hat_partition_two (x:=x-(⌊x⌋:ℝ)) (by linarith [Int.floor_le x])
    (by linarith [Int.lt_floor_add_one x])
  push_cast
  convert H using 1 <;> congr 1 <;> ring

end
end R17
