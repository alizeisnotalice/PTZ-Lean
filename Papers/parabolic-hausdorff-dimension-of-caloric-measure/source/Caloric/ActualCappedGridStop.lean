import Caloric.ActualInteriorExhaustion
import Caloric.ActualExitGrid

/-! Capped finite grid, true ceiling index, pathwise telescoping
identity and vanishing accumulated cubic-root-lag error. This is the
actual optional-stopping mechanism used next; not an assumed stopped
process. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem exitGridIndex_le_cap {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (t : ℝ≥0) (N : ℕ) (p : SpatialPath n) :
    exitGridIndex c Ω z t N p≤N+1 := by
  unfold exitGridIndex
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Every grid step before the actual ceiling-index stop is exactly a
step whose left endpoint is strictly before the actual first exit.
Includes original exit at zero, at terminal time, and infinity. -/
theorem exitGrid_before_index {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) {N j : ℕ} (hj : j≤N)
    (p : SpatialPath n) :
    j<exitGridIndex c Ω z t N p ↔
      (exitGridTime t N j:ℝ≥0∞)<exitTime c Ω z p := by
  by_cases htop : exitTime c Ω z p=∞
  · simp [exitGridIndex,htop,show j<N+1 by omega]
  · let T := (exitTime c Ω z p).toReal
    have htR : 0<(t:ℝ) := by exact_mod_cast ht
    have hN : 0<(N:ℝ)+1 := by positivity
    have hgrid : (exitGridTime t N j:ℝ)=(t:ℝ)*(j:ℝ)/((N:ℝ)+1) := by
      unfold exitGridTime
      push_cast
      rfl
    have hcmp : (exitGridTime t N j:ℝ≥0∞)<exitTime c Ω z p ↔
        (exitGridTime t N j:ℝ)<T := by
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top htop).symm
    simp only [exitGridIndex,if_neg htop,hcmp,lt_min_iff,show j<N+1 by omega,true_and,Nat.lt_ceil,hgrid]
    change (j:ℝ)<T/(t:ℝ)*((N:ℝ)+1)↔_
    rw [div_mul_eq_mul_div,lt_div_iff₀ htR,div_lt_iff₀ hN]
    rw [mul_comm (j:ℝ)]

theorem exitGridApprox_tendsto_capped {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    {z : SpaceTime n} {t : ℝ≥0} (ht : 0<t) (p : SpatialPath n) :
    Tendsto (fun N=>exitGridApprox c Ω z t N p) atTop (𝓝 (cappedExitTime c Ω z p t)) := by
  by_cases h : (t:ℝ≥0∞)≤exitTime c Ω z p
  · have he (N : ℕ) : exitGridIndex c Ω z t N p=N+1 := by
      have hg : (exitGridTime t N N:ℝ≥0∞)<(t:ℝ≥0∞) := by
        exact_mod_cast exitGridTime_lt_end ht (le_rfl : N≤N)
      have hl := (exitGrid_before_index ht (le_rfl : N≤N) p).2 (hg.trans_le h)
      have hu := exitGridIndex_le_cap c Ω z t N p
      omega
    have hstep : (fun N=>exitGridApprox c Ω z t N p)=fun _=>t := by
      funext N
      rw [exitGridApprox,he,exitGridTime_end]
    rw [hstep]
    have hc : cappedExitTime c Ω z p t=t := by
      unfold cappedExitTime
      rw [min_eq_right h,ENNReal.toNNReal_coe]
    rw [hc]
    exact tendsto_const_nhds
  · have ht' : exitTime c Ω z p<(t:ℝ≥0∞) := lt_of_not_ge h
    have hc : cappedExitTime c Ω z p t=(exitTime c Ω z p).toNNReal := by
      unfold cappedExitTime
      rw [min_eq_left ht'.le]
    rw [hc]
    by_cases h0 : exitTime c Ω z p=0
    · have he (N : ℕ) : exitGridApprox c Ω z t N p=0 := by
        simp [exitGridApprox,exitGridIndex,h0,exitGridTime]
      rw [show (fun N=>exitGridApprox c Ω z t N p)=(fun _=>0) from funext he,h0,ENNReal.toNNReal_zero]
      exact tendsto_const_nhds
    · exact exitGridApprox_tendsto ht p (pos_iff_ne_zero.mpr h0) ht'

def gridStep (t : ℝ≥0) (N : ℕ) : ℝ≥0 := t/(N+1:ℕ)

theorem gridTime_add_step (t : ℝ≥0) (N j : ℕ) :
    exitGridTime t N j+gridStep t N=exitGridTime t N (j+1) := by
  unfold exitGridTime gridStep
  rw [←add_div]
  push_cast
  congr 1
  ring

theorem gridStep_pos {t : ℝ≥0} (ht : 0<t) (N : ℕ) : 0<gridStep t N := by
  unfold gridStep
  positivity

theorem gridStep_tendsto (t : ℝ≥0) : Tendsto (fun N=>((gridStep t N:ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ=>(t:ℝ)/((N:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  simpa [gridStep] using h

/-- Cubic square-root lag error multiplied by the number of steps
vanishes, with exact identity N⋅(√h)^3=t⋅√h. -/
theorem gridStep_cubic_total (t : ℝ≥0) (N : ℕ) :
    ((N:ℝ)+1)*(√(gridStep t N:ℝ))^3=(t:ℝ)*√(gridStep t N:ℝ) := by
  have h := sq_sqrt (show 0≤(gridStep t N:ℝ) by positivity)
  rw [pow_succ,sq_sqrt (show 0≤(gridStep t N:ℝ) by positivity),←mul_assoc]
  have he : ((N:ℝ)+1)*(gridStep t N:ℝ)=(t:ℝ) := by
    unfold gridStep
    push_cast
    field_simp
  rw [he]

theorem gridStep_cubic_total_tendsto (t : ℝ≥0) :
    Tendsto (fun N : ℕ=>((N:ℝ)+1)*(√(gridStep t N:ℝ))^3) atTop (𝓝 0) := by
  simp_rw [gridStep_cubic_total]
  simpa using ((Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp
    (gridStep_tendsto t)).const_mul (t:ℝ)

/-- Actual finite pathwise telescoping sampled up to an arbitrary
natural stopping index at most L. The zero terms are retained rather
than silently dropping stochastic increments. -/
theorem grid_telescope (u : ℕ→ℝ) (L k : ℕ) (hk : k≤L) :
    (∑ j∈Finset.range L,if j<k then u (j+1)-u j else 0)=u k-u 0 := by
  induction L generalizing k with
  | zero =>
    have he : k=0 := by omega
    subst k
    simp
  | succ L ih =>
    by_cases h:k≤L
    · rw [Finset.sum_range_succ,if_neg (not_lt_of_ge h),add_zero,ih k h]
    · have he:k=L+1:=by omega
      subst k
      rw [Finset.sum_range_succ,if_pos (Nat.lt_succ_self L)]
      have hs : (∑ j∈Finset.range L,if j<L+1 then u (j+1)-u j else 0)=
          ∑ j∈Finset.range L,if j<L then u (j+1)-u j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have h' := Finset.mem_range.mp hj
        rw [if_pos (by omega),if_pos h']
      rw [hs,ih L le_rfl]
      ring

end Caloric.Actual
