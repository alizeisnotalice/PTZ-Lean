import GridSqrt.Transfer
import GridSqrt.Numerical
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Literal finite-grid to all integrable functions passage.
Draft, awaiting the pinned compiler. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Real Filter Finset
open scoped ENNReal BigOperators Topology

def bumpRadius (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem bumpRadius_pos (k : ℕ) : 0<bumpRadius k := by unfold bumpRadius; positivity

theorem bumpRadius_tendsto : Tendsto bumpRadius atTop (𝓝 0) := by
  have he : Tendsto (fun k : ℕ=>(k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k=>le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have heq : bumpRadius=(fun k : ℕ=>((k:ℝ)+1)⁻¹) := by
    funext k
    unfold bumpRadius
    rw [one_div]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp he

theorem eventually_small_cube {n : ℕ} {b : ℝ} {x y : Point n} (hb : 0<b)
    (haway : awayBoundary b x y) :
    ∀ᶠ k in atTop, if y∈cube b x then cube (bumpRadius k) y⊆cube b x
        else Disjoint (cube (bumpRadius k) y) (cube b x) := by
  have hr : Tendsto (fun k=>bumpRadius k/2) atTop (𝓝 0) := by
    simpa using bumpRadius_tendsto.div_const (2:ℝ)
  have hsmall : ∀ᶠ k in atTop,∀ i,
      bumpRadius k/2< |y i-(x i-b/2)| ∧
      bumpRadius k/2< |y i-(x i+b/2)| := by
    apply eventually_all.2
    intro i
    have h₁ : 0< |y i-(x i-b/2)| := abs_pos.mpr (sub_ne_zero.mpr (haway i).1)
    have h₂ : 0< |y i-(x i+b/2)| := abs_pos.mpr (sub_ne_zero.mpr (haway i).2)
    exact ((tendsto_order.1 hr).2 _ h₁).and ((tendsto_order.1 hr).2 _ h₂)
  exact hsmall.mono (fun k hk=>cube_small_contains_or_disjoint hb haway (bumpRadius_pos k) hk)

theorem smoothGrid_eventual_average {n m : ℕ} (hm : 0<m) (d : Point n) {b : ℝ}
    (hb : 0<b) (x : Point n) (haway : ∀ k : Label n m,awayBoundary b x (gridPoint d k)) :
    ∀ᶠ l in atTop,
      functionAverage (smoothGrid m (bumpRadius l) d) b x=
        measureAverage (gridMeasure m d) b x := by
  have hall : ∀ᶠ l in atTop,∀ k : Label n m,
      (∫ z in cube b x,bump (bumpRadius l) (gridPoint d k) z ∂volume)=
        if gridPoint d k∈cube b x then 1 else 0 := by
    apply eventually_all.2
    intro k
    exact (eventually_small_cube hb (haway k)).mono
      (fun l hl=>bump_test_exact (bumpRadius_pos l) hl)
  filter_upwards [hall] with l hl
  unfold functionAverage measureAverage
  simp_rw [abs_of_nonneg (smoothGrid_nonneg (bumpRadius_pos l) d _)]
  unfold smoothGrid
  rw [integral_const_mul,integral_finsetSum _ (fun k _=>
    (bump_integrable (bumpRadius_pos l) (gridPoint d k)).restrict)]
  simp_rw [hl]
  have hcard : (∑ k : Label n m, if gridPoint d k∈cube b x then (1:ℝ) else 0)=
      ((capturedLabels d b x : Finset (Label n m)).card:ℝ) := by
    rw [←Finset.sum_filter,Finset.sum_const]
    simp [capturedLabels]
  rw [hcard]
  have hv : 0<b^n := pow_pos hb _
  have hw : 0≤((m:ℝ)⁻¹)^n := by positivity
  rw [ENNReal.ofReal_div_of_pos hv,ENNReal.ofReal_mul hw,
    ENNReal.ofReal_natCast,gridMeasure_cube,capturedLabels_card]
  rfl

/-- For any strict threshold below the non-strict atomic one, the actual
maximal functions eventually contain the actual finite-grid superlevel
set, outside its coordinate hyperplanes. -/
theorem gridLevel_eventual_super {n m : ℕ} (hm : 0<m) (d : Point n)
    {lam : ℝ} (hlam : 0<lam) (hlw : ENNReal.ofReal lam<weight n m) :
    ∀ᵐ x ∂volume,x∈gridLevel m d →
      ∀ᶠ l in atTop,ENNReal.ofReal lam<maximal (smoothGrid m (bumpRadius l) d) x := by
  have haway : ∀ᵐ x : Point n ∂volume,∀ j : ℕ,∀ k : Label n m,
      awayBoundary (side n j) x (gridPoint d k) := by
    apply ae_all_iff.mpr
    intro j
    exact ae_all_iff.mpr (fun k=>ae_awayBoundary _ _)
  filter_upwards [haway] with x hx hlevel
  obtain ⟨j,hj,havg⟩ := hlevel
  filter_upwards [smoothGrid_eventual_average hm d (side_pos n j) x (hx j)] with l hl
  have h : ENNReal.ofReal lam<
      functionAverage (smoothGrid m (bumpRadius l) d) (side n j) x := by
    rw [hl]
    exact hlw.trans_le havg
  exact h.trans_le (le_iSup_of_le (side n j) (le_iSup_of_le (side_pos n j) le_rfl))

theorem weak_bound_grid_threshold {n m : ℕ} (hm : 0<m) (d : Point n)
    {C : ℝ≥0∞} (hC : weakAdmissible n C)
    {lam : ℝ} (hlam : 0<lam) (hlw : ENNReal.ofReal lam<weight n m) :
    ENNReal.ofReal lam*volume (gridLevel m d)≤C := by
  let S (l : ℕ) := {x : Point n | ENNReal.ofReal lam<maximal
      (smoothGrid m (bumpRadius l) d) x}
  have hl0 : ENNReal.ofReal lam≠0 := ENNReal.ofReal_ne_zero_iff.mpr hlam
  have hlt : ENNReal.ofReal lam≠∞ := ENNReal.ofReal_ne_top
  have hS (l : ℕ) : volume (S l)≤C/ENNReal.ofReal lam := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl hlt)).mpr
    rw [mul_comm]
    have h := hC (smoothGrid m (bumpRadius l) d)
      (smoothGrid_integrable (bumpRadius_pos l) d) lam hlam
    rw [smoothGrid_L1 hm (bumpRadius_pos l) d,ENNReal.ofReal_one,mul_one] at h
    exact h
  have hb := measure_le_of_eventual_mem volume (gridLevel m d) S
    (C/ENNReal.ofReal lam) (gridLevel_eventual_super hm d hlam hlw) hS
  exact (mul_le_mul_right hb (ENNReal.ofReal lam)).trans_eq (ENNReal.mul_div_cancel hl0 hlt)

theorem weak_bound_grid {n m : ℕ} (hm : 0<m) (d : Point n)
    {C : ℝ≥0∞} (hC : weakAdmissible n C) :
    weight n m*volume (gridLevel m d)≤C := by
  let w : ℝ := ((m:ℝ)⁻¹)^n
  have hw : 0<w := by unfold w; positivity
  let lam (k : ℕ) := w*(1-bumpRadius (k+1))
  have hlamk (k : ℕ) : 0<lam k ∧ lam k<w := by
    have h : bumpRadius (k+1)<1 := by
      unfold bumpRadius
      apply (div_lt_iff₀ (by positivity)).mpr
      push_cast
      linarith
    exact ⟨mul_pos hw (sub_pos.mpr h),by unfold lam; nlinarith [bumpRadius_pos (k+1)]⟩
  have ht0 : Tendsto (fun k : ℕ=>bumpRadius (k+1)) atTop (𝓝 0) :=
    bumpRadius_tendsto.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto lam atTop (𝓝 w) := by
    have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [lam] using (h1.sub ht0).const_mul w
  have hw0 : ENNReal.ofReal w≠0 := ENNReal.ofReal_ne_zero_iff.mpr hw
  have hlim : Tendsto
      (fun k=>ENNReal.ofReal (lam k)*volume (gridLevel m d)) atTop
      (𝓝 (ENNReal.ofReal w*volume (gridLevel m d))) :=
    ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
      (Or.inl hw0)
  change ENNReal.ofReal w*volume (gridLevel m d)≤C
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun k=>
    weak_bound_grid_threshold hm d hC (hlamk k).1
      ((ENNReal.ofReal_lt_ofReal_iff hw).mpr (hlamk k).2)

theorem best_ge_grid {n m : ℕ} (hm : 0<m) : gridBest n m≤best n := by
  unfold best
  apply le_iInf
  intro C
  apply le_iInf
  intro hC
  unfold gridBest
  apply iSup_le
  intro d
  apply iSup_le
  intro hd
  exact weak_bound_grid hm d hC

end GridSqrt
