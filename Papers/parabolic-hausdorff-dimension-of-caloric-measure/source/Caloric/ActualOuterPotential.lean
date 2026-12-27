import Caloric.ActualDyadicPotential
import Mathlib.Analysis.SpecificLimits.Basic

/-! True outer dyadic annuli estimate for an exponent larger than
the source-ball growth. A local ball bound is extended to all radii
using the original finite measure; the outer tail is then a convergent
geometric series. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def outerPotentialRadius (r : ℝ) (j : ℕ) := r*(2:ℝ)^j

theorem outerPotentialRadius_pos {r : ℝ} (hr : 0<r) (j : ℕ) : 0<outerPotentialRadius r j := by
  unfold outerPotentialRadius
  positivity

theorem outerPotentialRadius_succ (r : ℝ) (j : ℕ) : outerPotentialRadius r (j+1)=2*outerPotentialRadius r j := by
  unfold outerPotentialRadius
  rw [pow_succ]
  ring

theorem outerPotentialRadius_tendsto {r : ℝ} (hr : 0<r) : Tendsto (outerPotentialRadius r) atTop atTop := by
  unfold outerPotentialRadius
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hr

def actualOuterAnnulus (x : X) (r : ℝ) (j : ℕ) :=
  ball x (outerPotentialRadius r (j+1))\ball x (outerPotentialRadius r j)

theorem ball_compl_subset_outer_annulus (x : X) {r : ℝ} (hr : 0<r) :
    (ball x r)ᶜ⊆⋃ j,actualOuterAnnulus x r j := by
  classical
  intro y hy
  have hd : r≤dist y x := le_of_not_gt hy
  have hex : ∃ j : ℕ,dist y x<outerPotentialRadius r j :=
    ((outerPotentialRadius_tendsto hr).eventually_gt_atTop (dist y x)).exists
  let j:=Nat.find hex
  have hj : dist y x<outerPotentialRadius r j := Nat.find_spec hex
  have hj0 : 0<j := by
    by_contra! h
    rw [show j=0 by omega] at hj
    simp [outerPotentialRadius] at hj
    exact hd.not_gt hj
  have hp : outerPotentialRadius r (j-1)≤dist y x := by
    apply le_of_not_gt
    intro h
    have h' := Nat.find_min' hex h
    omega
  refine mem_iUnion.mpr ⟨j-1,?_ ,?_⟩
  · change dist y x<outerPotentialRadius r ((j-1)+1)
    rw [show j-1+1=j by omega]
    exact hj
  · exact not_lt_of_ge hp

/-- True outer potential for a kernel bounded by inverse distance
power k with global s-ball growth, k>s. -/
theorem outerPotential_dyadic_bound (μ : Measure X) (f : X→ℝ≥0∞) (x : X)
    {r : ℝ} (hr : 0<r) (k : ℕ) {s : ℝ} (hs : s<(k:ℝ))
    (C D : ℝ≥0∞)
    (hMass : ∀ ρ : ℝ,0<ρ→μ (ball x ρ)≤C*ENNReal.ofReal (ρ^s))
    (hF : ∀ y≠x,f y≤D*ENNReal.ofReal ((dist y x)^(-(k:ℝ)))) :
    (∫⁻ y in (ball x r)ᶜ,f y ∂μ)≤
      (C*D*ENNReal.ofReal ((2:ℝ)^s*r^(s-(k:ℝ))))*
        (1-ENNReal.ofReal ((2:ℝ)^(s-(k:ℝ))))⁻¹ := by
  have hA (j : ℕ) : (∫⁻ y in actualOuterAnnulus x r j,f y ∂μ)≤
      (C*D*ENNReal.ofReal ((2:ℝ)^s*r^(s-(k:ℝ))))*
        (ENNReal.ofReal ((2:ℝ)^(s-(k:ℝ))))^j := by
    let R:=outerPotentialRadius r j
    have hR : 0<R:=outerPotentialRadius_pos hr j
    let A:=actualOuterAnnulus x r j
    have hmA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hdist (y : X) (hy : y∈A) : R≤dist y x := le_of_not_gt hy.2
    have hb : ∀ᵐ y ∂μ.restrict A, f y≤D*ENNReal.ofReal (R^(-(k:ℝ))) := by
      filter_upwards [ae_restrict_mem hmA] with y hy
      have hd:=hdist y hy
      have hn : y≠x := by intro e;rw [e,dist_self] at hd;linarith
      exact (hF y hn).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hR hd (neg_nonpos.mpr (Nat.cast_nonneg k)))) _)
    have hμ : μ A≤C*ENNReal.ofReal ((2*R)^s) := by
      have hsub : A⊆ball x (2*R) := by
        unfold A actualOuterAnnulus
        rw [outerPotentialRadius_succ]
        exact diff_subset
      exact (measure_mono hsub).trans (hMass (2*R) (by positivity))
    have hcoef : R^(-(k:ℝ))*(2*R)^s=
        ((2:ℝ)^s*r^(s-(k:ℝ)))*(((2:ℝ)^(s-(k:ℝ)))^j) := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      calc
        R^(-(k:ℝ))*((2:ℝ)^s*R^s)=(2:ℝ)^s*(R^(-(k:ℝ))*R^s) := by ring
        _=(2:ℝ)^s*R^(s-(k:ℝ)) := by rw [←Real.rpow_add hR]; congr 2;ring
        _=_ := by
          unfold R outerPotentialRadius
          rw [Real.mul_rpow hr.le (by positivity),←Real.rpow_natCast 2 j,
            ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (j:ℝ),
            Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
          ring
    calc
      _≤∫⁻ _ in A,D*ENNReal.ofReal (R^(-(k:ℝ))) ∂μ := lintegral_mono_ae hb
      _=(D*ENNReal.ofReal (R^(-(k:ℝ))))*μ A := by simp
      _≤(D*ENNReal.ofReal (R^(-(k:ℝ))))*(C*ENNReal.ofReal ((2*R)^s)) := mul_le_mul_right hμ _
      _=C*D*ENNReal.ofReal (R^(-(k:ℝ))*(2*R)^s) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ac_rfl
      _=_ := by rw [hcoef,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)] <;> ac_rfl
  calc
    _≤∫⁻ y in ⋃ j,actualOuterAnnulus x r j,f y ∂μ :=
      lintegral_mono_set (ball_compl_subset_outer_annulus x hr)
    _≤∑' j,∫⁻ y in actualOuterAnnulus x r j,f y ∂μ := lintegral_iUnion_le _ _
    _≤_ := by
      apply (ENNReal.tsum_le_tsum hA).trans
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- A true finite measure with a uniform small-radius bound centered
at one point admits global growth about that same center; no global
all-center Frostman extension needed for the far Taylor estimate. -/
theorem centered_growth_global (μ : Measure X) [IsFiniteMeasure μ] (x : X) {s R : ℝ}
    (hs : 0<s) (hR : 0<R) (C : ℝ≥0∞) (hC : C≠∞)
    (hMass : ∀ ρ : ℝ,0<ρ→ρ≤R→μ (ball x ρ)≤C*ENNReal.ofReal (ρ^s)) :
    ∃ D : ℝ≥0∞,D≠∞ ∧ ∀ ρ : ℝ,0<ρ→μ (ball x ρ)≤D*ENNReal.ofReal (ρ^s) := by
  let D := C+μ univ*(ENNReal.ofReal (R^s))⁻¹
  have hD : D≠∞ := by
    unfold D
    have hR' : ENNReal.ofReal (R^s)≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    finiteness
  refine ⟨D,hD,fun ρ hρ=>?_⟩
  by_cases hp:ρ≤R
  · exact (hMass ρ hρ hp).trans (mul_le_mul_left (le_self_add : C≤D) _)
  · have hRR : ENNReal.ofReal (R^s)≤ENNReal.ofReal (ρ^s) := ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hR.le (le_of_not_ge hp) hs.le)
    have hR0 : ENNReal.ofReal (R^s)≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hcalc : μ univ≤(μ univ*(ENNReal.ofReal (R^s))⁻¹)*ENNReal.ofReal (ρ^s) := by
      calc
        _=(μ univ*(ENNReal.ofReal (R^s))⁻¹)*ENNReal.ofReal (R^s) := by
          rw [mul_assoc,ENNReal.inv_mul_cancel hR0 ENNReal.ofReal_ne_top,mul_one]
        _≤_ := mul_le_mul_right hRR _
    exact (measure_mono (subset_univ _)).trans (hcalc.trans (mul_le_mul_left (le_add_self : _≤D) _))

end Caloric.Actual
