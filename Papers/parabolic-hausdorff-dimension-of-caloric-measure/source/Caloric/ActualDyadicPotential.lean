import Caloric.ActualHeatDecay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Actual dyadic annuli and local potential estimate, rather than a
formalized scalar surrogate assuming the shell mass. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def potentialRadius (r : ℝ) (j : ℕ) := r*(1/2:ℝ)^j

theorem potentialRadius_pos {r : ℝ} (hr : 0<r) (j : ℕ) : 0<potentialRadius r j := by
  unfold potentialRadius
  positivity

theorem potentialRadius_le {r : ℝ} (hr : 0≤r) (j : ℕ) : potentialRadius r j≤r := by
  unfold potentialRadius
  exact mul_le_of_le_one_right hr (pow_le_one₀ (by norm_num) (by norm_num))

theorem potentialRadius_succ (r : ℝ) (j : ℕ) : potentialRadius r (j+1)=potentialRadius r j/2 := by
  unfold potentialRadius
  rw [pow_succ]
  ring

theorem potentialRadius_tendsto (r : ℝ) : Tendsto (potentialRadius r) atTop (𝓝 0) := by
  unfold potentialRadius
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul r

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def actualPotentialAnnulus (x : X) (r : ℝ) (j : ℕ) :=
  ball x (potentialRadius r j) \ ball x (potentialRadius r (j+1))

theorem actualPotentialAnnulus_measurable (x : X) (r : ℝ) (j : ℕ) :
    MeasurableSet (actualPotentialAnnulus x r j) := measurableSet_ball.diff measurableSet_ball

theorem ball_diff_singleton_subset_dyadic (x : X) {r : ℝ} (hr : 0<r) :
    ball x r \ {x}⊆⋃ j,actualPotentialAnnulus x r j := by
  classical
  intro y hy
  have hd : 0<dist y x := dist_pos.mpr (by simpa using hy.2)
  have hr0 : dist y x<r := hy.1
  have hex : ∃ j : ℕ,potentialRadius r j≤dist y x :=
    ((potentialRadius_tendsto r).eventually_lt_const hd).mono (fun j hj=>hj.le) |>.exists
  let j:=Nat.find hex
  have hj : potentialRadius r j≤dist y x := Nat.find_spec hex
  have hj0 : 0<j := by
    by_contra! h
    rw [show j=0 by omega] at hj
    simp [potentialRadius] at hj
    exact hr0.not_ge hj
  have hp : dist y x<potentialRadius r (j-1) := by
    apply lt_of_not_ge
    intro h
    have h' := Nat.find_min' hex h
    omega
  refine mem_iUnion.mpr ⟨j-1,hp,?_⟩
  change ¬dist y x<potentialRadius r ((j-1)+1)
  rw [show j-1+1=j by omega]
  exact not_lt_of_ge hj

/-- Exact local geometric growth bound and dyadic integral receiver.
No signed cancellation or unproved ball-covering property is used. -/
theorem localPotential_dyadic_bound (μ : Measure X) (f : X→ℝ≥0∞) (x : X)
    {r : ℝ} (hr : 0<r) (k : ℕ) {s : ℝ} (hs : (k:ℝ)<s)
    (C D : ℝ≥0∞) (hf0 : f x=0)
    (hMass : ∀ ρ : ℝ,0<ρ→ρ≤r→μ (ball x ρ)≤C*ENNReal.ofReal (ρ^s))
    (hF : ∀ y≠x,f y≤D*ENNReal.ofReal ((dist y x)^(-(k:ℝ)))) :
    (∫⁻ y in ball x r,f y ∂μ)≤
      (C*D*ENNReal.ofReal ((2:ℝ)^k*r^(s-(k:ℝ))))*
        (1-ENNReal.ofReal ((1/2:ℝ)^(s-(k:ℝ))))⁻¹ := by
  have hsplit : ball x r = (ball x r\{x})∪{x} := by
    ext y
    by_cases h:y=x <;> simp [h,hr]
  have hsing : (∫⁻ y in {x},f y ∂μ)=0 := by
    rw [lintegral_singleton, hf0,zero_mul]
  have hA (j : ℕ) : (∫⁻ y in actualPotentialAnnulus x r j,f y ∂μ)≤
      (C*D*ENNReal.ofReal ((2:ℝ)^k*r^(s-(k:ℝ))))*
        (ENNReal.ofReal ((1/2:ℝ)^(s-(k:ℝ))))^j := by
    let R:=potentialRadius r j
    have hR : 0<R:=potentialRadius_pos hr j
    have hRs : 0<R/2 := by positivity
    let A:=actualPotentialAnnulus x r j
    have hdist (y : X) (hy : y∈A) : R/2≤dist y x := by
      have hh:=hy.2
      change ¬dist y x<potentialRadius r (j+1) at hh
      rw [potentialRadius_succ] at hh
      exact le_of_not_gt hh
    have hb : ∀ᵐ y ∂μ.restrict A, f y≤D*ENNReal.ofReal ((R/2)^(-(k:ℝ))) := by
      filter_upwards [ae_restrict_mem (actualPotentialAnnulus_measurable x r j)] with y hy
      have hd:=hdist y hy
      have hn : y≠x := by intro e;rw [e,dist_self] at hd;linarith
      exact (hF y hn).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hRs hd (neg_nonpos.mpr (Nat.cast_nonneg k)))) _)
    have hμ : μ A≤C*ENNReal.ofReal (R^s) :=
      (measure_mono (show A⊆ball x R from diff_subset)).trans
      (hMass R hR (potentialRadius_le hr.le j))
    have hcoef : (R/2)^(-(k:ℝ))*R^s =
        ((2:ℝ)^k*r^(s-(k:ℝ)))*(((1/2:ℝ)^(s-(k:ℝ)))^j) := by
      rw [Real.div_rpow hR.le (by norm_num),
        Real.rpow_neg (x:=2) (by norm_num) (k:ℝ),Real.rpow_natCast,
        div_eq_mul_inv,inv_inv]
      have hExp : -(k:ℝ)+s=s-(k:ℝ) := by ring
      calc
        (R^(-(k:ℝ))*(2:ℝ)^k)*R^s=(2:ℝ)^k*(R^(-(k:ℝ))*R^s) := by ring
        _=(2:ℝ)^k*R^(s-(k:ℝ)) := by rw [←Real.rpow_add hR,hExp]
        _=_ := by
          unfold R potentialRadius
          rw [Real.mul_rpow hr.le (by positivity),←Real.rpow_natCast (1/2:ℝ) j,
            ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),mul_comm (j:ℝ),
            Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),Real.rpow_natCast]
          ring
    calc
      _≤∫⁻ _ in A,D*ENNReal.ofReal ((R/2)^(-(k:ℝ))) ∂μ := lintegral_mono_ae hb
      _=(D*ENNReal.ofReal ((R/2)^(-(k:ℝ))))*μ A := by simp
      _≤(D*ENNReal.ofReal ((R/2)^(-(k:ℝ))))*(C*ENNReal.ofReal (R^s)) :=
        mul_le_mul_right hμ _
      _=C*D*ENNReal.ofReal ((R/2)^(-(k:ℝ))*R^s) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ac_rfl
      _=_ := by
        rw [hcoef,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
        ac_rfl
  rw [hsplit]
  calc
    _≤(∫⁻ y in ball x r\{x},f y ∂μ)+(∫⁻ y in {x},f y ∂μ) := lintegral_union_le _ _ _
    _=∫⁻ y in ball x r\{x},f y ∂μ := by rw [hsing,add_zero]
    _≤∫⁻ y in ⋃ j,actualPotentialAnnulus x r j,f y ∂μ :=
      lintegral_mono_set (ball_diff_singleton_subset_dyadic x hr)
    _≤∑' j,∫⁻ y in actualPotentialAnnulus x r j,f y ∂μ := lintegral_iUnion_le _ _
    _≤_ := by
      apply (ENNReal.tsum_le_tsum hA).trans
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

end Caloric.Actual
