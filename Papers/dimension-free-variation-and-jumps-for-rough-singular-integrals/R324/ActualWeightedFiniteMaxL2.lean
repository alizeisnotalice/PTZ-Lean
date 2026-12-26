import R324.ActualHeatMaxL2
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteMaxSq_weighted_sum {ι:Type*}[Fintype ι](a:ι→Time N→E)(w:ι→ℝ)(hw:∀j,0<w j)
    {H:ℝ}(hH:0<H)(hSum:∑j,w j=H):
    finiteMaxSq (fun i=>∑j,a j i)≤ENNReal.ofReal H*∑j,(ENNReal.ofReal (w j))⁻¹*finiteMaxSq (a j):=by
  apply finiteMaxSq_le
  intro i
  have h:=Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j=>‖a j i‖) (g:=w) (fun j _=>hw j)
  rw [hSum] at h
  have h1:(∑j,‖a j i‖)^2≤H*∑j,‖a j i‖^2/w j:=(div_le_iff₀ hH).1 h |>.trans_eq (mul_comm _ _)
  refine (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h1)).trans ?_
  rw [ENNReal.ofReal_mul hH.le,ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hw j).le)]
  apply mul_le_mul_left'
  apply Finset.sum_le_sum
  intro j hj
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_inv_of_pos (hw j),mul_comm]
  exact mul_le_mul_left' (finiteMaxSq_ge (a j) i) _

variable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]

/-- Minkowski-type finite maximal L² sum bound with exact positive
weights; no factor for number of summands. -/
theorem actual_finite_weighted_sum_max_L2 (μ:Measure X)
    {ι:Type*}[Fintype ι](a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    (hB:∀j,(∫⁻x,finiteMaxSq (a j x) ∂μ)≤ENNReal.ofReal (w j)^2):
    (∫⁻x,finiteMaxSq (fun i=>∑j,a j x i) ∂μ)≤ENNReal.ofReal H^2:=by
  have hM:∀j,Measurable (fun x=>finiteMaxSq (a j x)):=fun j=>finiteMaxSq_measurable _ (ha j)
  refine (lintegral_mono (fun x=>finiteMaxSq_weighted_sum (fun j=>a j x) w hw hH hSum)).trans ?_
  rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun j _=>measurable_const.mul (hM j))),lintegral_finset_sum _ (fun j _=>measurable_const.mul (hM j))]
  simp_rw [lintegral_const_mul _ (hM _)]
  have hh:∑j, (ENNReal.ofReal (w j))⁻¹*(∫⁻x,finiteMaxSq (a j x) ∂μ)≤∑j,ENNReal.ofReal (w j):=by
    apply Finset.sum_le_sum
    intro j _
    refine (mul_le_mul_left' (hB j) _).trans_eq ?_
    rw [pow_two,←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hw j))) ENNReal.ofReal_ne_top,one_mul]
  refine (mul_le_mul_left' hh _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum,pow_two]

/-- Literal a.e. path convergence preserves the maximal L² estimate by
Fatou, independent of number of sample times. -/
theorem actual_finite_max_L2_ae_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    (B:ℝ≥0∞)(hB:∀n,(∫⁻x,finiteMaxSq (a n x) ∂μ)≤B):
    (∫⁻x,finiteMaxSq (b x) ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,finiteMaxSq (b x)≤liminf (fun n=>finiteMaxSq (a n x)) atTop:=by
    filter_upwards [h] with x hx
    apply finiteMaxSq_le
    intro i
    have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx i).norm.pow 2)
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>finiteMaxSq_ge (a n x) i)
  refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>finiteMaxSq_measurable _ (ha n))).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
end
end R324
