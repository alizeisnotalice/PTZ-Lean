import R324.ActualAngularAtomCosts
import R324.ActualOrliczNorm
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

lemma angularDyadicBand_disjoint (K:Circle→ℂ){m n:ℕ}(hmn:m≠n):
    Disjoint (angularDyadicBand K m) (angularDyadicBand K n):=by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  rcases lt_or_gt_of_ne hmn with h|h
  · have hp:(2:ℝ)^(m+1)≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hp.trans h2.1) h1.2
  · have hp:(2:ℝ)^(n+1)≤(2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hp.trans h1.1) h2.2

lemma angularBand_point_log_budget {u:ℝ}(hu:0≤u){m:ℕ}(hLower:(2:ℝ)^m≤u):
    (m+1:ℝ)*u≤(1+(Real.log 2)⁻¹)*Phi u:=by
  have hLog:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  have hA:1≤Real.log (Real.exp 1+u):=by
    calc
      1=Real.log (Real.exp 1):=(Real.log_exp 1).symm
      _≤_:=Real.log_le_log (Real.exp_pos _) (by linarith)
  have hB:(m:ℝ)*Real.log 2≤Real.log (Real.exp 1+u):=by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1])
  have hC:(m:ℝ)≤(Real.log 2)⁻¹*Real.log (Real.exp 1+u):=by
    rw [inv_mul_eq_div]
    -- isolate the positive factor
    exact (le_div_iff₀ hLog).2 (by simpa [mul_comm] using hB)
  unfold Phi
  nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hC hA) hu]

lemma angularDyadicCost_eq {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    angularDyadicCost K m=∫⁻z,(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z ∂circleProb:=by
  unfold angularDyadicCost angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator (angularDyadicBand_measurable hmK m)).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro z
  by_cases hz:z∈angularDyadicBand K m
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
  · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,norm_zero,ENNReal.ofReal_zero]

/-- Every finite set of true dyadic amplitudes charges the single
Luxemburg modular. No regularity/density assumptions on the bands. -/
theorem angularDyadic_modular_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℕ):
    ∑m∈S,((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m≤
      ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1:=by
  let F:ℕ→Circle→ℝ≥0∞:=fun m z=>((m+1:ℕ):ℝ≥0∞)*(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z
  have hMeas:∀m,Measurable (F m):=fun m=>measurable_const.mul (hmK.norm.ennreal_ofReal.indicator (angularDyadicBand_measurable hmK m))
  have hEq:∀m,((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m=∫⁻z,F m z ∂circleProb:=by
    intro m
    rw [angularDyadicCost_eq hK hmK]
    exact (lintegral_const_mul _ (hmK.norm.ennreal_ofReal.indicator (angularDyadicBand_measurable hmK m))).symm
  simp_rw [hEq]
  rw [←lintegral_finset_sum S (fun m _=>hMeas m)]
  unfold orliczModular
  simp only [div_one]
  have hG:Measurable (fun z:Circle=>ENNReal.ofReal (Phi ‖K z‖)):=by
    have he:(fun z:Circle=>ENNReal.ofReal (PhiAbs ‖K z‖))=(fun z=>ENNReal.ofReal (Phi ‖K z‖)):=funext fun z=>congrArg ENNReal.ofReal (PhiAbs_eq_Phi (norm_nonneg _))
    rw [←he]
    exact (continuous_PhiAbs.measurable.comp hmK.norm).ennreal_ofReal
  rw [←lintegral_const_mul _ hG]
  apply lintegral_mono
  intro z
  change (∑m∈S,F m z)≤ENNReal.ofReal (1+(Real.log 2)⁻¹)*ENNReal.ofReal (Phi ‖K z‖)
  by_cases h:∃m∈S,z∈angularDyadicBand K m
  · obtain ⟨m,hm,hz⟩:=h
    have hOnly:∀n∈S,n≠m→F n z=0:=by
      intro n hn hnm
      have hNot:z∉angularDyadicBand K n:=fun hz'=>(Set.disjoint_left.mp (angularDyadicBand_disjoint K hnm)) hz' hz
      simp [F,Set.indicator_of_not_mem hNot]
    rw [Finset.sum_eq_single_of_mem m hm hOnly]
    change ((m+1:ℕ):ℝ≥0∞)*(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z≤_
    rw [Set.indicator_of_mem hz,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    push_cast
    exact ENNReal.ofReal_le_ofReal (angularBand_point_log_budget (norm_nonneg _) hz.1)
  · push_neg at h
    have hOnly:∀m∈S,F m z=0:=fun m hm=>by simp [F,Set.indicator_of_not_mem (h m hm)]
    simp [Finset.sum_eq_zero hOnly]
end
end R324
