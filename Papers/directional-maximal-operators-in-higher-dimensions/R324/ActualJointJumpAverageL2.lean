import R324.ActualFiniteJumpAverage
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
variable {N:ℕ}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]

/-- Probability averaging of genuine L² jump bounds on the JOINT space,
not a fiberwise uniform estimate. This is the receiver Rota needs. -/
theorem actual_joint_jump_average_L2 (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν){lam J:ℝ}(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→(∫⁻z,(finiteJumpCount (a z) u:ℝ≥0∞) ∂ν.prod μ)≤ENNReal.ofReal ((J/u)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*J^2):=by
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>greedyApprox_integrable ν (fun y=>a (y,x))
    (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  have hB:(∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ)≤ENNReal.ofReal (6*J^2/lam):=by
    have hJp:∀u,0<u→positiveMoment (ν.prod μ) 1 (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^((2:ℝ)*min 1 1)):=by
      intro u hu
      simpa [positiveMoment,Real.rpow_two] using hJump u hu
    have hh:=greedy_variation_moment_bound (ν.prod μ) a ha (s:=1) (r:=1) (by norm_num) (by norm_num)
      (by norm_num) hlam hJ hJp
    have hGeo:(∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^(-1:ℝ)))=2:=by
      simp_rw [Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      rw [ENNReal.tsum_geometric]
      norm_num
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,Real.rpow_one,
      one_mul] at hh
    have hEq:1-2=(-1:ℝ):=by norm_num
    simp_rw [hEq,mul_one] at hh
    rw [hGeo] at hh
    norm_num at hh
    refine hh.trans_eq ?_
    rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity),Real.rpow_neg_one]
    congr 1
    ring
  have hAvg:(∫⁻x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1 ∂μ)≤
      ∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ:=by
    have hp:∀x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1≤∫⁻y,finiteVariationPower (b (y,x)) 1 ∂ν:=by
      intro x
      simpa [finiteVariation] using finiteVariation_average_le (μ:=ν) (fun y=>b (y,x))
        (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) (hbi x) (r:=1) (by norm_num)
    exact (lintegral_mono hp).trans_eq (lintegral_prod_symm _ (finiteVariationPower_measurable b hb 1).aemeasurable).symm
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  have hM:∀x,ENNReal.ofReal (2*lam)*(F x:ℝ≥0∞)≤finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1:=by
    intro x
    have hFG:F x≤finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):=
      finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
        (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
    have hFG':(F x:ℝ≥0∞)≤(finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):ℝ≥0∞):=by exact_mod_cast hFG
    exact (mul_le_mul_left' hFG' _).trans (by
      simpa [Real.rpow_one] using finiteJumpCount_variation_power (a:=fun i=>∫y,b (y,x) i ∂ν) (r:=1) (lam:=2*lam) (by norm_num) (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hh:(ENNReal.ofReal (2*lam))*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤ENNReal.ofReal (6*J^2/lam):=by
    rw [←lintegral_const_mul _ hMe]
    exact (lintegral_mono hM).trans (hAvg.trans hB)
  change ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤_
  calc
    _=ENNReal.ofReal (8*lam)*(ENNReal.ofReal (2*lam)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)):=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    _≤ENNReal.ofReal (8*lam)*ENNReal.ofReal (6*J^2/lam):=mul_le_mul_left' hh _
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hlam.ne'];ring
end
end R324
