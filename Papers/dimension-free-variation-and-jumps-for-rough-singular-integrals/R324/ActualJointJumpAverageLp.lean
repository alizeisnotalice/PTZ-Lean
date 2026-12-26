import R324.ActualFiniteJumpAverage
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

/-- True uniform jump averaging in a probability family: this is the
finite-path MSZ receiver needed by the random orthogonal frame reduction.
It does not postulate a norm equivalent to the jump quasi-seminorm. -/
theorem actual_joint_normalized_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s lam J:ℝ}(hr:1≤r)(hr2:r<2)(hs:0<s)(hrs:1≤r*s)(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→positiveMoment (ν.prod μ) s (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>
    greedyApprox_integrable ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  let C:ℝ≥0∞:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*geometricJumpFactor r s
  have hB:positiveMoment (ν.prod μ) s (fun z=>finiteVariationPower (b z) r)≤C:=
    greedy_variation_moment_bound (ν.prod μ) a ha hs hr0 hr2 hlam hJ hJump
  have hBraw:∫⁻z,(finiteVariationPower (b z) r)^s ∂ν.prod μ≤C^(max 1 s):=
    (positiveMoment_le_iff (ν.prod μ) hs _ C).1 hB
  have hPt:∀x,(finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r)^s≤
      ∫⁻y,(finiteVariationPower (b (y,x)) r)^s ∂ν:=by
    intro x
    have H:=finiteVariation_average_le (μ:=ν) (fun y=>b (y,x))
      (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) (hbi x) hr
    have hR:=ENNReal.rpow_le_rpow H (mul_pos hr0 hs).le
    rw [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] at hR
    refine hR.trans ?_
    have hv:=lintegral_prob_power_le ν (fun y=>finiteVariation (b (y,x)) r)
      (finiteVariation_measurable _ (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) _) hrs
    simpa only [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] using hv
  have hav:∫⁻x,(finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r)^s ∂μ≤C^(max 1 s):=
    (lintegral_mono hPt).trans ((lintegral_prod_symm _ ((finiteVariationPower_measurable b hb r).pow_const s).aemeasurable).symm.le.trans hBraw)
  have hVar:= (positiveMoment_le_iff μ hs _ C).2 hav
  let c:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  let G:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam)
  have hFG:∀x,F x≤G x:=by
    intro x
    exact finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
  have hM:∀x,c*(F x:ℝ≥0∞)≤finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r:=by
    intro x
    exact (mul_le_mul_left' (by exact_mod_cast hFG x) c).trans
      (finiteJumpCount_variation_power hr0 (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hP:positiveMoment μ s (fun x=>c*(F x:ℝ≥0∞))≤C:=
    (positiveMoment_mono μ hs hM).trans hVar
  rw [positiveMoment_mul_const μ hs c hMe] at hP
  have hC:C=c^(min 1 s)*(ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s):=by
    unfold C c
    rw [←mul_assoc]
    congr 1
    have he:=layer_constant_budget hr0 hs hlam hJ (a:=1) (by norm_num)
    simpa using he.symm
  rw [hC] at hP
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  have hct:0<c^(min 1 s):=ENNReal.rpow_pos hc hcT
  have hctT:c^(min 1 s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hcT
  exact (ENNReal.mul_le_mul_left (ne_of_gt hct) hctT).1 hP
end
end R324
