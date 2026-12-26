import R324.FiniteAverageMoment
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

def geometricJumpFactor (r s:ℝ):ℝ≥0∞:=1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s))

lemma geometricJumpFactor_ne_top {r s:ℝ}(hs:0<s)(hr2:r<2):geometricJumpFactor r s≠⊤:=by
  let e:ℝ:=(r-2)*min 1 s
  have he:e<0:=mul_neg_of_neg_of_pos (sub_neg.mpr hr2) (lt_min zero_lt_one hs)
  have hq:0<(2:ℝ)^e:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:(2:ℝ)^e<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hEq:∀k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)=(ENNReal.ofReal ((2:ℝ)^e))^k:=by
    intro k
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),mul_comm (k:ℝ) e,Real.rpow_mul (by norm_num:0≤(2:ℝ)),
      Real.rpow_natCast,ENNReal.ofReal_pow hq.le]
  unfold geometricJumpFactor
  change 1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)≠⊤
  simp_rw [hEq,ENNReal.tsum_geometric]
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.one_ne_top,ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt (by exact_mod_cast ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 hq1)))⟩

lemma positiveMoment_le_iff (μ:Measure X){s:ℝ}(hs:0<s)(f:X→ℝ≥0∞)(B:ℝ≥0∞):
    positiveMoment μ s f≤B ↔ ∫⁻x,f x^s ∂μ ≤ B^(max 1 s):=by
  unfold positiveMoment
  by_cases h:1≤s
  · rw [if_pos h,max_eq_right h]
    constructor
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB hs.le
      rwa [←ENNReal.rpow_mul,one_div_mul_cancel hs.ne',ENNReal.rpow_one] at hh
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr hs.le)
      rwa [←ENNReal.rpow_mul,mul_one_div_cancel hs.ne',ENNReal.rpow_one] at hh
  · rw [if_neg h,max_eq_left (le_of_not_ge h),ENNReal.rpow_one]

/-- True uniform jump averaging in a probability family: this is the
finite-path MSZ receiver needed by the random orthogonal frame reduction.
It does not postulate a norm equivalent to the jump quasi-seminorm. -/
theorem actual_normalized_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s lam J:ℝ}(hr:1≤r)(hr2:r<2)(hs:0<s)(hrs:1≤r*s)(hlam:0<lam)(hJ:0<J)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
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
  have hB:∀ᵐ y ∂ν,positiveMoment μ s (fun x=>finiteVariationPower (b (y,x)) r)≤C:=by
    filter_upwards [hJump] with y hY
    exact greedy_variation_moment_bound μ (fun x=>a (y,x))
      (fun i=>(ha i).comp (measurable_const.prodMk measurable_id)) hs hr0 hr2 hlam hJ hY
  have hBraw:∀ᵐ y ∂ν,∫⁻x,(finiteVariationPower (b (y,x)) r)^s ∂μ ≤C^(max 1 s):=
    hB.mono fun y h=> (positiveMoment_le_iff μ hs _ C).1 h
  have hav:=finiteVariation_average_moment μ ν b hb hbi hr hs hrs _ hBraw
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
