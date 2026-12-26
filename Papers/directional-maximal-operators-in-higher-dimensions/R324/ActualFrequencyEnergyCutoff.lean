import R324.ActualFrequencyEnergyAtomBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma circularSymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(r:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>circularSymbol (angularAtom K (angularCutoff K N)) r ξ) atTop (𝓝 (circularSymbol K r ξ)):=by
  have hP:∀N:ℕ,‖circularSymbol (angularAtom K (angularCutoff K N)) r ξ-circularSymbol K r ξ‖≤
      2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb):=by
    intro N
    let E:=angularCutoff K N
    let Q:=angularAtom K E
    let L:=angularAtom K Eᶜ
    have hE:MeasurableSet E:=angularCutoff_measurable hmK N
    have hQ:=angularAtom_integrable hK hE
    have hL:=angularAtom_integrable hK hE.compl
    have he:K=fun z=>Q z+L z:=by
      have hh:=angularAtom_cutoff_error hmK hK hZero N
      funext z
      have hz:K z-Q z=L z:=congrFun hh z
      linear_combination hz
    have hEq:circularSymbol K r ξ=circularSymbol Q r ξ+circularSymbol L r ξ:=by
      calc
        _=circularSymbol (fun z=>Q z+L z) r ξ:=congrArg (fun A=>circularSymbol A r ξ) he
        _=_:=circularSymbol_add hQ hL r ξ
    change ‖circularSymbol Q r ξ-circularSymbol K r ξ‖≤_
    rw [hEq,sub_add_cancel_left,norm_neg]
    refine (shiftMultiplier_bound circleProb (h:=L) (z:=circularShift r) ξ).trans ?_
    have hh:=angularAtom_L1 hK hE.compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh
  have ht:Tendsto (fun N:ℕ=>2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2)).mul (angularCutoff_tail_norm_tendsto hmK hK)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hP ht)

lemma angularAtom_L1_uniform {K:Circle→ℂ}(hK:Integrable K circleProb){E:Set Circle}(hmE:MeasurableSet E):
    (∫z,‖angularAtom K E z‖ ∂circleProb)≤2*(∫z,‖K z‖ ∂circleProb):=by
  have hh:=angularAtom_L1 hK hmE
  have h1:(∫z,‖angularAtom K E z‖ ∂circleProb)≤2*angularAtomMass K E:=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (angularAtom_mass_nonneg _ _))).1 hh
  have h2:angularAtomMass K E≤∫z,‖K z‖ ∂circleProb:=by
    unfold angularAtomMass
    apply integral_mono (hK.indicator hmE).norm hK.norm
    intro z
    by_cases hz:z∈E <;> simp [hz]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

lemma circularEnergySymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(R:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>circularEnergySymbol (angularAtom K (angularCutoff K N)) R ξ) atTop (𝓝 (circularEnergySymbol K R ξ)):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let M:ℝ:=2*(∫z,‖K z‖ ∂circleProb)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let F:ℕ→ℝ→ℝ:=fun N t=>t⁻¹*‖circularSymbol (angularAtom K (angularCutoff K N)) (R*t) ξ‖^2
  let G:ℝ→ℝ:=fun t=>t⁻¹*‖circularSymbol K (R*t) ξ‖^2
  have hM:∀N,Measurable (F N):=by
    intro N
    let b:ℝ×Plane→ℂ:=fun p=>circularSymbol (angularAtom K (angularCutoff K N)) p.1 p.2
    let c:ℝ→ℝ×Plane:=fun t=>(R*t,ξ)
    have hb:Measurable b:=circularSymbol_joint_measurable (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
    have hc:Measurable c:=(measurable_const.mul measurable_id).prodMk measurable_const
    have hh:Measurable (fun t:ℝ=>t⁻¹*‖(b∘c) t‖^2):=measurable_id.inv.mul ((hb.comp hc).norm.pow_const 2)
    simpa only [F,b,c,Function.comp_def] using hh
  have hDom:∀N,∀ᵐt∂η,‖F N t‖≤M^2:=by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpos:0<t:=zero_lt_one.trans ht.1
    have hB:‖circularSymbol (angularAtom K (angularCutoff K N)) (R*t) ξ‖≤M:=
      (shiftMultiplier_bound circleProb ξ).trans (angularAtom_L1_uniform hK (angularCutoff_measurable hmK N))
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hB 2)
  have hp:∀t:ℝ,Tendsto (fun N:ℕ=>F N t) atTop (𝓝 (G t)):=fun t=>
    tendsto_const_nhds.mul ((circularSymbol_cutoff_tendsto hmK hK hZero (R*t) ξ).norm.pow 2)
  change Tendsto (fun N:ℕ=>∫t,F N t ∂η) atTop (𝓝 (∫t,G t ∂η))
  have hi:Integrable (fun _:ℝ=>M^2) η:=integrable_const _
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · exact Eventually.of_forall hp
  · exact Eventually.of_forall fun N=>(hM N).aestronglyMeasurable
  · exact Eventually.of_forall hDom

theorem frequencyEnergyNorm_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    Tendsto (fun N:ℕ=>frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ) atTop (𝓝 (frequencyEnergyNorm S K ξ)):=by
  unfold frequencyEnergyNorm
  have hT:Tendsto (fun N:ℕ=>∑j∈S,frequencyCircularEnergy (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ)
      atTop (𝓝 (∑j∈S,frequencyCircularEnergy K ((2:ℝ)^j) ξ)):=by
    apply tendsto_finset_sum
    intro j hj
    rw [frequencyCircularEnergy_eq K hmK]
    have hE:∀N:ℕ,frequencyCircularEnergy (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ =
      ENNReal.ofReal (circularEnergySymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ):=fun N=>
      frequencyCircularEnergy_eq _ (angularAtom_measurable hmK (angularCutoff_measurable hmK N)) _ _
    simp_rw [hE]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (circularEnergySymbol_cutoff_tendsto hmK hK hZero _ ξ)
  exact (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp hT
end
end R324
