import R17.JointSobolevMoment
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Strong endpoint values for signed data under actual BV-norm
convergence. This strictly covers W11 data once the true weak-gradient
difference is used as the polar derivative. -/
theorem joint_value_BV (hd:2≤d) {a A α:ℝ}(ha:0<a)(haα:a≤α)(hαA:α≤A)
    (αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (u:X d→ℝ)(us:ℕ→X d→ℝ)
    (hu:Integrable u volume)(G:R136.PolarGradient univ u)
    (hus:∀n,Integrable (us n) volume)
    (D:∀n,R136.PolarGradient univ (fun x=>us n x-u x))
    (hD:Tendsto (fun n=>(D n).mass univ) atTop (𝓝 0)):
    Tendsto (fun n=>qMoment (R136.bvSobolevExponent d) (fun x=>
      maxReal (αs n) (fun y=>|us n y|) x-maxReal α (fun y=>|u y|) x)) atTop (𝓝 0):=by
  let p:=R136.bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  let u':=hu.1.mk u
  let us':=fun n=>(hus n).1.mk (us n)
  have hm:Measurable u':=hu.1.stronglyMeasurable_mk.measurable
  have hms(n:ℕ):Measurable (us' n):=(hus n).1.stronglyMeasurable_mk.measurable
  have he:u=ᵐ[(volume:Measure (X d))]u':=hu.1.ae_eq_mk
  have hes(n:ℕ):us n=ᵐ[(volume:Measure (X d))]us' n:=(hus n).1.ae_eq_mk
  have hi:Integrable u' volume:=hu.congr he
  have his(n:ℕ):Integrable (us' n) volume:=(hus n).congr (hes n)
  let G':=R136.polarGradient_ae_congr G he
  let D':=fun n=>R136.polarGradient_ae_congr (D n) ((hes n).sub he)
  have hD':Tendsto (fun n=>(D' n).mass univ) atTop (𝓝 0):=hD
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hi.locallyIntegrable G'
  have hgQ:qMoment p (fun x=>|u' x|)<⊤:=
    (actual_BV_sobolev_moment_exact hd hi.abs (fun _=>abs_nonneg _) Gabs).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
        (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le Gabs.finite.ne))
  choose DD hDD using (fun n=>R136.actualBV_absolute_polar_budget ((his n).sub hi).locallyIntegrable (D' n))
  have hQ(n:ℕ):qMoment p (fun x=>|us' n x|-|u' x|)≤
      R136.bvSobolevConstant d*(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p:=by
    have H:qMoment p (fun x=>|us' n x|-|u' x|)≤qMoment p (fun x=>|us' n x-u' x|):=by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) (zero_lt_one.trans hp).le
    refine H.trans ((actual_BV_sobolev_moment_exact hd ((his n).sub hi).abs (fun _=>abs_nonneg _) (DD n)).trans ?_)
    exact mul_le_mul_left' (ENNReal.rpow_le_rpow (hDD n) (zero_lt_one.trans hp).le) _
  have hQlim:Tendsto (fun n=>qMoment p (fun x=>|us' n x|-|u' x|)) atTop (𝓝 0):=by
    have h1:Tendsto (fun n=>ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ) atTop (𝓝 0):=by
      simpa using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hD'
    have h2:Tendsto (fun n=>(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p) atTop (𝓝 0):=by
      simpa [ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)] using
        (ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h1
    have h3:Tendsto (fun n=>R136.bvSobolevConstant d*(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p)
        atTop (𝓝 0):=by
      simpa using (ENNReal.continuous_const_mul (R136.bvSobolevConstant_finite d)).continuousAt.tendsto.comp h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _=>zero_le _) hQ
  have H:=joint_max_value_qMoment hp ha haα hαA αs hαs hαT (fun x=>|u' x|) (fun n x=>|us' n x|)
    hm.abs hi.abs (fun _=>abs_nonneg _) (fun n=>(hms n).abs) (fun n=>(his n).abs) (fun _ _=>abs_nonneg _) hgQ hQlim
  have heM:∀n,maxReal (αs n) (fun y=>|us n y|)=maxReal (αs n) (fun y=>|us' n y|):=by
    intro n
    unfold maxReal
    funext x
    have H:=R136.posMax_ae_congr_all ((hes n).fun_comp (fun z=>ENNReal.ofReal |z|)) (αs n)
    exact congrArg ENNReal.toReal (congrFun H x)
  have heM':maxReal α (fun y=>|u y|)=maxReal α (fun y=>|u' y|):=by
    unfold maxReal
    funext x
    have H:=R136.posMax_ae_congr_all (he.fun_comp (fun z=>ENNReal.ofReal |z|)) α
    exact congrArg ENNReal.toReal (congrFun H x)
  simpa only [heM,heM'] using H
end
end R17
