import Caloric.ActualBGMollifier
import Caloric.ActualGaussianGenerator
import Caloric.ActualBGMaximum

/-! Exact classical homogeneous heat equation for the actual
mollified exit payoff on every sufficiently interior set. Compare
its genuine O(h³) stopped-mean defect with the separately proved
actual Gaussian heat generator. A compact smooth cutoff near the
pole justifies bounded Hessians, and its free-step error is again
O(h³), by the actual coordinate strip bound. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 2000000

theorem bgCompact_generator {n:ℕ}{w:OrdinaryST n→ℝ}
    (hw:ContDiff ℝ 2 w)(hC:HasCompactSupport w)(z:OrdinaryST n):
    Tendsto (fun h:ℝ≥0=>((∫p,w (paraValue (trajectory .backward (paraMake z) p h))
      ∂wienerMeasure n)-w z)/(h:ℝ)) (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (physDefect w z)):=by
  obtain ⟨C,hBound⟩:∃C:ℝ,∀y,‖iteratedFDeriv ℝ 2 w y‖≤C:=
    (hC.iteratedFDeriv 2).exists_bound_of_continuous
      (hw.continuous_iteratedFDeriv (by norm_num))
  exact bg_gaussian_generator_C2 hw (le_max_right C 0)
    (fun y=>(hBound y).trans (le_max_left _ _)) z

private theorem bg_nnreal_square_zero (C:ℝ):
    Tendsto (fun t:ℝ≥0=>C*(t:ℝ)^2) (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 0):=by
  have hc:ContinuousAt (fun t:ℝ≥0=>(t:ℝ)) 0:=NNReal.continuous_coe.continuousAt
  have ht:Tendsto (fun t:ℝ≥0=>(t:ℝ)) (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (0:ℝ)):=by
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun t:ℝ≥0=>C*(t:ℝ)^2) (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 (C*(0:ℝ)^2)):=
    tendsto_const_nhds.mul (ht.pow 2)
  simpa using h

theorem bgMollifiedExit_classical {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)(f:SpaceTime (n+1)→ᵇℝ)
    {δ ε:ℝ}(hδ:0<δ)(hε:0<ε)(hεδ:ε<δ)(z:OrdinaryST (n+1))
    (hB:ball (paraMake z) (2*δ)⊆Ω):
    physDefect (bgMollifiedExit Ω f ε) z=0:=by
  let u:=bgMollifiedExit Ω f ε
  let B:=actualBaseBump (n+1)
  let χ (y:OrdinaryST (n+1)):ℝ:=B (y-z)
  let w (y:OrdinaryST (n+1)):ℝ:=u y*χ y
  have hu:ContDiff ℝ 2 u:=(bgMollifiedExit_contDiff hΩ f hε).of_le (by norm_num)
  have hBC:ContDiff ℝ 2 (B:OrdinaryST (n+1)→ℝ):=B.contDiff
  have hShift:ContDiff ℝ 2 (fun y:OrdinaryST (n+1)=>y-z):=contDiff_id.sub contDiff_const
  have hχ:ContDiff ℝ 2 χ:=hBC.comp hShift
  have hχc:HasCompactSupport χ:=B.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z)
  have hw:ContDiff ℝ 2 w:=hu.mul hχ
  have hwc:HasCompactSupport w:=hχc.mul_left
  have hNear:∀y:OrdinaryST (n+1),dist (paraMake y) (paraMake z)<1/8→χ y=1:=by
    intro y hy
    rw [parabolic_dist] at hy
    have hX:‖y.1-z.1‖<1/8:=(max_lt_iff.mp hy).1
    have hT:|y.2-z.2|<(1/8:ℝ)^2:=(sqrt_abs_lt_iff (by norm_num)).1 (max_lt_iff.mp hy).2
    apply B.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    change max ‖y.1-z.1‖ |y.2-z.2|≤1/4
    exact max_le (by linarith) (by nlinarith)
  have he:w=ᶠ[𝓝 z]u:=by
    have hOpen:IsOpen (paraMake ⁻¹' ball (paraMake z) (1/8)):=isOpen_ball.preimage continuous_paraMake
    have hzB:paraMake z∈ball (paraMake z) (1/8:ℝ):=mem_ball_self (by norm_num)
    have hzPre:z∈paraMake ⁻¹' ball (paraMake z) (1/8:ℝ):=hzB
    filter_upwards [hOpen.mem_nhds hzPre] with y hy
    simp [w,hNear y hy]
  have hez:w z=u z:=he.eq_of_nhds
  have hDef:physDefect w z=physDefect u z:=physDefect_local_eq he
  have hGen:=bgCompact_generator hw hwc z
  rw [hDef,hez] at hGen
  let P:=wienerMeasure (n+1)
  let Q (h:ℝ≥0):ℝ:=((∫p,w (paraValue (trajectory .backward (paraMake z) p h))∂P)-u z)/(h:ℝ)
  let S (h:ℝ≥0):ℝ:=((∫p,u (paraValue (trajectory .backward (paraMake z) p h))∂P)-u z)/(h:ℝ)
  have hSfixed: ∀ᶠ h in 𝓝[Ioi (0:ℝ≥0)] 0,
      ‖S h‖≤(2*‖f‖*(12*(n+1:ℝ)*(4*((n+1:ℝ)/δ)^2)^3))*(h:ℝ)^2:=by
    have hsmall:∀ᶠh:ℝ≥0 in 𝓝[Ioi (0:ℝ≥0)] 0,(h:ℝ)<δ^2:=
      nhdsWithin_le_nhds (NNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds (by positivity)))
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hhsmall
    have hE:=bgMollifiedExit_step_error hΩ hC hab hTime f hδ hε hεδ z hB hh hhsmall
    have hhr:0<(h:ℝ):=hh
    unfold S
    rw [norm_div,Real.norm_of_nonneg hhr.le]
    apply (div_le_iff₀ hhr).mpr
    convert hE using 1 <;> ring
  have hS:Tendsto S (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hSfixed
    exact bg_nnreal_square_zero _
  have hQdiff:∀ᶠh in 𝓝[Ioi (0:ℝ≥0)] 0,
      ‖Q h-S h‖≤(2*‖f‖*(12*(n+1:ℝ)*(4*((n+1:ℝ)/(1/8:ℝ))^2)^3))*(h:ℝ)^2:=by
    have hsmall:∀ᶠh:ℝ≥0 in 𝓝[Ioi (0:ℝ≥0)] 0,(h:ℝ)<(1/8:ℝ)^2:=
      nhdsWithin_le_nhds (NNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds (by norm_num)))
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hhsmall
    let R:=ball (paraMake z) (1/8:ℝ)
    let A:={p:SpatialPath (n+1)|exitTime .backward R (paraMake z) p≤(h:ℝ≥0∞)}
    let V (p:SpatialPath (n+1)):=paraValue (trajectory .backward (paraMake z) p h)
    have hA:MeasurableSet A:=measurableSet_le (exitTime_measurable isOpen_ball (paraMake z)) measurable_const
    have hV:Measurable V:=continuous_paraValue.measurable.comp
      ((continuous_trajectory_joint .backward (paraMake z)).measurable.comp (measurable_id.prodMk measurable_const))
    have hU:∀y,‖u y‖≤‖f‖:=bgMollifiedExit_norm_le hΩ f hε
    have hχB:∀y,‖χ y‖≤1:=fun y=>by
      rw [Real.norm_of_nonneg B.nonneg]
      exact B.le_one
    have hW:∀y,‖w y‖≤‖f‖:=fun y=>by
      change ‖u y*χ y‖≤‖f‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hχB y) (norm_nonneg _)).trans (by simpa using hU y)
    have hWi:Integrable (w∘V) P:=Integrable.of_bound (hw.continuous.measurable.comp hV).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun p=>hW _)
    have hUi:Integrable (u∘V) P:=Integrable.of_bound (hu.continuous.measurable.comp hV).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun p=>hU _)
    have hOut:∀p∉A,w (V p)=u (V p):=by
      intro p hp
      have hBefore:(h:ℝ≥0∞)<exitTime .backward R (paraMake z) p:=lt_of_not_ge hp
      have hIn:=trajectory_before_exit_mem isOpen_ball hBefore
      have hd:dist (paraMake (V p)) (paraMake z)<1/8:=by simpa [V,R] using hIn
      simp [w,hNear _ hd]
    have hInt:(∫p,w (V p)∂P)-(∫p,u (V p)∂P)=∫p in A,w (V p)-u (V p)∂P:=by
      have hWi':Integrable (fun p=>w (V p)) P:=hWi
      have hUi':Integrable (fun p=>u (V p)) P:=hUi
      have hi:Integrable (fun p=>w (V p)-u (V p)) P:=hWi'.sub hUi'
      have he:(∫p in Aᶜ,w (V p)-u (V p)∂P)=0:=by
        apply setIntegral_eq_zero_of_forall_eq_zero
        exact fun p hp=>sub_eq_zero.mpr (hOut p hp)
      have hSplit:=integral_add_compl hA hi
      rw [he,add_zero] at hSplit
      calc
        _= ∫p,w (V p)-u (V p)∂P := (integral_sub hWi' hUi').symm
        _= _ := hSplit.symm
    have hhR:0<(h:ℝ):=hh
    have hE:‖(∫p,w (V p)∂P)-(∫p,u (V p)∂P)‖≤2*‖f‖*(P A).toReal:=by
      rw [hInt]
      have hBound:∀ᵐp∂P.restrict A,‖w (V p)-u (V p)‖≤2*‖f‖:=
        ae_of_all _ fun p=>(norm_sub_le _ _).trans (by linarith [hW (V p),hU (V p)])
      simpa [Measure.real,Measure.restrict_apply_univ] using (norm_integral_le_of_norm_le_const (μ:=P.restrict A) hBound)
    have hpE:=bgInteriorEscape_power (Ω:=R) isOpen_ball (δ:=1/8) (by norm_num)
      (z:=paraMake z) Subset.rfl hh hhsmall
    have hE':‖(∫p,w (V p)∂P)-(∫p,u (V p)∂P)‖≤
      (2*‖f‖*(12*(n+1:ℝ)*(4*((n+1:ℝ)/(1/8:ℝ))^2)^3))*(h:ℝ)^3:=
      hE.trans (by nlinarith [mul_le_mul_of_nonneg_left hpE (show 0≤2*‖f‖ by positivity)])
    unfold Q S
    rw [←sub_div,show ((∫p,w (V p)∂P)-u z)-((∫p,u (V p)∂P)-u z)=
      (∫p,w (V p)∂P)-(∫p,u (V p)∂P) by ring,norm_div,Real.norm_of_nonneg hhR.le]
    apply (div_le_iff₀ hhR).mpr
    convert hE' using 1 <;> ring
  have hD:Tendsto (fun h=>Q h-S h) (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hQdiff
    exact bg_nnreal_square_zero _
  have hQ:Tendsto Q (𝓝[Ioi (0:ℝ≥0)] 0) (𝓝 0):=by
    convert hD.add hS using 1 <;> simp [sub_add_cancel]
  exact tendsto_nhds_unique hGen hQ

end Caloric.Actual
