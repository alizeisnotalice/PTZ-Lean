import R136.BVActualStepStructure
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
lemma normalizedBV_polar_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x e:BVSpace d) {r:ℝ} (hr:0<r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,‖(rescalePolarGradient hu G x hr zero_lt_one 0).polar y-e‖ ∂(rescalePolarGradient hu G x hr zero_lt_one 0).mass)=
      (r/r^d)*(∫ y in ball x (r*s),‖G.polar y-e‖ ∂G.mass):=by
  let T:=rescaleHomeo x r hr.ne'
  let H:=rescalePolarGradient hu G x hr zero_lt_one 0
  let F:=fun y:BVSpace d=>‖G.polar y-e‖
  rw [←integral_indicator measurableSet_ball]
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂
    ((ENNReal.ofReal (r/(r^d*1))) • Measure.map T.symm G.mass))=_
  rw [mul_one,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity:r/r^d≥0)]
  congr 1
  have hMap:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv
    ((ball (0:BVSpace d) s).indicator (fun y=>F (T y)))
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂Measure.map T.symm.toMeasurableEquiv G.mass)=_
  rw [hMap,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ball (0:BVSpace d) s).indicator (fun y=>F (T y)) (T.symm y)=(ball x (r*s)).indicator F y
  have hEq:T.symm y∈ball (0:BVSpace d) s↔y∈ball x (r*s):=by
    have Himg:T '' ball (0:BVSpace d) s=ball x (r*s):=by
      unfold T
      rw [rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero]
    rw [←Himg]
    exact ⟨fun h=>⟨T.symm y,h,T.apply_symm_apply y⟩,fun ⟨z,hz,hEq⟩=>by rwa [←hEq,T.symm_apply_apply]⟩
  by_cases hy:y∈ball x (r*s)
  · rw [indicator_of_mem hy,indicator_of_mem (hEq.mpr hy),T.apply_symm_apply]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (hEq.mp h))]


lemma normalizedBV_polar_error_seq {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x e:BVSpace (n+1))
    {r:ℕ→ℝ} (hr:∀ j,0<r j) (hrt:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0<s)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    {C:ℝ} (hC:0<C)
    (hUpper:∀ j,(G.mass (closedBall x (r j*s))).toReal≤C*(r j*s)^n)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) s,
      ‖(rescalePolarGradient hu G x (hr j) zero_lt_one 0).polar y-e‖
      ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass) atTop (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hT:Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
    simpa using hrt.mul_const s
  let Q:=fun j=>((∫⁻ y in closedBall x (r j*s),ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x (r j*s))).toReal
  have hQT:Tendsto Q atTop (𝓝 0):=by
    have H:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hRatio.comp hT)
    simpa [Q,Function.comp_def] using H
  have hEq(j:ℕ):Q j*(G.mass (closedBall x (r j*s))).toReal=
      ∫ y in closedBall x (r j*s),‖G.polar y-e‖ ∂G.mass:=by
    unfold Q
    rw [ENNReal.toReal_div,div_mul_cancel₀ _ (ENNReal.toReal_pos (hMass _ (mul_pos (hr j) hs)).ne' (measure_ne_top _ _)).ne',
      ←ofReal_integral_eq_lintegral_ofReal (polar_error_integrable G e _) (Eventually.of_forall fun _=>norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h:=fun j=>C*s^n*Q j) (by simpa using (tendsto_const_nhds (x:=C*s^n)).mul hQT)
    (fun _=>integral_nonneg fun _=>norm_nonneg _)
  intro j
  change (∫ y in ball (0:BVSpace (n+1)) s,‖(rescalePolarGradient hu G x (hr j) zero_lt_one 0).polar y-e‖ ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass)≤C*s^n*Q j
  rw [normalizedBV_polar_error hu G x e (hr j) s]
  have hU:(∫ y in ball x (r j*s),‖G.polar y-e‖ ∂G.mass)≤
      (∫ y in closedBall x (r j*s),‖G.polar y-e‖ ∂G.mass):=
    setIntegral_mono_set (polar_error_integrable G e _) (Eventually.of_forall fun _=>norm_nonneg _)
      (Eventually.of_forall ball_subset_closedBall)
  have hR0:0≤r j/(r j)^(n+1):=div_nonneg (hr j).le (pow_nonneg (hr j).le _)
  refine (mul_le_mul_of_nonneg_left hU hR0).trans ?_
  rw [←hEq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hUpper j) ENNReal.toReal_nonneg) hR0).trans_eq ?_
  have hA:r j/(r j)^(n+1)*(r j*s)^n=s^n:=by
    rw [pow_succ,mul_pow]
    field_simp [(hr j).ne']; ring
  calc
    _ = C*(r j/(r j)^(n+1)*(r j*s)^n)*Q j:=by ring
    _ = _:=by rw [hA]

end
end R136
