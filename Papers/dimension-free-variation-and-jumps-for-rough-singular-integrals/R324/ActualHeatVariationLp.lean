import R324.ActualAdaptiveAllLp
import R324.ActualVariationAlgebra
import R324.ActualVariationTransfer
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}

theorem actual_heatPath_variation_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻z,(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val z) q)^(p/q) ∂gaussianPathMeasure n s)≤
      heatVarLpC p q*(∫⁻z,ENNReal.ofReal (|heatPath s f (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  apply actual_adaptive_variation_Lp (fun i=>heatPath_measurable s hmf i) hp hq (n+1) _
      (actual_heatPath_max_Lp s hs hmf hf hM hp)
  intro m
  exact actual_heatPath_adaptive_completed_Lp s hs hmf hf hM (adaptiveLevel_pos m).le hp

theorem actual_heatReal_long_variation_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(p/q))≤
      heatVarLpC p q*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun z0 k=>rootedHeatPath s f k.val z0
  have ha:∀i:Time (n+1),Measurable (fun z0=>a z0 i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hI:∀x i,Integrable (fun z=>a (z,x) i) ν:=fun x i=>(integrable_const M).mono'
    ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z))
  have hPt:∀x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(p/q)≤
      ∫⁻z,(finiteVariationPower (a (z,x)) q)^(p/q) ∂ν:=by
    intro x
    have he:∀i:Time (n+1),heatReal (s i.val+s i.val) f x=(∫z,a (z,x) i ∂ν):=fun i=>
      (actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x).symm
    simp_rw [he]
    have h:=finiteVariation_average_le (μ:=ν) (fun z=>a (z,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hI x) (show 1≤q by linarith)
    have hh:=ENNReal.rpow_le_rpow h (show 0≤p by linarith)
    unfold finiteVariation at hh
    rw [←ENNReal.rpow_mul,show 1/q*p=p/q by ring] at hh
    refine hh.trans ?_
    have hJ:=lintegral_prob_power_le ν (fun z=>finiteVariation (a (z,x)) q)
      (finiteVariation_measurable _ (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) _) hp.le
    unfold finiteVariation at hJ
    simp_rw [←ENNReal.rpow_mul,show 1/q*p=p/q by ring] at hJ
    exact hJ
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun z0:(Fin (n+1)→Plane)×Plane=>(finiteVariationPower (a z0) q)^(p/q)):=
    (finiteVariationPower_measurable _ ha _).pow_const _
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z0=>(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val z0) q)^(p/q)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
  change (∫⁻z0,F (z0.2+(∑i:Fin (n+1),z0.1 i),z0.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy_Lp s hEnd f hmf p]
  exact actual_heatPath_variation_Lp s hs hmf hf hM hp hq

set_option maxHeartbeats 9000000 in
theorem actual_heatReal_monotone_variation_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q)^(p/q))≤
      heatVarLpC p q*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_variation_Lp s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hp hq
  have hPt:∀x:Plane,finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q≤finiteVariationPower (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x) q:=by
    intro x
    have he:∀i:Time N,heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
      intro i
      change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
      rw [reversedHalfTimes_twice]
      simp [u]
    let g:Time (N+1)→ℝ:=fun i=>heatReal (s i.val+s i.val) f x
    let e:Time N→Time (N+1):=fun i=>Fin.castSucc i.rev
    have he':(fun i:Time N=>heatReal (t i) f x)=(fun i=>g (e i)):=funext fun i=>(he i).symm
    rw [he']
    exact finiteVariationPower_reverse_subsequence g e (fun i j hij=>show j.rev.val < i.rev.val from Fin.rev_lt_rev.mpr hij) q
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤p/q by positivity))).trans h


theorem actual_complex_heat_monotone_variation_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatConvolution (t i) f x) q)^(p/q))≤
      2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fr x) q)^(p/q)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fi x) q)^(p/q)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_variation_Lp t ht hmr hr hMr hp hq
  have hI:=actual_heatReal_monotone_variation_Lp t ht hmi hi hMi hp hq
  have hmR:Measurable R:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _).pow_const _
  have hmI:Measurable I:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _).pow_const _
  have hPt:∀x:Plane,(finiteVariationPower (fun i=>heatConvolution (t i) f x) q)^(p/q)≤((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*(R x+I x):=by
    intro x
    have hTri:∀i j:Time N,‖heatConvolution (t j) f x-heatConvolution (t i) f x‖≤‖heatReal (t j) fr x-heatReal (t i) fr x‖+‖heatReal (t j) fi x-heatReal (t i) fi x‖:=by
      intro i j
      let z:=heatConvolution (t j) f x-heatConvolution (t i) f x
      have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
      have h:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
      rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at h
      unfold z at h
      simp_rw [Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
      exact h
    have hs:0≤p/q:=by positivity
    have hh:=ENNReal.rpow_le_rpow (finiteVariationPower_triangle_gate _ _ _ (show 0≤q by linarith) hTri) hs
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hs,
      ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show q*(p/q)=p by field_simp,
      ←ENNReal.ofReal_rpow_of_nonneg (by norm_num:0≤(2:ℝ)) (by linarith:0≤p)] at hh
    norm_num at hh
    exact (hh.trans (mul_le_mul_left' (ennreal_rpow_add_coarse _ _ hs) _)).trans_eq (by unfold R I;rw [mul_assoc])

  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm (f x)) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm (f x)) (by linarith))
  exact (mul_le_mul_left' (add_le_add (hR.trans (mul_le_mul_left' hBr _)) (hI.trans (mul_le_mul_left' hBi _))) _).trans_eq (by ring)
end
end R324
