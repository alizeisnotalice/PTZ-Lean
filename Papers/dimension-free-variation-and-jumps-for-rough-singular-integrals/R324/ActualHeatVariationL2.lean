import R324.ActualVariationAlgebra
import R324.ActualVariationTransfer
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}

def heatVarC2 (q:ℝ):ℝ≥0∞:=adaptiveMomentC q*(4+adaptiveGeom q)
lemma heatVarC2_ne_top {q:ℝ}(hq:2<q):heatVarC2 q≠⊤:=
  ENNReal.mul_ne_top (adaptiveMomentC_ne_top hq) (ENNReal.add_ne_top.mpr ⟨by norm_num,adaptiveGeom_ne_top hq⟩)

theorem actual_heatPath_variation_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻p,(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val p) q)^(2/q) ∂gaussianPathMeasure n s)≤
      heatVarC2 q*(∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s):=by
  apply actual_adaptive_variation_L2 (fun i=>heatPath_measurable s hmf i) hq (n+1)
      _ (actual_heatPath_max_L2 s hs hmf hf hM)
  intro m
  apply actual_adaptive_completed_budget (fun k=>heatPath_measurable s hmf k)
    (fun k=>heatPath_integrable s hmf hf hM k) (heatPath_bound s hmf hM)
    (adaptiveLevel_pos m).le (n+1)
  · intro k
    let B:=fun p:Plane×(Fin (n+1)→Plane)=>adaptivePending (fun j=>heatPath s f j p) (adaptiveLevel m) k
    apply actual_heatPath_cross_zero s hs hmf hf hM k B
      (adaptivePending_measurable (fun j=>heatPath_measurable s hmf j) _ k)
      (fun p=>(adaptivePending_bound _ (adaptiveLevel_pos m).le k).trans
        (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>heatPath_bound s hmf hM j p) _) (adaptiveLevel_pos m).le))
    intro i hi x z t
    apply adaptivePending_prefix_congr
    intro j hj
    exact heatPath_update_before s f x z i t (hj.trans_eq hi.symm)
  · intro k
    apply actual_heatPath_cross_zero s hs hmf hf hM k (heatPath s f k) (heatPath_measurable s hmf k) (heatPath_bound s hmf hM k)
    intro i hi x z t
    exact heatPath_update_before s f x z i t hi.symm.le

theorem actual_heatReal_long_variation_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(2/q))≤
      heatVarC2 q*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun p k=>rootedHeatPath s f k.val p
  have ha:∀i:Time (n+1),Measurable (fun p=>a p i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hI:∀x i,Integrable (fun z=>a (z,x) i) ν:=fun x i=>(integrable_const M).mono'
    ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z))
  have hPt:∀x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(2/q)≤
      ∫⁻z,(finiteVariationPower (a (z,x)) q)^(2/q) ∂ν:=by
    intro x
    have he:∀i:Time (n+1),heatReal (s i.val+s i.val) f x=(∫z,a (z,x) i ∂ν):=fun i=>
      (actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x).symm
    simp_rw [he]
    have h:=finiteVariation_average_le (μ:=ν) (fun z=>a (z,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hI x) (show 1≤q by linarith)
    have hh:=ENNReal.rpow_le_rpow h (show 0≤(2:ℝ) by norm_num)
    unfold finiteVariation at hh
    rw [←ENNReal.rpow_mul,show 1/q*2=2/q by ring] at hh
    refine hh.trans ?_
    have hJ:=lintegral_prob_power_le ν (fun z=>finiteVariation (a (z,x)) q)
      (finiteVariation_measurable _ (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) _) (show 1≤(2:ℝ) by norm_num)
    unfold finiteVariation at hJ
    simp_rw [←ENNReal.rpow_mul,show 1/q*2=2/q by ring] at hJ
    exact hJ
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>(finiteVariationPower (a p) q)^(2/q)):=
    (finiteVariationPower_measurable _ ha _).pow_const _
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val p) q)^(2/q)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
  change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy s hEnd f hmf]
  exact actual_heatPath_variation_L2 s hs hmf hf hM hq

set_option maxHeartbeats 9000000 in
theorem actual_heatReal_monotone_variation_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q)^(2/q))≤
      heatVarC2 q*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_variation_L2 s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hq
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
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤2/q by positivity))).trans h

theorem actual_complex_heat_monotone_variation_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,‖f x‖≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatConvolution (t i) f x) q)^(2/q))≤
      8*heatVarC2 q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fr x) q)^(2/q)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fi x) q)^(2/q)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_variation_L2 t ht hmr hr hMr hq
  have hI:=actual_heatReal_monotone_variation_L2 t ht hmi hi hMi hq
  have hmR:Measurable R:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _).pow_const _
  have hmI:Measurable I:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _).pow_const _
  have hPt:∀x:Plane,(finiteVariationPower (fun i=>heatConvolution (t i) f x) q)^(2/q)≤4*(R x+I x):=by
    intro x
    apply finiteVariationSquared_triangle_gate _ (fun i=>heatReal (t i) fr x) (fun i=>heatReal (t i) fi x) hq.le
    intro i j
    let z:=heatConvolution (t j) f x-heatConvolution (t i) f x
    have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    have h:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
    rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at h
    unfold z at h
    simp_rw [Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    exact h
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))
  exact (mul_le_mul_left' (add_le_add (hR.trans (mul_le_mul_left' hBr _)) (hI.trans (mul_le_mul_left' hBi _))) _).trans_eq (by ring)
end
end R324
