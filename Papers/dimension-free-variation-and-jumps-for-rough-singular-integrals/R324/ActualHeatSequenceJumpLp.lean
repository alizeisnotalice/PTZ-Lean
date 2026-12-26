import R324.ActualHeatJumpLp
import R324.ActualComplexHeatJump
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}
theorem actual_heatReal_antitone_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Antitone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((J/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let s:=reversedHalfTimes t
  have hs:=reversedHalfTimes_antitone ht
  have hh:=actual_heatReal_long_jump_Lp (n:=N) s hs (reversedHalfTimes_end t) hmf hf hM (lam:=lam/4) (by positivity) hJ hp hBudget
  rw [show 4*(lam/4)=lam by ring] at hh
  refine (positiveMoment_mono volume (by positivity:p/2>0) (fun x=>?_)).trans hh
  have he:∀i:Time N,heatReal (t i) f x=heatReal (s (Fin.castSucc i).val+s (Fin.castSucc i).val) f x:=by
    intro i
    unfold s
    change heatReal (t i) f x=heatReal (reversedHalfTimes t i.val+reversedHalfTimes t i.val) f x
    rw [reversedHalfTimes_twice]
  simp_rw [he]
  exact_mod_cast finiteJumpCount_subsequence (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x)
    Fin.castSucc (fun i j hij=>hij) lam

theorem actual_heatReal_monotone_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((J/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  have hA:Antitone (fun i:Time N=>t i.rev):=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  have hh:=actual_heatReal_antitone_sequence_jump_Lp (fun i:Time N=>t i.rev) hA hmf hf hM hlam hJ hp hBudget
  have he:∀x:Plane,finiteJumpCount (fun i:Time N=>heatReal (t i.rev) f x) lam=
    finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:=fun x=>finiteJumpCount_reverse_eq (fun i:Time N=>heatReal (t i) f x) lam
  simp_rw [he] at hh
  exact hh
theorem actual_complex_heat_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,‖f x‖≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞))≤
      2*ENNReal.ofReal ((J/(lam/8))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hBr:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|fr x|^p))≤ENNReal.ofReal ((J/2)^p):=
    (mul_le_mul_left' (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))) _).trans hBudget
  have hBi:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|fi x|^p))≤ENNReal.ofReal ((J/2)^p):=
    (mul_le_mul_left' (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))) _).trans hBudget
  have hhR:=actual_heatReal_monotone_sequence_jump_Lp t ht hmr hr hMr (lam:=lam/2) (by positivity) hJ hp hBr
  have hhI:=actual_heatReal_monotone_sequence_jump_Lp t ht hmi hi hMi (lam:=lam/2) (by positivity) hJ hp hBi
  let R:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fr x) (lam/2):ℝ≥0∞)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fi x) (lam/2):ℝ≥0∞)
  have hmR:Measurable R:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmr) _
  have hmI:Measurable I:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmi) _
  have hPoint:∀x:Plane,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞)≤R x+I x:=by
    intro x
    have h:=finiteJumpCount_complex_split (fun i:Time N=>heatConvolution (t i) f x) (lam/2)
    rw [show 2*(lam/2)=lam by ring] at h
    simp_rw [heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    unfold R I fr fi
    exact_mod_cast h
  refine (positiveMoment_mono volume (by positivity:p/2>0) hPoint).trans
    ((positiveMoment_add volume (by positivity:p/2>0) hmR hmI).trans ?_)
  rw [show lam/2/4=lam/8 by ring] at hhR hhI
  exact (add_le_add hhR hhI).trans_eq (by ring)
end
end R324
