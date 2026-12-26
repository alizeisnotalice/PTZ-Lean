import R324.ActualPredictableMaxL2
import R324.ActualComplexHeatJump
import R324.ActualProbabilityShiftL2
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxSq (a:Time N→E):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^2))
lemma finiteMaxSq_ge (a:Time N→E)(i:Time N):ENNReal.ofReal (‖a i‖^2)≤finiteMaxSq a:=Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (Finset.mem_univ _)
lemma finiteMaxSq_le (a:Time N→E){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^2)≤B):finiteMaxSq a≤B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxSq_add (a b:Time N→E):finiteMaxSq (fun i=>a i+b i)≤2*(finiteMaxSq a+finiteMaxSq b):=by
  apply finiteMaxSq_le
  intro i
  have h:‖a i+b i‖^2≤2*(‖a i‖^2+‖b i‖^2):=(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖a i‖-‖b i‖)])
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_left' (add_le_add (finiteMaxSq_ge a i) (finiteMaxSq_ge b i)) _
lemma finiteMaxSq_le_square_sum (a:Time N→E):finiteMaxSq a≤∑i,ENNReal.ofReal (‖a i‖^2):=
  finiteMaxSq_le a (fun i=>Finset.single_le_sum (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (fun _ _=>bot_le) (Finset.mem_univ i))

lemma finiteMaxSq_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>finiteMaxSq (a x)):=by
  unfold finiteMaxSq
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _
theorem actual_heatPath_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤M):
    (∫⁻p,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2) ∂gaussianPathMeasure n s)≤
      4*(∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s):=by
  apply actual_predictable_max_L2 (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    (heatPath_bound s hmf hM) (n+1)
  intro k j hkj
  let B:=fun p:Plane×(Fin (n+1)→Plane)=>maxPayCoeff (fun i=>heatPath s f i p) k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (maxPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) k)
    (fun p=>by unfold B;rw [maxPayCoeff_abs];exact (runningAbsIncrement_le _ _).trans (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i p) _))
  intro i hi x z t
  apply maxPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

theorem actual_heatReal_long_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤M):
    (∫⁻x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun p k=>rootedHeatPath s f k p
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun p=>runningAbsMax (a p) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀p,0≤G p∧G p≤M:=fun p=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (p.2+(∑i:Fin (n+1),p.1 i),p.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x)≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^2) ∂ν:=by
    intro x
    apply finiteMaxSq_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hB 2)).trans ?_
    have hh:=actual_probability_integral_square ν (fun z=>(G (z,x):ℂ))
      (Complex.continuous_ofReal.measurable.comp (hG.comp (measurable_id.prodMk measurable_const)))
    change ENNReal.ofReal (‖∫z,(G (z,x):ℂ) ∂ν‖^2)≤∫⁻z,ENNReal.ofReal (‖(G (z,x):ℂ)‖^2) ∂ν at hh
    have he:(∫z,(G (z,x):ℂ) ∂ν)=((∫z,G (z,x) ∂ν : ℝ):ℂ):=integral_ofReal
    rw [he] at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos,
      abs_of_nonneg (hGb _).1,sq_abs] using hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G p)^2)):=hG.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const 2 |>.ennreal_ofReal
  change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy s hEnd f hmf]
  exact actual_heatPath_max_L2 s hs hmf hf hM

theorem actual_heatReal_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatReal (t i) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_L2 s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxSq_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxSq_ge _ _

theorem actual_complex_heat_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,‖f x‖≤M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatConvolution (t i) f x))≤8*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fr x)
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fi x)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_L2 t ht hmr hr hMr
  have hI:=actual_heatReal_monotone_max_L2 t ht hmi hi hMi
  have hmR:Measurable R:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmr)
  have hmI:Measurable I:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmi)
  have hPt:∀x:Plane,finiteMaxSq (fun i=>heatConvolution (t i) f x)≤R x+I x:=by
    intro x
    apply finiteMaxSq_le
    intro i
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM,
      ←pow_two,←pow_two,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact add_le_add (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fr x) i)
      (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fi x) i)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))
  exact (add_le_add (hR.trans (mul_le_mul_left' hBr _)) (hI.trans (mul_le_mul_left' hBi _))).trans_eq (by ring)
end
end R324
