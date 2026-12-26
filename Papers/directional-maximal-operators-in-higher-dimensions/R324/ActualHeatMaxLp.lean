import R324.ActualPredictableDoobLp
import R324.FiniteAverageMoment
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxPower (a:Time N→E)(p:ℝ):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^p))
lemma finiteMaxPower_ge (a:Time N→E)(p:ℝ)(i:Time N):ENNReal.ofReal (‖a i‖^p)≤finiteMaxPower a p:=
  Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^p)) (Finset.mem_univ _)
lemma finiteMaxPower_le (a:Time N→E)(p:ℝ){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^p)≤B):finiteMaxPower a p≤B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxPower_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(p:ℝ):
    Measurable (fun x=>finiteMaxPower (a x) p):=by
  unfold finiteMaxPower
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^p))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const p |>.ennreal_ofReal).max ih
  exact h _

def heatMaxLpC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*(p/(p-1)))^p)
theorem actual_heatPath_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤M)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p) ∂gaussianPathMeasure n s)≤
      heatMaxLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s f (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:= (abs_nonneg (f 0)).trans (hM 0)
  apply actual_predictable_max_Lp (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    hM0 (heatPath_bound s hmf hM) hp (n+1)
  intro k j hkj
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerPayCoeff (fun i=>heatPath s f i z) p k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (powerPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) p k)
    (fun z=>by
      unfold B
      rw [powerPayCoeff_abs _ hp]
      exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i z) _) (by linarith)))
  intro i hi x z t
  apply powerPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

lemma actual_terminal_path_energy_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f)(p:ℝ):
    (∫⁻z,ENNReal.ofReal (|heatPath (n:=n) s f (n+1) z|^p) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal (|f x|^p):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal (|heatPath s f (n+1) z|^p)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).abs.pow_const p).ennreal_ofReal
  have he:∀z:(Fin (n+1)→Plane)×Plane,F (z.2+(∑i:Fin (n+1),z.1 i),z.1)=ENNReal.ofReal (|f z.2|^p):=by
    intro z
    unfold F
    change ENNReal.ofReal (|rootedHeatPath s f (n+1) z|^p)=_
    rw [rootedHeatPath_eq s f le_rfl z.1 z.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻z,F z ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (|f z.2|^p)):=((hmf.comp measurable_snd).abs.pow_const p).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

theorem actual_heatReal_long_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun z k=>rootedHeatPath s f k z
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun z=>runningAbsMax (a z) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀z,0≤G z∧G z≤M:=fun z=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (z.2+(∑i:Fin (n+1),z.1 i),z.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^p) ∂ν:=by
    intro x
    apply finiteMaxPower_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hB (by linarith))).trans ?_
    have hh:=lintegral_prob_power_le ν (fun z=>ENNReal.ofReal (G (z,x)))
      ((hG.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal) hp.le
    rw [←ofReal_integral_eq_lintegral_ofReal (hGI x) (Eventually.of_forall fun z=>(hGb _).1),
      ENNReal.ofReal_rpow_of_nonneg hPos (by linarith:0≤p)] at hh
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hGb _).1 (by linarith:0≤p)] at hh
    exact hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G z)^p)):=hG.pow_const p |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const p |>.ennreal_ofReal
  change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy_Lp s hEnd f hmf p]
  exact actual_heatPath_max_Lp s hs hmf hf hM hp

theorem actual_heatReal_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatReal (t i) f x) p)≤heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_Lp s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hp
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxPower_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxPower_ge _ _ _

theorem actual_complex_heat_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatConvolution (t i) f x) p)≤
      ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fr x) p
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fi x) p
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_Lp t ht hmr hr hMr hp
  have hI:=actual_heatReal_monotone_max_Lp t ht hmi hi hMi hp
  have hmR:Measurable R:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _
  have hmI:Measurable I:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _
  have hPt:∀x:Plane,finiteMaxPower (fun i=>heatConvolution (t i) f x) p≤ENNReal.ofReal ((2:ℝ)^p)*(R x+I x):=by
    intro x
    apply finiteMaxPower_le
    intro i
    let z:=heatConvolution (t i) f x
    let u:=heatReal (t i) fr x
    let v:=heatReal (t i) fi x
    have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    have hh:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
    rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at hh
    have h1:‖z‖≤|u|+|v|:=by simpa only [z,u,v,fr,fi,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] using hh
    have h2:‖z‖≤2*max |u| |v|:=h1.trans (by linarith [le_max_left |u| |v|,le_max_right |u| |v|])
    change ENNReal.ofReal (‖z‖^p)≤_
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith))).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _)),ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    apply mul_le_mul_left'
    rcases le_total |u| |v| with huv|hvu
    · rw [max_eq_right huv]
      exact (show ENNReal.ofReal (‖v‖^p)≤I x from finiteMaxPower_ge _ _ _).trans le_add_self
    · rw [max_eq_left hvu]
      exact (show ENNReal.ofReal (‖u‖^p)≤R x from finiteMaxPower_ge _ _ _).trans le_self_add
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))
  exact (mul_le_mul_left' (add_le_add (hR.trans (mul_le_mul_left' hBr _)) (hI.trans (mul_le_mul_left' hBi _))) _).trans_eq (by ring)
end
end R324
