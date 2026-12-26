import R324.ActualAdaptiveBregmanEnergy
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma actual_cross_zero_Bregman_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hp:1<p)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N) μ∧
      (∫x,adaptiveBregmanTotal (fun i=>f i x) c p N ∂μ)≤∫x,powerPhi p (f N x) ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>adaptiveBregmanTotal (fun i=>f i x) c p k
  let H:ℕ→X→ℝ:=fun k x=>powerGrad p (adaptiveHeld (fun i=>f i x) c k)
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  let P:ℕ→X→ℝ:=fun k x=>powerPhi p (f k x)
  have hP:∀k,Integrable (P k) μ:=fun k=>integrable_power_of_bounded (hf k) (hM k) hM0 hp.le
  have hD:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hHm:∀k,Measurable (H k):=fun k=>(powerGrad_measurable p).comp (adaptiveHeld_measurable hm c k)
  have hHb:∀k x,|H k x|≤p*M^(p-1):=by
    intro k x
    unfold H
    rw [powerGrad_abs hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ((adaptiveHeld_bound _ _ _).trans
      (runningAbsMax_le _ (fun j=>hM j x) _)) (by linarith)) (by linarith)
  have hHd:∀k,Integrable (fun x=>H k x*d k x) μ:=fun k=>by
    simpa only [mul_comm] using (hD k).bdd_mul (hHm k).aestronglyMeasurable
      ⟨p*M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hHb k x⟩
  have he:∀k,e (k+1)=(fun x=>e k x+(P (k+1) x-P k x)-H k x*d k x):=fun k=>funext fun x=>adaptiveBregmanTotal_step _ _ _ _
  have hI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,adaptiveBregmanTotal_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>rw [he];exact (ih.add ((hP _).sub (hP _))).sub (hHd k)
  have hB:∀k,(∫x,e k x ∂μ)≤∫x,P k x ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>adaptiveBregmanTotal_zero _ _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>Real.rpow_nonneg (abs_nonneg _) _
    | succ k ih=>
      rw [he]
      have hE:=integral_sub ((hI k).add ((hP (k+1)).sub (hP k))) (hHd k)
      simp only [Pi.add_apply,Pi.sub_apply] at hE
      have hAdd:=integral_add (hI k) ((hP (k+1)).sub (hP k))
      have hSub:=integral_sub (hP (k+1)) (hP k)
      simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub
      rw [hE,hAdd,hSub,
        show (∫x,H k x*d k x ∂μ)=0 from hCross k,sub_zero]
      linarith
  exact ⟨hI N,hB N⟩

theorem actual_adaptive_completed_Lp_below_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hp:1<p)(hp2:p≤2)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2)) ∂μ)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_Bregman_energy hm hf hM0 hM hp N hCross
  have hN:∀x,0≤adaptiveBregmanTotal (fun i=>f i x) c p N:=fun x=>adaptiveBregmanTotal_nonneg _ _ hp _
  let C:=2/(p*(p-1))
  have hC:0<C:=div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  let e:=fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N
  have hEm:Measurable e:=by
    unfold e adaptiveBregmanTotal adaptiveBregmanCompleted
    apply Measurable.add
    · exact Finset.measurable_sum _ (fun j _=>by
        unfold adaptiveBregmanReset
        by_cases hj:j=0
        · simp [hj]
        · simp only [if_neg hj]
          apply Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j))
            ((hm j).sub (adaptiveHeld_measurable hm c (j-1))).abs)
          unfold powerBregman
          exact (((powerPhi_measurable p).comp (hm j)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c (j-1)))).sub
            (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c (j-1))).mul ((hm j).sub (adaptiveHeld_measurable hm c (j-1))))
          exact measurable_const)
    · unfold powerBregman
      exact (((powerPhi_measurable p).comp (hm N)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c N))).sub
        (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c N)).mul ((hm N).sub (adaptiveHeld_measurable hm c N)))
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hE:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPt:∀x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2))≤
      ENNReal.ofReal C*ENNReal.ofReal (e x)+ENNReal.ofReal ((G x)^p):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (adaptive_completed_power_lt_two_bound (fun i=>f i x) c hp hp2 N)).trans_eq ?_
    change ENNReal.ofReal (C*e x+(G x)^p)=_
    rw [ENNReal.ofReal_add (mul_nonneg hC.le (hN x)) (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _),ENNReal.ofReal_mul hC.le]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left (measurable_const.mul hEm.ennreal_ofReal),lintegral_const_mul _ hEm.ennreal_ofReal]
  exact (add_le_add (mul_le_mul_left' hE _) hMax).trans_eq (by unfold C;ring)

theorem actual_heatPath_adaptive_completed_Lp_below_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hp:1<p)(hp2:p≤2):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:0≤M:=(abs_nonneg (g 0)).trans (hM 0)
  apply actual_adaptive_completed_Lp_below_two (fun k=>heatPath_measurable s hmg k)
    (fun k=>heatPath_integrable s hmg hg hM k) hM0 (heatPath_bound s hmg hM) hp hp2 (n+1) _
    (actual_heatPath_max_Lp s hs hmg hg hM hp)
  intro k
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerGrad p (adaptiveHeld (fun j=>heatPath s g j z) c k)
  apply actual_heatPath_cross_zero s hs hmg hg hM k B
    ((powerGrad_measurable p).comp (adaptiveHeld_measurable (fun j=>heatPath_measurable s hmg j) c k))
    (fun z=>by unfold B;rw [powerGrad_abs hp];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      ((adaptiveHeld_bound _ _ _).trans (runningAbsMax_le _ (fun j=>heatPath_bound s hmg hM j z) _)) (by linarith)) (by linarith))
  intro i hi x z t
  unfold B
  congr 1
  apply adaptiveHeld_prefix_congr
  intro j hj
  exact heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
end
end R324
