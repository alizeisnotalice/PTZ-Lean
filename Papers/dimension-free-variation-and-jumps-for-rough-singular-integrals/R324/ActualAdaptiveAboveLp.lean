import R324.ActualAdaptiveAboveTwo
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def adaptiveHighH (r:ℝ):ℝ:=r*2^(r-1)
def adaptiveHighC1 (r:ℝ):ℝ:=(4*adaptiveHighH r)^r
def adaptiveHighC2 (r:ℝ):ℝ:=(4*adaptiveHighH r)^(r/(r-1))*4^r
def heatAdaptiveHighC (r:ℝ):ℝ≥0∞:=ENNReal.ofReal (adaptiveHighC1 r)+ENNReal.ofReal (adaptiveHighC2 r)*heatMaxLpC (2*r)
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma adaptiveCompleted_bounded (a:ℕ→ℝ){M:ℝ}(hM:∀k,|a k|≤M)(hM0:0≤M)(c:ℝ)(N:ℕ):
    adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*M^2):=
  (adaptiveCompleted_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_le _ hM _) 2) (by norm_num)) (by positivity))

/-- Genuine high exponent adaptive reset energy on a measure space with
predictable payments; constants are independent of reset coefficient/depth. -/
theorem actual_adaptive_completed_Lp_above_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hc:0≤c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptivePending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^(2*r)) ∂μ)≤
      heatMaxLpC (2*r)*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^r) ∂μ)≤
      heatAdaptiveHighC r*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ):=by
  let a:=fun x i=>f i x
  let C:=fun x=>adaptiveCompletedEnergy (a x) c N
  let G:=fun x=>runningAbsMax (a x) N
  let H:=adaptiveHighH r
  let A:=adaptiveHighC1 r
  let B:=adaptiveHighC2 r
  let W:=fun x=>(C x)^(r-1)*(f N x)^2
  let V:=fun x=>(4*(G x)^2)^(r-1)*C x
  let P:=fun x=>∑k∈Finset.range N,(adaptiveCompletedEnergy (a x) c k)^(r-1)*adaptiveResetSquare (a x) c (k+1)
  have hH:0≤H:=by unfold H adaptiveHighH;positivity
  have hA:0≤A:=Real.rpow_nonneg (by positivity:0≤4*H) _
  have hB:0≤B:=mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) _) (Real.rpow_nonneg (by norm_num) _)
  have hC0:∀x,0≤C x:=fun x=>adaptiveCompleted_nonneg _ _ _
  have hG0:∀x,0≤G x:=fun x=>runningAbsMax_nonneg _ _
  have hCb:∀x,|C x|≤(N+1:ℝ)*(4*M^2):=fun x=>by rw [abs_of_nonneg (hC0 x)];exact adaptiveCompleted_bounded _ (fun k=>hM k x) hM0 _ _
  have hGb:∀x,|G x|≤M:=fun x=>by rw [abs_of_nonneg (hG0 x)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hCm:Measurable C:=adaptiveCompletedEnergy_measurable hm _ _
  have hGm:Measurable G:=runningAbsMax_measurable hm _
  have hCI:Integrable C μ:=adaptiveCompleted_integrable hm hf hM _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf _
  have hCp:Integrable (fun x=>(C x)^r) μ:=(integrable_power_of_bounded (p:=r) hCI hCb (by positivity) hr.le).congr
    (Eventually.of_forall fun x=>by change |C x|^r=C x^r;rw [abs_of_nonneg (hC0 x)])
  have hGp:Integrable (fun x=>(G x)^(2*r)) μ:=(integrable_power_of_bounded (p:=2*r) hGI hGb hM0 (by linarith)).congr
    (Eventually.of_forall fun x=>by change |G x|^(2*r)=G x^(2*r);rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^(2*r)) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 (by linarith)
  have hWI:Integrable W μ:=by
    simpa only [W,mul_comm] using (integrable_sq_of_bounded (hf N) (hM N)).bdd_mul
      (hCm.pow_const (r-1)).aestronglyMeasurable
      ⟨((N+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hC0 x) _)]
        exact Real.rpow_le_rpow (hC0 x) ((le_abs_self _).trans (hCb x)) (by linarith)⟩
  have hVI:Integrable V μ:=by
    simpa only [V,mul_comm] using hCI.bdd_mul ((measurable_const.mul (hGm.pow_const (2:ℕ))).pow_const (r-1)).aestronglyMeasurable
      ⟨(4*M^2)^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 x) ((le_abs_self _).trans (hGb x)) 2) (by norm_num)⟩
  have hPI:Integrable P μ:=by
    apply integrable_finset_sum
    intro k hk
    let Z:=fun x=>adaptiveCompletedEnergy (a x) c k
    let D:=fun x=>adaptiveResetSquare (a x) c (k+1)
    have hDI:Integrable D μ:=((adaptiveCompleted_integrable hm hf hM c (k+1)).sub
      (adaptiveCompleted_integrable hm hf hM c k)).congr (Eventually.of_forall fun x=>by
        change adaptiveCompletedEnergy (a x) c (k+1)-Z x=D x
        rw [adaptiveCompleted_step];ring)
    simpa only [Z,D,mul_comm] using hDI.bdd_mul ((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).aestronglyMeasurable
      ⟨((k+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hM j x) hM0 _ _) (by linarith)⟩
  have hBudget:(∫x,C x^r ∂μ)≤H*((∫x,W x ∂μ)+(∫x,V x ∂μ)):=by
    have h0:=integral_mono hCp ((hPI.add hVI).const_mul H)
      (fun x=>adaptive_completed_power_budget (a x) c hr N)
    simp only [Pi.add_apply] at h0
    rw [integral_const_mul,integral_add hPI hVI] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (actual_adaptive_weighted_integral_payment hm hf hM0 hM hc hr N hCross hCrossF) _) hH)
  have hWpay:H*(∫x,W x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*A*(∫x,|f N x|^(2*r) ∂μ):=by
    have hPt:∀x,H*W x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*A)*|f N x|^(2*r):=by
      intro x
      have h:=adaptive_power_young1 hr hH (hC0 x) (sq_nonneg (f N x))
      rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)] at h
      norm_num at h
      exact h
    have h:=integral_mono (hWI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hFp.const_mul ((1/4:ℝ)*A))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hFp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hVpay:H*(∫x,V x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*B*(∫x,(G x)^(2*r) ∂μ):=by
    have hPt:∀x,H*V x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*B)*(G x)^(2*r):=by
      intro x
      have h:=adaptive_power_young2 hr hH (hC0 x) (by positivity:0≤4*(G x)^2)
      have hPow:(4*(G x)^2)^r=(4:ℝ)^r*(G x)^(2*r):=by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),←Real.rpow_natCast,←Real.rpow_mul (hG0 x)]
        norm_num
      rw [hPow] at h
      change H*V x≤_
      convert h using 1
      unfold B adaptiveHighC2 H
      ring
    have h:=integral_mono (hVI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hGp.const_mul ((1/4:ℝ)*B))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hGp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hPay:(∫x,C x^r ∂μ)≤A*(∫x,|f N x|^(2*r) ∂μ)+B*(∫x,(G x)^(2*r) ∂μ):=by
    nlinarith only [hBudget,hWpay,hVpay,
      mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) (2*r)),
      mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) (2*r))]
  change (∫⁻x,ENNReal.ofReal ((C x)^r) ∂μ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hCp (Eventually.of_forall fun x=>Real.rpow_nonneg (hC0 x) _)]
  refine (ENNReal.ofReal_le_ofReal hPay).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) _))
      (mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) _)),
    ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,
    ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _)]
  exact (add_le_add_left (mul_le_mul_left' hMax (ENNReal.ofReal B)) _).trans_eq (by unfold heatAdaptiveHighC A B;ring)

lemma adaptiveCompleted_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    adaptiveCompletedEnergy a c k=adaptiveCompletedEnergy b c k:=by
  induction k with
  | zero=>simp [adaptiveCompleted_zero]
  | succ k ih=>
    rw [adaptiveCompleted_step,adaptiveCompleted_step,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
    congr 1
    unfold adaptiveResetSquare
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [h (k+1) le_rfl,runningAbsMax_prefix_congr _ h,
      adaptiveHeld_prefix_congr c k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

theorem actual_heatPath_adaptive_completed_Lp_above_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c r:ℝ}(hM:∀x,|g x|≤M)(hc:0≤c)(hr:1<r):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^r) ∂gaussianPathMeasure n s)≤
      heatAdaptiveHighC r*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^(2*r)) ∂gaussianPathMeasure n s):=by
  let f:=fun k=>heatPath (n:=n) s g k
  have hM0:0≤M:=(abs_nonneg (g 0)).trans (hM 0)
  have hm:∀k,Measurable (f k):=fun k=>heatPath_measurable s hmg k
  have hfm:∀k z,|f k z|≤M:=heatPath_bound s hmg hM
  apply actual_adaptive_completed_Lp_above_two hm (fun k=>heatPath_integrable s hmg hg hM k) hM0 hfm hc hr (n+1) _ _
    (actual_heatPath_max_Lp s hs hmg hg hM (by linarith))
  · intro k
    let B:=fun z=>(adaptiveCompletedEnergy (fun j=>f j z) c k)^(r-1)*adaptivePending (fun j=>f j z) c k
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (adaptivePending_measurable hm c k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          ((adaptivePending_bound _ hc _).trans (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>hfm j z) _) hc))
          (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [adaptiveCompleted_prefix_congr c k he,adaptivePending_prefix_congr c k he]
  · intro k
    let B:=fun z=>(adaptiveCompletedEnergy (fun j=>f j z) c k)^(r-1)*f k z
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (hm k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          (hfm k z) (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [adaptiveCompleted_prefix_congr c k he,he k le_rfl]
end
end R324
