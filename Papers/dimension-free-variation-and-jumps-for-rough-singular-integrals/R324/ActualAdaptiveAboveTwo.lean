import R324.ActualAdaptiveBregmanEnergy
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000

lemma adaptive_power_young1 {r H C y:ℝ}(hr:1<r)(hH:0≤H)(hC:0≤C)(hy:0≤y):
    H*(C^(r-1)*y)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^r*y^r:=by
  let s:=r/(r-1)
  have hs:1≤s:=(le_div_iff₀ (by linarith:0<r-1)).mpr (by linarith)
  have hrs:r.HolderConjugate s:=Real.HolderConjugate.conjExponent hr
  have h:=Real.young_inequality_of_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hH) hy)
    (Real.rpow_nonneg hC (r-1)) hrs
  rw [←Real.rpow_mul hC,show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
    Real.mul_rpow (by positivity) hy] at h
  have h1:=(div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) r) (Real.rpow_nonneg hy r)) hr.le : (4*H)^r*y^r/r≤(4*H)^r*y^r)
  have h2:=div_le_self (Real.rpow_nonneg hC r) hs
  linarith only [h,h1,h2]
lemma adaptive_power_young2 {r H C G:ℝ}(hr:1<r)(hH:0≤H)(hC:0≤C)(hG:0≤G):
    H*(G^(r-1)*C)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^(r/(r-1))*G^r:=by
  let s:=r/(r-1)
  have hs:1≤s:=(le_div_iff₀ (by linarith:0<r-1)).mpr (by linarith)
  have hrs:r.HolderConjugate s:=Real.HolderConjugate.conjExponent hr
  have h:=Real.young_inequality_of_nonneg hC (mul_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hH) (Real.rpow_nonneg hG (r-1))) hrs
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hG _),←Real.rpow_mul hG,
    show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith]] at h
  have h1:=div_le_self (Real.rpow_nonneg hC r) hr.le
  have h2:=(div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) s) (Real.rpow_nonneg hG r)) hs : (4*H)^s*G^r/s≤(4*H)^s*G^r)
  change H*(G^(r-1)*C)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^s*G^r
  linarith only [h,h1,h2]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveCompleted_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M:ℝ}(hM:∀k x,|f k x|≤M)(c:ℝ)(N:ℕ):
    Integrable (fun x=>adaptiveCompletedEnergy (fun i=>f i x) c N) μ:=by
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (4*(N+1))).mono' (adaptiveCompletedEnergy_measurable hm c N).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖adaptiveCompletedEnergy (fun i=>f i x) c N‖≤4*(N+1)*G x^2
    rw [Real.norm_of_nonneg (adaptiveCompleted_nonneg _ _ _)]
    exact (adaptiveCompleted_le_absMax _ _ _).trans_eq (by unfold G;ring)

lemma adaptiveTotal_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤M)(hc:0≤c)(N:ℕ):
    Integrable (fun x=>adaptiveTotalEnergy (fun i=>f i x) c N) μ:=by
  unfold adaptiveTotalEnergy
  apply (adaptiveCompleted_integrable hm hf hM c N).add
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (c^2)).mono' ((adaptivePending_measurable hm c N).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖(adaptivePending (fun i=>f i x) c N)^2‖≤c^2*G x^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h:=pow_le_pow_left₀ (abs_nonneg _) (adaptivePending_bound (fun i=>f i x) hc N) 2
    rw [sq_abs,mul_pow] at h
    exact h

/-- Above-two actual adaptive energy comparison; predictable positive
weights are the previous completed-energy power. -/
theorem actual_adaptive_weighted_integral_payment (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hc:0≤c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptivePending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0):
    (∫x,∑k∈Finset.range N,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptiveResetSquare (fun i=>f i x) c (k+1) ∂μ)≤
      ∫x,(adaptiveCompletedEnergy (fun i=>f i x) c N)^(r-1)*(f N x)^2 ∂μ:=by
  let a:=fun x i=>f i x
  let C:=fun k x=>adaptiveCompletedEnergy (a x) c k
  let W:=fun k x=>(C k x)^(r-1)
  let E:=fun k x=>adaptiveTotalEnergy (a x) c k
  let P:=fun k x=>adaptivePending (a x) c k
  let D:=fun k x=>f (k+1) x-f k x
  let R:=fun k x=>adaptiveResetSquare (a x) c (k+1)
  let T:=fun k x=> W k x*(E (k+1) x-E k x)
  let F:=fun k x=> W k x*((f (k+1) x)^2-(f k x)^2)
  let Wb:=fun k=>((k+1:ℝ)*(4*M^2))^(r-1)
  have hW0:∀k x,0≤W k x:=fun k x=>Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _
  have hWm:∀k,Measurable (W k):=fun k=>(adaptiveCompletedEnergy_measurable hm c k).pow_const _
  have hWb:∀k x,‖W k x‖≤Wb k:=by
    intro k x
    rw [Real.norm_of_nonneg (hW0 k x)]
    apply Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) _ (by linarith)
    refine (adaptiveCompleted_le_absMax _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _)
      (runningAbsMax_le _ (fun j=>hM j x) _) 2) (by norm_num)) (by positivity)
  have hEI:∀k,Integrable (E k) μ:=fun k=>adaptiveTotal_integrable hm hf hM hc k
  have hRI:∀k,Integrable (R k) μ:=fun k=>by
    have hC1:=adaptiveCompleted_integrable hm hf hM c (k+1)
    have hC0:=adaptiveCompleted_integrable hm hf hM c k
    exact (hC1.sub hC0).congr (Eventually.of_forall fun x=>by change C (k+1) x-C k x=R k x;rw [show C (k+1) x=C k x+R k x from adaptiveCompleted_step _ _ _];ring)
  have hTI:∀k,Integrable (T k) μ:=fun k=>by
    simpa only [mul_comm] using ((hEI (k+1)).sub (hEI k)).bdd_mul (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hRIW:∀k,Integrable (fun x=>W k x*R k x) μ:=fun k=>by
    simpa only [mul_comm] using (hRI k).bdd_mul (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hF2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have hFI:∀k,Integrable (F k) μ:=fun k=>by
    simpa only [mul_comm] using ((hF2 (k+1)).sub (hF2 k)).bdd_mul (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hFN:Integrable (fun x=>W N x*(f N x)^2) μ:=by
    simpa only [mul_comm] using (hF2 N).bdd_mul (hWm N).aestronglyMeasurable ⟨Wb N,hWb N⟩
  have hD:∀k,Integrable (D k) μ:=fun k=>(hf _).sub (hf _)
  have hWPI:∀k,Integrable (fun x=>W k x*P k x*D k x) μ:=fun k=>by
    simpa only [mul_comm,←mul_assoc] using (hD k).bdd_mul ((hWm k).mul (adaptivePending_measurable hm c k)).aestronglyMeasurable
      ⟨Wb k*(c*M),fun x=>by
        change ‖W k x*P k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (P k x)]
        exact mul_le_mul (hWb k x) ((adaptivePending_bound _ hc _).trans (mul_le_mul_of_nonneg_left
          (runningAbsMax_le _ (fun j=>hM j x) _) hc)) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hWFI:∀k,Integrable (fun x=>W k x*f k x*D k x) μ:=fun k=>by
    simpa only [mul_comm,←mul_assoc] using (hD k).bdd_mul ((hWm k).mul (hm k)).aestronglyMeasurable
      ⟨Wb k*M,fun x=>by
        change ‖W k x*f k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (f k x)]
        exact mul_le_mul (hWb k x) (hM k x) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hEq:∀k,(∫x,T k x ∂μ)=∫x,F k x ∂μ:=by
    intro k
    have he:∀x,T k x=F k x+2*(W k x*P k x*D k x)-2*(W k x*f k x*D k x):=by
      intro x
      unfold T F D
      rw [show E (k+1) x=E k x+(f (k+1) x-f k x)^2+2*P k x*(f (k+1) x-f k x) from adaptiveTotalEnergy_step _ _ _]
      ring
    simp_rw [he]
    have h1:=integral_sub ((hFI k).add ((hWPI k).const_mul 2)) ((hWFI k).const_mul 2)
    simp only [Pi.add_apply,Pi.sub_apply] at h1
    rw [h1,integral_add (hFI k) ((hWPI k).const_mul 2),integral_const_mul,integral_const_mul,
      show (∫x,W k x*P k x*D k x ∂μ)=0 from hCross k,
      show (∫x,W k x*f k x*D k x ∂μ)=0 from hCrossF k]
    simp
  have h1:(∫x,∑k∈Finset.range N,W k x*R k x ∂μ)≤∫x,∑k∈Finset.range N,T k x ∂μ:=
    integral_mono (integrable_finset_sum _ (fun k _=>hRIW k)) (integrable_finset_sum _ (fun k _=>hTI k))
      (fun x=>adaptive_weighted_completed_le_total (a x) c r N)
  have h2:(∫x,∑k∈Finset.range N,T k x ∂μ)=∫x,∑k∈Finset.range N,F k x ∂μ:=by
    rw [integral_finset_sum _ (fun k _=>hTI k),integral_finset_sum _ (fun k _=>hFI k)]
    simp_rw [hEq]
  have h3:(∫x,∑k∈Finset.range N,F k x ∂μ)≤∫x,W N x*(f N x)^2 ∂μ:=
    integral_mono (integrable_finset_sum _ (fun k _=>hFI k)) hFN (fun x=>
      weighted_increasing_square_payment (fun k=>W k x) (fun k=>f k x)
        (fun i j hij=>Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_mono _ _ hij) (by linarith))
        (fun k=>hW0 k x) N)
  exact h1.trans (h2.trans_le h3)
end
end R324
