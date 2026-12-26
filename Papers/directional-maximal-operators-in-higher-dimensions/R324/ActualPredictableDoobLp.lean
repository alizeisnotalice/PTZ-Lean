import R324.ActualPredictablePowerMax
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma real_doob_young {p G y:ℝ}(hp:1<p)(hG:0≤G)(hy:0≤y):
    p/(p-1)* (G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)* (2*(p/(p-1)))^p*y^p:=by
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hc1:1≤c:=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:p.HolderConjugate c:=Real.HolderConjugate.conjExponent hp
  have hY:=Real.young_inequality_of_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) hc.le) hy)
    (Real.rpow_nonneg hG (p-1)) hpq
  rw [←Real.rpow_mul hG,show (p-1)*c=p by unfold c;field_simp [show p-1≠0 by linarith],Real.mul_rpow (by positivity) hy] at hY
  have h1:(2*c)^p*y^p/p≤(2*c)^p*y^p:=div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hy _)) hp.le
  have h2:G^p/c≤G^p:=div_le_self (Real.rpow_nonneg hG _) hc1
  change c*(G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)*(2*c)^p*y^p
  linarith only [hY,h1,h2]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
/-- Actual arbitrary real p>1 Doob receiver on sigma-finite or infinite
mass, for bounded integrable signed finite paths with the literal
predictable weighted cross-orthogonality. -/
theorem actual_predictable_max_Lp (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M p:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hp:1<p)(N:ℕ)
    (hCross:∀k j,k≤j→(∫x,powerPayCoeff (fun i=>f i x) p k*(f (j+1) x-f j x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      ENNReal.ofReal ((2*(p/(p-1)))^p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  let a:=fun x k=>f k x
  let G:=fun x=>runningAbsMax (a x) N
  let D:=fun k x=>runningPowerIncrement (a x) p k
  let B:=fun k x=>powerPayCoeff (a x) p k
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hP:0≤p-1:=by linarith
  have hG0:∀x,0≤G x:=fun x=>runningAbsMax_nonneg _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hM':∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hGp:Integrable (fun x=>(G x)^p) μ:= (integrable_power_of_bounded hGI hM' hM0 hp.le).congr
    (Eventually.of_forall fun x=>by change |G x|^p=G x^p;rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hB:∀k x,|B k x|≤M^(p-1):=fun k x=>by
    rw [show |B k x|=D k x from powerPayCoeff_abs _ hp _]
    exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun j=>hM j x) _) hP)
  have hBI:∀k j,Integrable (fun x=>B k x*f j x) μ:=fun k j=>by
    simpa only [mul_comm] using (hf j).bdd_mul (powerPayCoeff_measurable hm p k).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hB k x⟩
  have hPay:∀k j,k≤j→(∫x,B k x*f k x ∂μ)=∫x,B k x*f j x ∂μ:=by
    intro k j hj
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [show k+(l+1)=k+l+1 by omega,ih (by omega)]
      have h:=hCross k (k+l) (by omega)
      simp_rw [mul_sub] at h
      rw [integral_sub (hBI _ _) (hBI _ _),sub_eq_zero] at h
      exact h.symm
  have hD:∀k,Integrable (fun x=>D k x*|f k x|) μ:=fun k=>(hBI k k).congr
    (Eventually.of_forall fun x=>powerPayCoeff_mul _ _ _)
  have hGprod:Integrable (fun x=>G x^(p-1) * |f N x|) μ:=by
    simpa only [mul_comm] using (hf N).abs.bdd_mul ((runningAbsMax_measurable hm N).pow_const _).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by
        change ‖G x^(p-1)‖≤_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG0 x) _)]
        exact Real.rpow_le_rpow (hG0 x) (by have h:=hM' x;rw [abs_of_nonneg (hG0 x)] at h;exact h) hP⟩
  have h1:(∫x,G x^p ∂μ)≤c*∑k∈Finset.range (N+1),∫x,D k x*|f k x| ∂μ:=by
    rw [←integral_finset_sum _ (fun k _=>hD k),←integral_const_mul]
    exact integral_mono hGp ((integrable_finset_sum _ (fun k _=>hD k)).const_mul c)
      (fun x=>runningAbsMax_power_payment (a x) hp N)
  have h2:∑k∈Finset.range (N+1),(∫x,D k x*|f k x| ∂μ)≤∫x,G x^(p-1) * |f N x| ∂μ:=by
    have hEq:∀k,(∫x,D k x*|f k x| ∂μ)=∫x,B k x*f k x ∂μ:=fun k=>integral_congr_ae (Eventually.of_forall fun x=>(powerPayCoeff_mul _ _ _).symm)
    simp_rw [hEq]
    have hEqPay:∀k∈Finset.range (N+1),(∫x,B k x*f k x ∂μ)=∫x,B k x*f N x ∂μ:=fun k hk=>hPay k N (by have h:=Finset.mem_range.mp hk;omega)
    rw [Finset.sum_congr rfl hEqPay,←integral_finset_sum _ (fun k _=>hBI k N)]
    apply integral_mono (integrable_finset_sum _ (fun k _=>hBI k N)) hGprod
    intro x
    calc
      _≤∑k∈Finset.range (N+1),|B k x| * |f N x|:=Finset.sum_le_sum (fun k _=>by rw [←abs_mul];exact le_abs_self _)
      _=(∑k∈Finset.range (N+1),D k x) * |f N x|:=by unfold B D;simp_rw [powerPayCoeff_abs _ hp];rw [Finset.sum_mul]
      _=_:=by rw [show (∑k∈Finset.range (N+1),D k x)=G x^(p-1) from runningPowerIncrement_sum _ _ _]
  let K:ℝ:=(2*c)^p
  have hK:0≤K:=Real.rpow_nonneg (by positivity) _
  have h3:c*(∫x,G x^(p-1) * |f N x| ∂μ)≤(1/2:ℝ)*(∫x,G x^p ∂μ)+(K/2)*(∫x,|f N x|^p ∂μ):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add (hGp.const_mul _) (hFp.const_mul _)]
    apply integral_mono (hGprod.const_mul c) ((hGp.const_mul _).add (hFp.const_mul _))
    intro x
    change c*(G x^(p-1) * |f N x|)≤(1/2:ℝ)*G x^p+(K/2) * |f N x|^p
    exact (real_doob_young hp (hG0 x) (abs_nonneg _)).trans_eq (by unfold K;ring)
  have h4:(∫x,G x^p ∂μ)≤K*(∫x,|f N x|^p ∂μ):=by nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hc.le,h3]
  rw [←ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _),
    ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),←ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h4
end
end R324
