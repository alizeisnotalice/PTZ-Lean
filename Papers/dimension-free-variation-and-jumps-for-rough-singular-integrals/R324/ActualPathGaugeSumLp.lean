import R324.ActualLongPowerBudget
import R324.ActualFiniteWeightedSumJumpLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}{X:Type*}[MeasurableSpace X]
def pathNorm (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ≥0∞:=
  (longGaugeSq kind q lam a)^(1/2:ℝ)
lemma longGaugePow_eq_pathNorm (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q){p:ℝ}(hp:0<p):
    ENNReal.ofReal ((longGauge kind q lam a)^p)=(pathNorm kind q lam a)^p:=by
  rw [longGauge_moment _ _ _ _ hq hp,pathNorm,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
lemma pathNorm_max (q lam:ℝ)(a:Time N→ℂ):pathNorm 0 q lam a=finiteMaxPower a 1:=by
  unfold pathNorm longGaugeSq
  simp only [if_pos rfl]
  exact finiteMaxSq_rpow_eq a (by norm_num:0<(1:ℝ))
lemma pathNorm_var (q lam:ℝ)(a:Time N→ℂ)(hq:2<q):pathNorm 1 q lam a=finiteVariation a q:=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (1:Fin 3)≠0),if_pos rfl,←ENNReal.rpow_mul,show 2/q*(1/2:ℝ)=1/q by ring]
  rfl
lemma pathNorm_jump (q lam:ℝ)(a:Time N→ℂ):pathNorm 2 q lam a=(ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞))^(1/2:ℝ):=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (2:Fin 3)≠0),if_neg (by decide: (2:Fin 3)≠1)]
lemma pathNorm_measurable (kind:Fin 3)(q lam:ℝ)(a:X→Time N→ℂ)(hm:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>pathNorm kind q lam (a x)):=by
  unfold pathNorm longGaugeSq
  apply Measurable.pow_const
  split_ifs
  · exact finiteMaxSq_measurable _ hm
  · exact (finiteVariationPower_measurable _ hm _).pow_const _
  · exact measurable_const.mul (jumpCount_ennreal_measurable _ hm _)
lemma finiteMaxPower_one_sum_le {ι:Type*}[Fintype ι](a:ι→Time N→ℂ):
    finiteMaxPower (fun i=>∑j,a j i) 1≤∑j,finiteMaxPower (a j) 1:=by
  apply finiteMaxPower_le
  intro i
  rw [Real.rpow_one]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  exact Finset.sum_le_sum (fun j _=>by simpa [Real.rpow_one] using finiteMaxPower_ge (a j) 1 i)
lemma pathNorm_sum_le {ι:Type*}[Fintype ι](kind:Fin 3)(hk:kind≠2)(q lam:ℝ)(hq:2<q)(a:ι→Time N→ℂ):
    pathNorm kind q lam (fun i=>∑j,a j i)≤∑j,pathNorm kind q lam (a j):=by
  fin_cases kind
  · change pathNorm 0 q lam (fun i=>∑j,a j i)≤∑j,pathNorm 0 q lam (a j)
    simp_rw [pathNorm_max]
    exact finiteMaxPower_one_sum_le a
  · change pathNorm 1 q lam (fun i=>∑j,a j i)≤∑j,pathNorm 1 q lam (a j)
    simp_rw [pathNorm_var _ _ _ hq]
    exact finiteVariation_sum_le a (by linarith)
  · exact (hk rfl).elim
def pathSumLoss (kind:Fin 3)(p:ℝ):ℝ≥0∞:=if kind=2 then jumpSumC p else 1
lemma pathSumLoss_finite (kind:Fin 3){p:ℝ}(hp:1<p):pathSumLoss kind p≠⊤:=by
  unfold pathSumLoss
  split_ifs
  · exact jumpSumC_finite hp
  · norm_num
lemma pathSumReceiver_positive (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι](a:ι→X→Time N→ℂ)(ha:∀j i,Measurable (fun x=>a j x i))
    (kind:Fin 3)(w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam)
    (hBudget:∀j u,0<u→(∫⁻x,(pathNorm kind q u (a j x))^p ∂μ)≤ENNReal.ofReal ((w j)^p)):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤pathSumLoss kind p*ENNReal.ofReal (H^p):=by
  by_cases hk:kind=2
  · subst kind
    have hJ:=actual_finite_weighted_sum_jump_Lp μ a ha w hw hH hSum hp hlam
      (fun j u hu=>by simpa only [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring] using hBudget j u hu)
    simpa only [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,pathSumLoss,if_pos rfl] using hJ
  · let F:=fun j x=>pathNorm kind q lam (a j x)
    have hmF:∀j,Measurable (F j):=fun j=>pathNorm_measurable _ _ _ _ (ha j)
    have hMo:=positiveMoment_finset_sum μ (by linarith:0<p) Finset.univ F hmF
    simp only [positiveMoment,if_pos hp.le] at hMo
    have hBd:∀j,(∫⁻x,(F j x)^p ∂μ)^(1/p)≤ENNReal.ofReal (w j):=by
      intro j
      have h:=ENNReal.rpow_le_rpow (hBudget j lam hlam) (by positivity:0≤1/p)
      rw [←ENNReal.ofReal_rpow_of_nonneg (hw j).le (by linarith),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at h
      exact h
    have hC:=hMo.trans (Finset.sum_le_sum (fun j _=>hBd j))
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum] at hC
    have hR:=ENNReal.rpow_le_rpow hC (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hH.le (by linarith)] at hR
    rw [pathSumLoss,if_neg hk,one_mul]
    exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (pathNorm_sum_le kind hk q lam hq (fun j=>a j x)) (by linarith:0≤p))).trans hR
theorem actual_pathSumReceiver_Lp (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι](a:ι→X→Time N→ℂ)(ha:∀j i,Measurable (fun x=>a j x i))
    (kind:Fin 3)(c:ι→ℝ≥0∞)(hc:∀j,c j≠⊤)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam)
    (hBudget:∀j u,0<u→(∫⁻x,(pathNorm kind q u (a j x))^p ∂μ)≤(c j)^p):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤pathSumLoss kind p*(∑j,c j)^p:=by
  by_cases hi:Nonempty ι
  · letI:=hi
    let e:=fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))
    let w:=fun n j=>(c j+e n).toReal
    have he:∀n,e n≠⊤:=fun _=>ENNReal.ofReal_ne_top
    have hwe:∀n j,ENNReal.ofReal (w n j)=c j+e n:=fun n j=>ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hc j,he n⟩)
    have hw:∀n j,0<w n j:=fun n j=>ENNReal.toReal_pos
      (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<(1:ℝ)/((n:ℝ)+1) by positivity)).trans_le le_add_self))
      (ENNReal.add_ne_top.mpr ⟨hc j,he n⟩)
    have hH:∀n,0<∑j,w n j:=fun n=>Finset.sum_pos (fun j _=>hw n j) Finset.univ_nonempty
    have hBound:∀n,(∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤
        pathSumLoss kind p*(∑j,(c j+e n))^p:=by
      intro n
      have h:=pathSumReceiver_positive μ a ha kind (w n) (hw n) (hH n) rfl hp hq hlam
        (fun j u hu=>(hBudget j u hu).trans (by
          rw [←ENNReal.ofReal_rpow_of_nonneg (hw n j).le (by linarith),hwe];exact ENNReal.rpow_le_rpow le_self_add (by linarith)))
      rw [←ENNReal.ofReal_rpow_of_nonneg (hH n).le (by linarith),ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw n j).le)] at h
      simpa only [hwe] using h
    have heLim:Tendsto e atTop (𝓝 0):=by
      simpa [e] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hLim:Tendsto (fun n=>∑j,(c j+e n)) atTop (𝓝 (∑j,c j)):=by
      apply tendsto_finset_sum
      intro j _
      simpa only [add_zero] using (tendsto_const_nhds (x:=c j)).add heLim 
    exact ge_of_tendsto (ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp hLim)
      (Or.inr (pathSumLoss_finite kind hp))) (Eventually.of_forall hBound)
  · haveI:IsEmpty ι:=not_nonempty_iff.mp hi
    simp only [Finset.sum_empty,Finset.univ_eq_empty]
    have hZ:pathNorm kind q lam (fun _:Time N=>(0:ℂ))=0:=by
      unfold pathNorm longGaugeSq
      split_ifs
      · simp [finiteMaxSq,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
      · have hz:finiteVariationPower (fun _:Time N=>(0:ℂ)) q=0:=by
          unfold finiteVariationPower
          apply (Finset.sup_eq_bot_iff _ _).mpr
          intro S hS
          simp [Real.zero_rpow (by linarith:q≠0)]
        rw [hz,ENNReal.zero_rpow_of_pos (by positivity:0<2/q),ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
      · have hz:finiteJumpCount (fun _:Time N=>(0:ℂ)) lam=0:=by
          unfold finiteJumpCount
          apply (Finset.sup_eq_bot_iff _ _).mpr
          intro S hS
          have hF:FiniteJumpFamily (fun _:Time N=>(0:ℂ)) lam S:=(Finset.mem_filter.mp hS).2
          have he:S=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have hh:=hF.2 i hi;simp at hh;linarith)
          simp [he]
        simp [hz,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
    simp [hZ,ENNReal.zero_rpow_of_pos (by linarith:0<p)]
end
end R324
