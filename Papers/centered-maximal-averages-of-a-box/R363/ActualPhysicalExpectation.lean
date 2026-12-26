import R363.ActualExpExpectation
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma productLoss_measurable {d:ℕ} (C:BoxChain d) (l:ℝ):Measurable (productLoss C l):=
  measurable_pi_lambda _ (fun i=> (coordLoss_measurable (C.s i) (C.r i l)).comp (measurable_pi_apply i))

lemma actual_expectation {d:ℕ} (C:BoxChain d) (l:ℝ) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ x,‖g x‖≤M):
    (∫ x,g (negLogAvg C l x) ∂physicalMeasure C l)=
      ∑ J:Finset (Fin d),piWeight (fun i=>pFun (C.s i) (C.r i l)) J*expExpectation J g (tSum C l):=by
  let P:=physicalMeasure C l
  let p:=fun i:Fin d=>pFun (C.s i) (C.r i l)
  let F:(Fin d→ℝ)→ℝ:=fun y=>g (tSum C l+∑ i,y i)
  have hMf:Measurable F:=(hg.comp (continuous_const.add (continuous_finset_sum _ (fun i _=>continuous_apply i)))).measurable
  have he:(∫ x,g (negLogAvg C l x) ∂P)=∫ x,F (productLoss C l x) ∂P:=by
    apply integral_congr_ae
    filter_upwards [physicalMeasure_avg_positive C l] with x hx
    rw [loss_sum_eq_negLogAvg C l x hx]
  have hMap:Measure.map (productLoss C l) P=Measure.pi (fun i=>mixtureMeasure (p i)):=actual_product_loss_law C l
  rw [he,←integral_map (productLoss_measurable C l).aemeasurable hMf.aestronglyMeasurable,hMap,
    integral_mixture_expand p (fun i=>(pFun_pos (C.hs_pos i) (C.hr_pos i l)).le) (fun i=>pFun_le_one (C.hs_pos i)) F hMf ((norm_nonneg _).trans (hM 0)) (fun _=>hM _)]
  rfl

lemma expMeasure_positive:∀ᵐ x ∂expMeasure,0<x:=by
  unfold expMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma independentExp_coord_positive {d:ℕ} (i:Fin d):
    ∀ᵐ y ∂independentExp d,0<y i:=by
  letI:=expMeasure_prob
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _:Fin d=>expMeasure) (i:=i)).eventually expMeasure_positive

lemma actual_indicator_expectation {d:ℕ} (C:BoxChain d) (l:ℝ) (i:Fin d) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ x,‖g x‖≤M):
    (∫ x,BFun (C.s i) (C.r i l) (x i)*g (negLogAvg C l x) ∂physicalMeasure C l)=
      ∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),
        piWeight (fun j=>pFun (C.s j) (C.r j l)) J*expExpectation J g (tSum C l):=by
  let P:=physicalMeasure C l
  let p:=fun i:Fin d=>pFun (C.s i) (C.r i l)
  let F:(Fin d→ℝ)→ℝ:=fun y=>(if 0<y i then 1 else 0)*g (tSum C l+∑ j,y j)
  have hFi:Measurable (fun y:Fin d→ℝ=>if 0<y i then (1:ℝ) else 0):=
    measurable_const.piecewise (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const
  have hMf:Measurable F:=hFi.mul ((hg.comp (continuous_const.add (continuous_finset_sum _ (fun j _=>continuous_apply j)))).measurable)
  have hFb (y:Fin d→ℝ):|F y|≤M:=by
    unfold F
    split_ifs
    · simpa using hM (tSum C l+∑ j,y j)
    · simpa using (norm_nonneg (g 0)).trans (hM 0)
  have he:(∫ x,BFun (C.s i) (C.r i l) (x i)*g (negLogAvg C l x) ∂P)=∫ x,F (productLoss C l x) ∂P:=by
    apply integral_congr_ae
    filter_upwards [physicalMeasure_avg_positive C l] with x hx
    rw [loss_sum_eq_negLogAvg C l x hx,BFun_eq_loss_indicator (C.hs_pos i) (C.hr_pos i l)]
    rfl
  have hMap:Measure.map (productLoss C l) P=Measure.pi (fun i=>mixtureMeasure (p i)):=actual_product_loss_law C l
  rw [he,←integral_map (productLoss_measurable C l).aemeasurable hMf.aestronglyMeasurable,hMap,
    integral_mixture_expand p (fun i=>(pFun_pos (C.hs_pos i) (C.hr_pos i l)).le) (fun i=>pFun_le_one (C.hs_pos i)) F hMf ((norm_nonneg _).trans (hM 0)) hFb,
    sum_filter]
  apply sum_congr rfl
  intro J _
  by_cases hi:i∈J
  · rw [if_pos hi]
    congr 1
    apply integral_congr_ae
    filter_upwards [independentExp_coord_positive i] with y hy
    simp [F,maskLoss,hi,hy,maskedSum]
  · rw [if_neg hi]
    have hz:(∫ y,F (maskLoss J y) ∂independentExp d)=0:=by
      have he:(fun y=>F (maskLoss J y))=(fun _=>(0:ℝ)):=by funext y;simp [F,maskLoss,hi]
      rw [he];simp
    rw [hz,mul_zero]

end
end R363
