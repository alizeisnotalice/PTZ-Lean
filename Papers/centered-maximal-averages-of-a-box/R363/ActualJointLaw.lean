import R363.ActualPaper
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

/-- The joint loss and all slope indicators under the physical measure,
not merely separate coordinate marginals. Every bounded real Borel test
is allowed. The finite subset weights are the independent Bernoulli
probabilities and the Exp coordinates are a genuinely independent product. -/
theorem actual_joint_loss_slope_law {d:ℕ} (C:ActualBoxChain d) (l:ℝ)
    (g:ℝ×(Fin d→ℝ)→ℝ) (hg:Measurable g) {K:ℝ} (hK:0≤K) (hb:∀ x,|g x|≤K):
    (∫ x,g (negLogAvg C.toChain l x,fun i=>BFun (C.s i) (C.r i l) (x i)) ∂physicalMeasure C.toChain l)=
      ∑ J:Finset (Fin d),piWeight (mixP C l) J*
        (∫ y,g (tSum C.toChain l+maskedSum J y,fun i=>if i∈J then 1 else 0) ∂independentExp d):=by
  let B:=C.toChain
  let P:=physicalMeasure B l
  let F:(Fin d→ℝ)→ℝ:=fun y=>g (tSum B l+∑ i,y i,fun i=>if 0<y i then 1 else 0)
  have hM:Measurable F:=hg.comp ((measurable_const.add (Finset.measurable_sum _ (fun i _=>measurable_pi_apply i))).prodMk
    (measurable_pi_lambda _ (fun i=>measurable_const.piecewise (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const)))
  have he:(∫ x,g (negLogAvg B l x,fun i=>BFun (C.s i) (C.r i l) (x i)) ∂P)=∫ x,F (productLoss B l x) ∂P:=by
    apply integral_congr_ae
    filter_upwards [physicalMeasure_avg_positive B l] with x hx
    unfold F
    rw [loss_sum_eq_negLogAvg B l x hx]
    congr 2
    funext i
    exact BFun_eq_loss_indicator (C.hs_pos i) (C.hr_pos i l) (x i)
  have hMap:=actual_product_loss_law B l
  change (∫ x,g (negLogAvg B l x,fun i=>BFun (C.s i) (C.r i l) (x i)) ∂P)=_
  rw [he,←integral_map (productLoss_measurable B l).aemeasurable hM.aestronglyMeasurable,hMap,
    integral_mixture_expand _ (fun i=>(pFun_pos (B.hs_pos i) (B.hr_pos i l)).le) (fun i=>pFun_le_one (B.hs_pos i)) F hM hK (fun _=>hb _)]
  apply sum_congr rfl
  intro J _
  congr 1
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr (fun i:Fin d=>independentExp_coord_positive i)] with y hy
  unfold F maskedSum
  congr 2
  funext i
  by_cases hi:i∈J <;> simp [maskLoss,hi,hy i]

lemma actual_rational_sup {d:ℕ} (C:ActualBoxChain d) (x:Fin d→ℝ):
    actualMaximal C x=⨆ q:ℚ,actualAverage C (q:ℝ) x:=by
  let f:ℝ→ℝ:=fun l=>avgFun C.toChain l x
  have hF:Continuous f:=avgFun_time_continuous C.toChain x
  have hB:BddAbove (range f):=avgFun_bddAbove C.toChain x
  have hQ:BddAbove (range fun q:ℚ=>f (q:ℝ)):=hB.mono (by rintro _ ⟨q,rfl⟩;exact ⟨(q:ℝ),rfl⟩)
  simp_rw [actualMaximal_eq,actualAverage_eq]
  change (⨆ l:ℝ,f l)=⨆ q:ℚ,f (q:ℝ)
  apply le_antisymm
  · apply ciSup_le
    intro l
    by_contra! h
    have hOpen:IsOpen {t:ℝ|(⨆ q:ℚ,f (q:ℝ))<f t}:=isOpen_lt continuous_const hF
    have hNE:{t:ℝ|(⨆ q:ℚ,f (q:ℝ))<f t}.Nonempty:=⟨l,h⟩
    obtain ⟨_,hq,⟨q,rfl⟩⟩:=Rat.denseRange_cast.inter_open_nonempty _ hOpen hNE
    exact not_lt.mpr (le_ciSup hQ q) hq
  · apply ciSup_le
    intro q
    exact le_ciSup hB (q:ℝ)

end
end R363
