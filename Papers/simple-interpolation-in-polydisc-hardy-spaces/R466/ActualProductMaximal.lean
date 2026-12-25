import R466.ActualPolydiscPacking
namespace R466
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u v

variable {X:Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι:Type v} [Countable ι]

theorem parametricBallMax_measurable (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ)
    {Y:Type u} [MeasurableSpace Y] (f:Y×X→ℝ≥0∞) (hf:Measurable f):
    Measurable (fun z:Y×X=>countableBallMax μ c r (fun t=>f (z.1,t)) z.2) := by
  unfold countableBallMax
  apply Measurable.iSup
  intro i
  have hA:Measurable (fun y:Y=>ballAverage μ (c i) (r i) (fun t=>f (y,t))):=
    (hf.lintegral_prod_right' (ν:=μ.restrict (closedBall (c i) (r i)))).div_const _
  have H: (fun z:Y×X=>(closedBall (c i) (r i)).indicator
      (fun _=>ballAverage μ (c i) (r i) (fun t=>f (z.1,t))) z.2)=
      (Prod.snd ⁻¹' closedBall (c i) (r i)).indicator
        (fun z:Y×X=>ballAverage μ (c i) (r i) (fun t=>f (z.1,t))) :=by
    funext z
    rfl
  rw [H]
  exact (hA.comp measurable_fst).indicator (measurable_snd measurableSet_closedBall)

/-- The actual iterated one-variable countable ball maximal operator on a finite product. -/
def productBallMax (μ:Measure X) (c:ι→X) (r:ι→ℝ) :
    (d:ℕ)→((Fin d→X)→ℝ≥0∞)→(Fin d→X)→ℝ≥0∞
  | 0,f,x=>f x
  | d+1,f,x=>countableBallMax μ c r
      (fun t=>productBallMax μ c r d (fun y=>f (Fin.cons t y)) (Fin.tail x)) (x 0)

theorem measurable_cons {n:ℕ}:Measurable (fun z:X×(Fin n→X)=>Fin.cons (α:=fun _:Fin (n+1)=>X) z.1 z.2):=by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero=>exact measurable_fst
  | succ j=>exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_tail {n:ℕ}:Measurable (Fin.tail:(Fin (n+1)→X)→(Fin n→X)):=
  measurable_pi_lambda _ (fun i=>measurable_pi_apply i.succ)

theorem productBallMax_measurable_param (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ):
    ∀ (d:ℕ) (Y:Type u) [MeasurableSpace Y] (f:Y×(Fin d→X)→ℝ≥0∞), Measurable f→
      Measurable (fun z:Y×(Fin d→X)=>productBallMax μ c r d (fun x=>f (z.1,x)) z.2) := by
  intro d
  induction d with
  | zero=>
    intro Y iY f hf
    simpa [productBallMax] using hf
  | succ n ih=>
    intro Y iY f hf
    let f1:(Y×X)×(Fin n→X)→ℝ≥0∞:=fun z=>f (z.1.1,Fin.cons z.1.2 z.2)
    have hf1:Measurable f1:=hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_cons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hM:=ih (Y×X) f1 hf1
    let g:(Y×(Fin n→X))×X→ℝ≥0∞:=fun z=>
      productBallMax μ c r n (fun y=>f (z.1.1,Fin.cons z.2 y)) z.1.2
    have hg:Measurable g:=hM.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
    have hMg:=parametricBallMax_measurable μ c r g hg
    have H:Measurable (fun z:Y×(Fin (n+1)→X)=>
      (((z.1,Fin.tail z.2),z.2 0): (Y×(Fin n→X))×X)):=
      (measurable_fst.prodMk (measurable_tail.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    exact hMg.comp H

theorem productBallMax_measurable (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f):
    Measurable (productBallMax μ c r d f) := by
  let F:PUnit.{u+1}×(Fin d→X)→ℝ≥0∞:=fun z=>f z.2
  have hF:Measurable F:=hf.comp measurable_snd
  exact (productBallMax_measurable_param μ c r d _ F hF).comp (measurable_prodMk_left (x:=PUnit.unit))

theorem productBallMax_bound (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (K:ℝ≥0∞) (hf:∀ x,f x≤K):
    ∀ x,productBallMax μ c r d f x≤K := by
  induction d with
  | zero=>simpa [productBallMax] using hf
  | succ n ih=>
    intro x
    rw [productBallMax]
    exact countableBallMax_bound μ c r hμ0 hμt _ K
      (fun t=>ih (fun y=>f (Fin.cons t y)) (fun y=>hf _) (Fin.tail x)) (x 0)

theorem lintegral_product_split {n:ℕ} (μs:Fin (n+1)→Measure X) [∀ i,SigmaFinite (μs i)]
    (f:(Fin (n+1)→X)→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x,f x ∂Measure.pi μs) =
      ∫⁻ a, (∫⁻ y:Fin n→X,f (Fin.cons a y) ∂Measure.pi (fun i=>μs i.succ)) ∂μs 0 := by
  have H:=((measurePreserving_piFinSuccAbove μs 0).symm).lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) 0).symm.measurableEmbedding f
  rw [←H]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
  exact lintegral_prod _ (hf.comp measurable_cons).aemeasurable

theorem lintegral_product_split_reverse {n:ℕ} (μ:Measure X) [SigmaFinite μ]
    (f:(Fin (n+1)→X)→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x,f x ∂Measure.pi (fun _=>μ)) =
      ∫⁻ y:Fin n→X,(∫⁻ a,f (Fin.cons a y) ∂μ) ∂Measure.pi (fun _=>μ):=by
  rw [lintegral_product_split (fun _=>μ) f hf]
  exact lintegral_lintegral_swap (hf.comp measurable_cons).aemeasurable

/-- True all-dimensional strong bound for the iterated product maximal of bounded functions. -/
theorem productBallMax_strong_bounded (μ:Measure X) [SigmaFinite μ] (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    {p:ℝ} (hp:1<p) (d:ℕ)
    (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f) (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K):
    (∫⁻ x,(productBallMax μ c r d f x)^p ∂Measure.pi (fun _=>μ)) ≤
      (ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)/ENNReal.ofReal (p-1))^d*
        (∫⁻ x,(f x)^p ∂Measure.pi (fun _=>μ)):=by
  let A:=ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)/ENNReal.ofReal (p-1)
  induction d with
  | zero=>simp [productBallMax]
  | succ n ih=>
    change _≤A^(n+1)*_
    let g:(Fin (n+1)→X)→ℝ≥0∞:=fun x=>productBallMax μ c r n
      (fun y=>f (Fin.cons (x 0) y)) (Fin.tail x)
    have hg:Measurable g:=by
      have H:=productBallMax_measurable_param μ c r n X (fun z=>f (Fin.cons z.1 z.2)) (hf.comp measurable_cons)
      exact H.comp (((measurable_pi_apply 0).prodMk measurable_tail))
    have hgK:∀ x,g x≤K:=fun x=>productBallMax_bound μ c r hμ0 hμt n _ _ (fun y=>hfK _) _
    have hm:=productBallMax_measurable μ c r (n+1) f hf
    have hsplit:=lintegral_product_split_reverse μ (fun x=>(productBallMax μ c r (n+1) f x)^p) (hm.pow_const _)
    rw [hsplit]
    have hOne:∀ y:Fin n→X,
      (∫⁻ t,(productBallMax μ c r (n+1) f (Fin.cons t y))^p ∂μ)≤
      A*(∫⁻ t,(g (Fin.cons t y))^p ∂μ):=by
      intro y
      have hgy:Measurable (fun t=>g (Fin.cons t y)):=hg.comp (measurable_cons.comp measurable_prodMk_right)
      have H:=countableBallMax_strong_bounded μ C hC c r hr hμ0 hμt _ hgy K hK (fun t=>hgK _) hp
      simp only [productBallMax,Fin.cons_zero,Fin.tail_cons] 
      unfold g at H
      simp only [Fin.cons_zero,Fin.tail_cons] at H
      unfold A
      simp only [div_eq_mul_inv] at H ⊢
      exact H.trans_eq (by ac_rfl)
    calc
      _≤∫⁻ y:Fin n→X,A*(∫⁻ t,(g (Fin.cons t y))^p ∂μ) ∂Measure.pi (fun _=>μ):=lintegral_mono hOne
      _=A*(∫⁻ x,g x^p ∂Measure.pi (fun _:Fin (n+1)=>μ)):=by
        rw [lintegral_product_split_reverse μ _ (hg.pow_const p)]
        exact lintegral_const_mul A (((hg.pow_const p).comp measurable_cons).lintegral_prod_left' (μ:=μ))
      _=A*(∫⁻ t,(∫⁻ y:Fin n→X,(g (Fin.cons t y))^p ∂Measure.pi (fun _=>μ)) ∂μ):=by
        rw [lintegral_product_split (fun _=>μ) _ (hg.pow_const p)]
      _≤A*(∫⁻ t,A^n*(∫⁻ y:Fin n→X,(f (Fin.cons t y))^p ∂Measure.pi (fun _=>μ)) ∂μ):=by
        apply mul_le_mul_left'
        apply lintegral_mono
        intro t
        unfold g
        simp only [Fin.cons_zero,Fin.tail_cons]
        exact ih _ (hf.comp (measurable_cons.comp measurable_prodMk_left)) (fun y=>hfK _)
      _=_:=by
        have hFn:Measurable (fun t:X=>(∫⁻ y:Fin n→X,(f (Fin.cons t y))^p ∂Measure.pi (fun _=>μ))):=
          ((hf.pow_const p).comp measurable_cons).lintegral_prod_right'
        rw [lintegral_const_mul (A^n) hFn]
        rw [←lintegral_product_split (fun _=>μ) _ (hf.pow_const p),pow_succ']
        ac_rfl
end
end R466
