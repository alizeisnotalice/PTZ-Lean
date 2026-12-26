import R324.ActualMartingaleJumpL2
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma heldValue_measurable (hm:∀k,Measurable (f k))(lam:ℝ)(k:ℕ):
    Measurable (fun x=>heldValue (fun i=>f i x) lam k):=by
  induction k with
  | zero=>exact hm 0
  | succ k ih=>
    simp_rw [heldValue]
    exact Measurable.ite (measurableSet_lt measurable_const ((hm (k+1)).sub ih).abs) (hm (k+1)) ih

lemma pendingValue_measurable (hm:∀k,Measurable (f k))(lam:ℝ)(k:ℕ):
    Measurable (fun x=>pendingValue (fun i=>f i x) lam k):=(hm k).sub (heldValue_measurable hm lam k)

/-- Exact expected greedy energy using only the two actual cross
orthogonalities. This isolates the independent-fiber route from a
conditional-expectation filtration interface. -/
theorem actual_cross_zero_greedy_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤M)(hlam:0<lam)(N:ℕ)
    (hCross:∀k,(∫x,pendingValue (fun i=>f i x) lam k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>totalGreedyEnergy (fun i=>f i x) lam N) μ ∧
      (∫x,totalGreedyEnergy (fun i=>f i x) lam N ∂μ)≤∫x,(f N x)^2 ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>totalGreedyEnergy (fun i=>f i x) lam k
  let b:ℕ→X→ℝ:=fun k x=>pendingValue (fun i=>f i x) lam k
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  have hd:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hdb:∀k x,|d k x|≤2*M:=by
    intro k x
    exact (abs_sub _ _).trans (by linarith [hM (k+1) x,hM k x])
  have hb:∀k,Measurable (b k):=fun k=>pendingValue_measurable hm lam k
  have hbB:∀k x,|b k x|≤lam:=fun k x=>heldValue_error _ hlam.le _
  have hbbI:∀k,Integrable (fun x=>b k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul (hb k).aestronglyMeasurable
      ⟨lam,fun x=>by simpa only [Real.norm_eq_abs] using hbB k x⟩)
  have hfI:∀k,Integrable (fun x=>f k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul (hm k).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM k x⟩)
  have hcross:∀k,(∫x,b k x*d k x ∂μ)=0:=hCross
  have hcrossF:∀k,(∫x,f k x*d k x ∂μ)=0:=hCrossF
  have hd2:∀k,Integrable (fun x=>(d k x)^2) μ:=fun k=>integrable_sq_of_bounded (hd k) (hdb k)
  have hf2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have heI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,totalGreedyEnergy_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      exact (ih.add (hd2 k)).add ((hbbI k).const_mul 2)
  have hE:∀k,(∫x,e k x ∂μ)≤∫x,(f k x)^2 ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>totalGreedyEnergy_zero _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>sq_nonneg _
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      have hIntE:(∫x,e k x+(d k x)^2+2*(b k x*d k x) ∂μ)=
          (∫x,e k x ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((heI k).add (hd2 k)) ((hbbI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (heI k) (hd2 k),integral_const_mul,hcross k,mul_zero,add_zero]
      rw [hIntE]
      have hh:(fun x=>(f (k+1) x)^2)=fun x=>(f k x)^2+(d k x)^2+2*(f k x*d k x):=by
        funext x
        unfold d
        ring
      rw [hh]
      have hIntF:(∫x,(f k x)^2+(d k x)^2+2*(f k x*d k x) ∂μ)=
          (∫x,(f k x)^2 ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((hf2 k).add (hd2 k)) ((hfI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (hf2 k) (hd2 k),integral_const_mul,hcrossF k,mul_zero,add_zero]
      rw [hIntF]
      exact add_le_add_right ih _
  exact ⟨heI N,hE N⟩

theorem actual_cross_zero_finite_jump_L2 (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤M)(hlam:0<lam)(N:ℕ)
    (hCross:∀k,(∫x,pendingValue (fun i=>f i x) lam k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>f i.val x) (2*lam):ℝ≥0∞) ∂μ)
      ≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  let e:X→ℝ:=fun x=>totalGreedyEnergy (fun i=>f i x) lam N
  obtain ⟨hE,heI⟩:=actual_cross_zero_greedy_energy hm hf hM hlam N hCross hCrossF
  have hf2:Integrable (fun x=>(f N x)^2) μ:=integrable_sq_of_bounded (hf N) (hM N)
  let J:X→ℕ:=fun x=>finiteJumpCount (fun i:Time N=>f i.val x) (2*lam)
  have hJM0:Measurable J:=finiteJumpCount_measurable (N:=N) (E:=ℝ)
    (fun x i=>f i.val x) (fun i=>hm i.val) (2*lam)
  have hJMe:Measurable (fun x=>(J x:ℝ≥0∞)):=(measurable_of_countable (fun i:ℕ=>(i:ℝ≥0∞))).comp hJM0
  have hJ:∀x,lam^2*(J x:ℝ)≤e x:=fun x=>finiteJump_totalGreedyEnergy_bound (fun k=>f k x) hlam.le N
  have h1:ENNReal.ofReal (lam^2)*(∫⁻x,(J x:ℝ≥0∞) ∂μ)=∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ:=
    (lintegral_const_mul (μ:=μ) _ hJMe).symm
  have h2:(∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ)≤∫⁻x,ENNReal.ofReal (e x) ∂μ:=by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (lam^2)*((J x:ℕ):ℝ≥0∞)≤ENNReal.ofReal (e x)
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hJ x)
  have h3:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
    have hL:=ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun x=>totalGreedyEnergy_nonneg (fun k=>f k x) lam N)
    have hR:=ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun x=>sq_nonneg (f N x))
    exact hL.symm.trans_le ((ENNReal.ofReal_le_ofReal heI).trans_eq hR)
  exact h1.trans_le (h2.trans h3)
end
end R324
