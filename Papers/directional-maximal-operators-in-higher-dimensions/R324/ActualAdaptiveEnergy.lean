import R324.ActualAdaptiveGreedy
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveHeld_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>adaptiveHeld (fun j=>f j x) c k):=by
  induction k with
  | zero=>exact hm 0
  | succ k ih=>
    simp_rw [adaptiveHeld]
    exact Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm (k+1))) ((hm (k+1)).sub ih).abs) (hm (k+1)) ih
lemma adaptivePending_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>adaptivePending (fun j=>f j x) c k):=(hm k).sub (adaptiveHeld_measurable hm c k)
lemma adaptiveHeld_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    adaptiveHeld a c k=adaptiveHeld b c k:=by
  induction k with
  | zero=>exact h 0 le_rfl
  | succ k ih=>
    rw [adaptiveHeld,adaptiveHeld,h (k+1) le_rfl,runningAbsMax_prefix_congr _ h,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
lemma adaptivePending_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    adaptivePending a c k=adaptivePending b c k:=by
  unfold adaptivePending
  rw [h k le_rfl,adaptiveHeld_prefix_congr c k h]

theorem actual_cross_zero_adaptive_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤M)(hc:0≤c)(N:ℕ)
    (hCross:∀k,(∫x,adaptivePending (fun i=>f i x) c k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>adaptiveTotalEnergy (fun i=>f i x) c N) μ ∧
      (∫x,adaptiveTotalEnergy (fun i=>f i x) c N ∂μ)≤∫x,(f N x)^2 ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>adaptiveTotalEnergy (fun i=>f i x) c k
  let b:ℕ→X→ℝ:=fun k x=>adaptivePending (fun i=>f i x) c k
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  have hd:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hdb:∀k x,|d k x|≤2*M:=by
    intro k x
    exact (abs_sub _ _).trans (by linarith [hM (k+1) x,hM k x])
  have hb:∀k,Measurable (b k):=fun k=>adaptivePending_measurable hm c k
  have hbB:∀k x,|b k x|≤c*M:=fun k x=>(adaptivePending_bound _ hc _).trans
    (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>hM j x) _) hc)
  have hbbI:∀k,Integrable (fun x=>b k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul (hb k).aestronglyMeasurable
      ⟨c*M,fun x=>by simpa only [Real.norm_eq_abs] using hbB k x⟩)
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
    | zero=>simpa [e,adaptiveTotalEnergy_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from adaptiveTotalEnergy_step _ _ _]
        ring
      rw [he]
      exact (ih.add (hd2 k)).add ((hbbI k).const_mul 2)
  have hE:∀k,(∫x,e k x ∂μ)≤∫x,(f k x)^2 ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>adaptiveTotalEnergy_zero _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>sq_nonneg _
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from adaptiveTotalEnergy_step _ _ _]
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

end
end R324
