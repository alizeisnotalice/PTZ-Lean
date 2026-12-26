import R363.ActualPrimitiveCalc
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2800000

lemma Primitive.congr_fun {f g a:ℝ→ℝ} (h:Primitive f a) (he:f=g):Primitive g a:=he ▸ h

lemma Primitive.nonnegative_rate_mono {f a:ℝ→ℝ} (h:Primitive f a) (ha:∀ x,0≤a x):Monotone f:=by
  intro x y hxy
  have H:=intervalIntegral.integral_nonneg (μ:=volume) hxy (fun t _=>ha t)
  rw [h.increment] at H
  exact sub_nonneg.mp H

lemma Primitive.integral_primitive {a:ℝ→ℝ} (ha:Measurable a)
    (hi:∀ u v,IntervalIntegrable a volume u v):
    Primitive (fun x=>∫ t in (0:ℝ)..x,a t) a:=by
  refine ⟨ha,hi,?_⟩
  intro u v
  have H:=intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)
  linarith

lemma Primitive.positive_part_rate {f a:ℝ→ℝ} (h:Primitive f a):
    ∀ u v,IntervalIntegrable (fun t=>max (a t) 0) volume u v:=by
  intro u v
  have hM:Measurable (fun x=>max (a x) 0):=h.meas.max measurable_const
  have hN (x:ℝ):‖max (a x) 0‖≤‖a x‖:=by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact ⟨(h.integrable u v).1.norm.mono' hM.aestronglyMeasurable (Eventually.of_forall hN),(h.integrable u v).2.norm.mono' hM.aestronglyMeasurable (Eventually.of_forall hN)⟩

lemma Primitive.square_mono {f a:ℝ→ℝ} (h:Primitive f a) (hm:Monotone f) (ha:∀ x,0≤a x):
    Primitive (fun x=>f x^2) (fun x=>2*f x*a x):=by
  have hP:Primitive (fun x:ℝ=>x^2) (fun x=>2*x):=
    Primitive.of_cont_deriv (by fun_prop) (fun x=>by convert (hasDerivAt_pow 2 x) using 1;ring)
  have H:=h.comp_mono hm ha hP
  apply H.congr_rate ((measurable_const.mul h.continuous.measurable).mul h.meas)
  exact Eventually.of_forall fun x=>by ring

/-- Product and chain rules for arbitrary real absolutely continuous
primitives. The square identity reduces arbitrary signed primitives
to differences of nondecreasing primitives, so the previous monotone
substitution proof suffices; no a.e. FTC oracle is assumed. -/
lemma Primitive.square {f a:ℝ→ℝ} (h:Primitive f a):
    Primitive (fun x=>f x^2) (fun x=>2*f x*a x):=by
  let p:=fun x:ℝ=>max (a x) 0
  let n:=fun x:ℝ=>max (-a x) 0
  let P:=fun x:ℝ=>f 0+∫ t in (0:ℝ)..x,p t
  let N:=fun x:ℝ=>∫ t in (0:ℝ)..x,n t
  have hp:Primitive P p:=(Primitive.const (f 0)).add (Primitive.integral_primitive (h.meas.max measurable_const) h.positive_part_rate) |>.congr_rate
      (h.meas.max measurable_const) (Eventually.of_forall fun x=>by simp [p])
  have hn:Primitive N n:=Primitive.integral_primitive (h.meas.neg.max measurable_const) h.neg.positive_part_rate
  have hF (x:ℝ):P x-N x=f x:=by
    unfold P N
    rw [add_sub_assoc,←intervalIntegral.integral_sub (hp.integrable _ _) (hn.integrable _ _)]
    have he (x:ℝ):p x-n x=a x:=by
      unfold p n
      rcases le_total 0 (a x) with hh|hh
      · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
      · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)];ring
    simp_rw [he,h.increment];ring
  have hA (x:ℝ):p x-n x=a x:=by
    unfold p n
    rcases le_total 0 (a x) with hh|hh
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)];ring
  have hp0:∀ x,0≤p x:=fun _=>le_max_right _ _
  have hn0:∀ x,0≤n x:=fun _=>le_max_right _ _
  have hpS:=hp.square_mono (hp.nonnegative_rate_mono hp0) hp0
  have hnS:=hn.square_mono (hn.nonnegative_rate_mono hn0) hn0
  have hPN:=hp.add hn
  have hPN0:∀ x,0≤p x+n x:=fun x=>add_nonneg (hp0 x) (hn0 x)
  have hPS:=hPN.square_mono (hPN.nonnegative_rate_mono hPN0) hPN0
  have H:=(hpS.const_mul 2).add ((hnS.const_mul 2).add hPS.neg)
  have he:(fun x=>2*P x^2+(2*N x^2+ -(P x+N x)^2))=(fun x=>f x^2):=by
    funext x;rw [←hF x];ring
  refine (H.congr_fun he).congr_rate ((measurable_const.mul h.continuous.measurable).mul h.meas) (Eventually.of_forall fun x=>?_ )
  dsimp only
  rw [←hF x,←hA x]
  ring

lemma Primitive.mul {f a g b:ℝ→ℝ} (hf:Primitive f a) (hg:Primitive g b):
    Primitive (fun x=>f x*g x) (fun x=>a x*g x+f x*b x):=by
  have H:=((hf.add hg).square.add (hf.square.neg.add hg.square.neg)).const_mul (1/2)
  have he:(fun x=>(1/2:ℝ)*((f x+g x)^2+(-(f x)^2+ -(g x)^2)))=(fun x=>f x*g x):=by
    funext x;ring
  refine (H.congr_fun he).congr_rate ((hf.meas.mul hg.continuous.measurable).add (hf.continuous.measurable.mul hg.meas)) (Eventually.of_forall fun x=>?_ )
  ring

lemma Primitive.finset_prod {I:Type*} [DecidableEq I] (s:Finset I) (f a:I→ℝ→ℝ) (h:∀ i∈s,Primitive (f i) (a i)):
    Primitive (fun x=>∏ i∈s,f i x)
      (fun x=>∑ i∈s,a i x*∏ j∈s.erase i,f j x):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Primitive.const 1
  | @insert i s hi ih =>
    have hS:=ih (fun j hj=>h j (mem_insert_of_mem hj))
    have hI:=h i (mem_insert_self i s)
    have H:=hI.mul hS
    have hM:Measurable (fun x:ℝ=>∑ j∈insert i s,a j x*∏ k∈(insert i s).erase j,f k x):=
      Finset.measurable_sum _ (fun j hj=>(h j hj).meas.mul (Finset.measurable_prod _ (fun k hk=>(h k (mem_of_mem_erase hk)).continuous.measurable)))
    refine (H.congr_fun (by funext x;rw [prod_insert hi])).congr_rate hM (Eventually.of_forall fun x=>?_ )
    change a i x*(∏ j∈s,f j x)+f i x*(∑ j∈s,a j x*∏ k∈s.erase j,f k x)=
      ∑ j∈insert i s,a j x*∏ k∈(insert i s).erase j,f k x
    rw [sum_insert hi,erase_insert hi,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hEq:(insert i s).erase j=insert i (s.erase j):=by
      rw [Finset.erase_insert_of_ne (by intro h;subst j;exact hi hj)]
    rw [hEq,prod_insert (not_mem_mono (erase_subset j s) hi)]
    ring

end
end R363
