import R210.ActualKernelCS
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma translated_real_mem2 {g:Plane→ℝ} (hg:MemLp g 2 volume) (z:Plane):
    MemLp (fun x=>g (x-z)) 2 volume:=by
  simpa [Function.comp_def,sub_eq_add_neg] using hg.comp_measurePreserving (measurePreserving_add_right (volume:Measure Plane) (-z))

lemma actual_positive_pair {p g w:Plane→ℝ} (hp:Integrable p) (hpm:Measurable p)
    (hp0:∀ x,0≤p x) (hpEven:∀ x,p (-x)=p x) (hg:MemLp g 2 volume) (hgm:Measurable g)
    (hg0:∀ x,0≤g x) (hw:MemLp w 2 volume) (hwm:Measurable w) (hw0:∀ x,0≤w x):
    Integrable (fun x=>positiveConv p g x*w x) ∧
      (∫ x,positiveConv p g x*w x)=∫ x,g x*positiveConv p w x:=by
  let Q:Plane×Plane→ℝ:=fun z=>p z.1*g (z.2-z.1)*w z.2
  have hQm:Measurable Q:=((hpm.comp measurable_fst).mul
    (hgm.comp (by fun_prop : Measurable (fun z:Plane×Plane=>z.2-z.1)))).mul (hwm.comp measurable_snd)
  have hQ0:∀ z,0≤Q z:=fun z=>mul_nonneg (mul_nonneg (hp0 _) (hg0 _)) (hw0 _)
  have hQi:Integrable Q (volume.prod volume):=by
    apply (integrable_prod_iff hQm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>by
        have H:Integrable (fun x=>g (x-z)*w x):=(translated_real_mem2 hg z).integrable_mul hw
        change Integrable (fun x=>p z*g (x-z)*w x)
        simpa only [mul_assoc] using H.const_mul (p z)
    · let K:=Real.sqrt (∫ x,g x^2)*Real.sqrt (∫ x,w x^2)
      have hK:0≤K:=by unfold K;positivity
      apply (hp.mul_const K).mono' hQm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with z
      have H0:(∫ x,‖Q (z,x)‖)=p z*(∫ x,g (x-z)*w x):=by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (hQ0 (z,_))]
        change (∫ x,p z*g (x-z)*w x)=_
        simp_rw [mul_assoc,integral_const_mul]
      rw [H0,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp0 _) (integral_nonneg (fun x=>mul_nonneg (hg0 _) (hw0 _))))]
      have H:=weighted_cs_real (translated_real_mem2 hg z) hw (fun x=>hg0 (x-z)) hw0
      rw [integral_sub_right_eq_self (fun x=>g x^2) z] at H
      exact mul_le_mul_of_nonneg_left H (hp0 z)
  have Hleft:∀ x,(∫ z,Q (z,x))=positiveConv p g x*w x:=by
    intro x
    change (∫ z,p z*g (x-z)*w x)=(∫ z,p z*g (x-z))*w x
    rw [integral_mul_const]
  have Hright:∀ z,(∫ x,Q (z,x))=p z*(∫ y,g y*w (y+z)):=by
    intro z
    unfold Q
    simp_rw [mul_assoc,integral_const_mul]
    congr 1
    rw [←integral_add_right_eq_self (fun x:Plane=>g (x-z)*w x) z]
    congr 1;funext y;rw [add_sub_cancel_right]
  refine ⟨hQi.integral_prod_right.congr (Eventually.of_forall Hleft),?_⟩
  calc
    _ =∫ x,∫ z,Q (z,x):=by simp_rw [Hleft]
    _ =∫ z,∫ x,Q (z,x):=(integral_integral_swap hQi).symm
    _ =∫ z,∫ y,p z*g y*w (y+z):=by simp_rw [Hright,mul_assoc,integral_const_mul]
    _ =∫ y,∫ z,p z*g y*w (y+z):=by
      apply integral_integral_swap
      have hPi:Integrable (fun p':Plane×Plane=>p p'.1*g (p'.2-p'.1)*w p'.2) (volume.prod volume):=hQi
      have hM:MeasurePreserving (fun z:Plane×Plane=>(z.1,z.2+z.1)) (volume.prod volume) (volume.prod volume):=by
        simpa [add_comm] using measurePreserving_prod_add_right (volume:Measure Plane) (volume:Measure Plane)
      simpa [Function.comp_def,add_sub_cancel_right] using (hM.integrable_comp hPi.aestronglyMeasurable).mpr hPi
    _ =∫ y,g y*positiveConv p w y:=by
      congr 1
      funext y
      have H:(∫ z,p z*g y*w (y+z))=g y*(∫ z,p z*w (y+z)):=by
        rw [←integral_const_mul]
        congr 1
        funext z;ring
      rw [H,positiveConv,←integral_neg_eq_self (fun z=>p z*w (y+z))]
      congr 2;funext z
      rw [hpEven,sub_eq_add_neg]
end
end R210.Actual
