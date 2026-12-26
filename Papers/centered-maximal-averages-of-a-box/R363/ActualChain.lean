import R363.ActualPrimitiveProduct
import R363.ActualProductLaw
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2800000

lemma Primitive.log_pos {f a:ℝ→ℝ} (hm:Monotone f) (ha:∀ x,0≤a x) (hf:∀ x,0<f x)
    (h:Primitive f a):Primitive (fun x=>Real.log (f x)) (fun x=>a x / f x):=by
  have hSub (u v:ℝ) (huv:u≤v):IntegrableOn (fun x=>a x*(f x)⁻¹) (Ioc u v) ∧
      (∫ x in u..v,a x*(f x)⁻¹)=Real.log (f v)-Real.log (f u):=by
    have hU:IntervalIntegrable (fun x:ℝ=>x⁻¹) volume (f u) (f v):=by
      exact (continuousOn_inv₀.mono (fun x hx=> (lt_of_lt_of_le (hf u) (show x∈Icc (f u) (f v) from by rwa [uIcc_of_le (hm huv)] at hx).1).ne')).intervalIntegrable
    have H:=h.monotone_substitution hm ha measurable_inv huv hU.1
    refine ⟨H.1,H.2.trans ?_⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>Real.hasDerivAt_log (lt_of_lt_of_le (hf u) (show x∈Icc (f u) (f v) from by rwa [uIcc_of_le (hm huv)] at hx).1).ne') hU
  have H:Primitive (fun x=>Real.log (f x)) (fun x=>a x*(f x)⁻¹):=by
    refine ⟨h.meas.mul h.continuous.measurable.inv,?_,?_⟩
    · intro u v
      rcases le_total u v with huv|huv
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (hSub u v huv).1
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (hSub v u huv).1).symm
    · intro u v
      rcases le_total u v with huv|huv
      · exact (hSub u v huv).2
      · rw [intervalIntegral.integral_symm,(hSub v u huv).2];ring
  exact H.congr_rate (h.meas.div h.continuous.measurable) (Eventually.of_forall fun x=>by dsimp only;rw [div_eq_mul_inv])

lemma primitive_max_zero:Primitive (fun x:ℝ=>max 0 x) (fun x=>if 0≤x then 1 else 0):=by
  classical
  let g:ℝ→ℝ:=fun x=>if 0<x then 1 else 0
  have hg:Measurable g:=measurable_const.piecewise measurableSet_Ioi measurable_const
  have hi:∀ u v,IntervalIntegrable g volume u v:=by
    intro u v
    have he:g=(Ioi (0:ℝ)).indicator (fun _=>(1:ℝ)):=rfl
    rw [he]
    exact ⟨(intervalIntegrable_const (c:=(1:ℝ)) (a:=u) (b:=v)).1.indicator measurableSet_Ioi,
      (intervalIntegrable_const (c:=(1:ℝ)) (a:=u) (b:=v)).2.indicator measurableSet_Ioi⟩
  have hInt (u v:ℝ) (huv:u≤v):∫ x in u..v,g x=max 0 v-max 0 u:=by
    by_cases hV:v≤0
    · rw [max_eq_left hV,max_eq_left (huv.trans hV),sub_self]
      rw [←intervalIntegral.integral_zero (a:=u) (b:=v) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [uIoc_of_le huv] at hx
      exact if_neg (not_lt.mpr (hx.2.trans hV))
    by_cases hU:0≤u
    · rw [max_eq_right hU,max_eq_right (hU.trans huv)]
      have he:∫ x in u..v,g x=∫ _ in u..v,(1:ℝ):=by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [uIoc_of_le huv] at hx
        exact if_pos (lt_of_le_of_lt hU hx.1)
      rw [he,intervalIntegral.integral_const];simp
    have hu:u≤0:=le_of_not_ge hU
    have hv:0≤v:=le_of_not_ge hV
    rw [max_eq_left hu,max_eq_right hv,sub_zero]
    have h0:∫ x in u..0,g x=0:=by
      have he:∫ x in u..0,g x=∫ _ in u..0,(0:ℝ):=by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [uIoc_of_le hu] at hx
        exact if_neg (not_lt.mpr hx.2)
      rw [he]
      simp
    have h1:∫ x in (0:ℝ)..v,g x=v:=by
      have he:∫ x in (0:ℝ)..v,g x=∫ _ in (0:ℝ)..v,(1:ℝ):=by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [uIoc_of_le hv] at hx
        exact if_pos hx.1
      rw [he,intervalIntegral.integral_const];simp
    rw [←intervalIntegral.integral_add_adjacent_intervals (hi u 0) (hi 0 v),h0,h1,zero_add]
  have hp:Primitive (fun x:ℝ=>max 0 x) g:=by
    refine ⟨hg,hi,?_⟩
    intro u v
    rcases le_total u v with huv|huv
    · exact hInt u v huv
    · rw [intervalIntegral.integral_symm,hInt v u huv];ring
  apply hp.congr_rate (measurable_const.piecewise measurableSet_Ici measurable_const)
  have hz:∀ᵐ x:ℝ ∂volume,x≠0:=by
    rw [ae_iff];simpa
  filter_upwards [hz] with x hx
  unfold g
  by_cases h:0<x
  · simp [h,h.le]
  · have hn:x<0:=lt_of_le_of_ne (le_of_not_gt h) hx
    simp [h,not_le.mpr hn]

lemma Primitive.max_zero {f a:ℝ→ℝ} (hm:Monotone f) (ha:∀ x,0≤a x) (h:Primitive f a):
    Primitive (fun x=>max 0 (f x)) (fun x=>if 0≤f x then a x else 0):=by
  have H:=h.comp_mono hm ha primitive_max_zero
  apply H.congr_rate (h.meas.piecewise (measurableSet_le measurable_const h.continuous.measurable) measurable_const)
  exact Eventually.of_forall (fun x=>by dsimp only; change a x*(if 0≤f x then 1 else 0)=(if 0≤f x then a x else 0);split_ifs <;> simp)

lemma Primitive.min_zero {f a:ℝ→ℝ} (hm:Monotone f) (ha:∀ x,0≤a x) (h:Primitive f a):
    Primitive (fun x=>min 0 (f x)) (fun x=>if f x<0 then a x else 0):=by
  have H:=h.add (h.max_zero hm ha).neg
  have he:(fun x=>f x+ -(max 0 (f x)))=(fun x=>min 0 (f x)):=by
    funext x;rcases le_total 0 (f x) with h0|h0
    · rw [max_eq_right h0,min_eq_left h0];ring
    · rw [max_eq_left h0,min_eq_right h0];ring
  apply (H.congr_fun he).congr_rate (h.meas.piecewise (measurableSet_lt h.continuous.measurable measurable_const) measurable_const)
  exact Eventually.of_forall (fun x=>by dsimp only; change a x + -(if 0≤f x then a x else 0)=(if f x<0 then a x else 0);by_cases hx:0≤f x <;> simp only [if_pos,if_neg,hx,not_lt];all_goals try ring;all_goals simp_all)

/-- Paper input: positive nondecreasing locally absolutely continuous
half widths, with at least one unbounded coordinate. In the monotone
case local AC is represented by absolute continuity of the genuine
Lebesgue--Stieltjes measures of the widths. -/
structure ActualBoxChain (d:ℕ) where
  s:Fin d→ℝ
  hs_pos:∀ i,0<s i
  r:Fin d→ℝ→ℝ
  hr_pos:∀ i l,0<r i l
  hr_mono:∀ i,Monotone (r i)
  hr_cont:∀ i,Continuous (r i)
  hr_AC:∀ i,MonotoneLocallyAC (r i) (hr_mono i) (hr_cont i)
  hr_unbounded:∃ i,Tendsto (r i) atTop atTop

def rawRate {d:ℕ} (C:ActualBoxChain d) (i:Fin d):ℝ→ℝ:=
  (primitive_of_stieltjes_AC (C.r i) (C.hr_mono i) (C.hr_cont i) (C.hr_AC i)).choose

lemma rawRate_nonneg {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):0≤rawRate C i l:=
  (primitive_of_stieltjes_AC (C.r i) (C.hr_mono i) (C.hr_cont i) (C.hr_AC i)).choose_spec.1 l
lemma rawRate_primitive {d:ℕ} (C:ActualBoxChain d) (i:Fin d):Primitive (C.r i) (rawRate C i):=
  (primitive_of_stieltjes_AC (C.r i) (C.hr_mono i) (C.hr_cont i) (C.hr_AC i)).choose_spec.2

def logWidth {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):ℝ:=Real.log (C.r i l / C.s i)
def logRate {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):ℝ:=rawRate C i l/C.r i l
lemma logRate_nonneg {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):0≤logRate C i l:=div_nonneg (rawRate_nonneg C i l) (C.hr_pos i l).le
lemma logWidth_mono {d:ℕ} (C:ActualBoxChain d) (i:Fin d):Monotone (logWidth C i):=fun u v huv=>
  Real.log_le_log (div_pos (C.hr_pos i u) (C.hs_pos i)) (div_le_div_of_nonneg_right (C.hr_mono i huv) (C.hs_pos i).le)
lemma logWidth_primitive {d:ℕ} (C:ActualBoxChain d) (i:Fin d):Primitive (logWidth C i) (logRate C i):=by
  have H:=(rawRate_primitive C i).log_pos (C.hr_mono i) (rawRate_nonneg C i) (C.hr_pos i)
  have H':=H.add (Primitive.const (-Real.log (C.s i)))
  have he:(fun x=>Real.log (C.r i x)+ -Real.log (C.s i))=logWidth C i:=by
    funext l;unfold logWidth;rw [Real.log_div (C.hr_pos i l).ne' (C.hs_pos i).ne'];ring
  refine (H'.congr_fun he).congr_rate (H.meas) (Eventually.of_forall fun x=>by simp [logRate])

def ActualBoxChain.toChain {d:ℕ} (C:ActualBoxChain d):BoxChain d where
  s:=C.s;hs_pos:=C.hs_pos;r:=C.r;hr_pos:=C.hr_pos;hr_mono:=C.hr_mono;hr_cont:=C.hr_cont;hr_unbounded:=C.hr_unbounded
  a:=logRate C
  ha_nonneg:=logRate_nonneg C
  ha_meas:=fun i=>(logWidth_primitive C i).meas

end
end R363
