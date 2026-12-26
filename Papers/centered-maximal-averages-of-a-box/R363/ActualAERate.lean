import R363.ActualChain
namespace R363
open MeasureTheory Set Real Filter Topology Finset Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000

lemma Primitive.locallyIntegrable {f a:ℝ→ℝ} (h:Primitive f a):LocallyIntegrable a volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨lo,hlo⟩:=hK.bddBelow
  obtain ⟨hi,hhi⟩:=hK.bddAbove
  have hI:(K:Set ℝ)⊆Icc (min lo hi) (max lo hi):=fun x hx=>⟨(min_le_left _ _).trans (hlo hx),(hhi hx).trans (le_max_right _ _)⟩
  have hR:IntegrableOn a (Icc (min lo hi) (max lo hi)) volume:=by
    unfold IntegrableOn
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (h.integrable _ _).1
  exact hR.mono_set hI

lemma midpoint_closedBall (x y:ℝ):closedBall ((x+y)/2) (|y-x|/2)=uIcc x y:=by
  rw [Real.closedBall_eq_Icc]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),uIcc_of_le h]
    congr 1 <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),uIcc_of_ge h]
    congr 1 <;> ring

lemma Primitive.slope_average {f a:ℝ→ℝ} (h:Primitive f a) {x y:ℝ} (hne:y≠x):
    slope f x y=⨍ t in closedBall ((x+y)/2) (|y-x|/2),a t:=by
  rw [slope_fun_def_field,setAverage_eq,measureReal_def,Real.volume_closedBall]
  have hz : 0 < |y-x| :=abs_pos.mpr (sub_ne_zero.mpr hne)
  have he:2*(|y-x|/2)=|y-x|:=by ring
  rw [he,ENNReal.toReal_ofReal hz.le,midpoint_closedBall]
  rcases le_total x y with hxy|hyx
  · rw [uIcc_of_le hxy,setIntegral_congr_set Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le hxy,h.increment,abs_of_nonneg (sub_nonneg.mpr hxy),smul_eq_mul]
    ring
  · rw [uIcc_of_ge hyx,setIntegral_congr_set Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le hyx,h.increment,abs_of_nonpos (sub_nonpos.mpr hyx),smul_eq_mul]
    rw [inv_neg]
    ring

/-- A true RN interval primitive has its prescribed ordinary derivative
almost everywhere, proved from Lebesgue differentiation on sliding
midpoint balls. -/
theorem Primitive.ae_hasDerivAt {f a:ℝ→ℝ} (h:Primitive f a):∀ᵐ x ∂volume,HasDerivAt f (a x) x:=by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume h.locallyIntegrable 1] with x hx
  rw [hasDerivAt_iff_tendsto_slope]
  let w:ℝ→ℝ:=fun y=>(x+y)/2
  let δ:ℝ→ℝ:=fun y=>|y-x|/2
  have hδc:Continuous δ:=(continuous_id.sub continuous_const).abs.div_const 2
  have hδ:Tendsto δ (𝓝[≠] x) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have H:Tendsto δ (𝓝[≠] x) (𝓝 (δ x)):=(hδc.continuousAt (x:=x)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [δ] using H
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy':y≠x:=hy
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hy')) (by norm_num)
  have hxB:∀ᶠ y in 𝓝[≠] x,x∈closedBall (w y) (1*δ y):=by
    apply Eventually.of_forall
    intro y
    rw [one_mul]
    change x∈closedBall ((x+y)/2) (|y-x|/2)
    rw [midpoint_closedBall]
    exact left_mem_uIcc
  refine (hx w δ hδ hxB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h.slope_average (show y≠x from hy)).symm

theorem actual_logRate_ae_deriv {d:ℕ} (C:ActualBoxChain d):
    ∀ᵐ l ∂volume,∀ i:Fin d,HasDerivAt (fun u=>Real.log (C.r i u)) (logRate C i l) l:=by
  apply eventually_all.mpr
  intro i
  filter_upwards [(rawRate_primitive C i).ae_hasDerivAt] with l hl
  exact hl.log (C.hr_pos i l).ne'

end
end R363
