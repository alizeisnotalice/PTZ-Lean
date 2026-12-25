import R411.MainFiveIngredients
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma actualThinAll_eq_ratSup {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) :
    actualThinAll W f x=⨆ j : ℕ,actualRatThinMaxBounded W ((j:ℝ)+1) f x := by
  apply le_antisymm
  · by_contra! H
    obtain ⟨a,ha,hA,hB⟩ := ENNReal.lt_iff_exists_real_btwn.mp H
    have ha' : 0<a := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt hA)
    have hx : x ∈ {x | ENNReal.ofReal a<actualThinAll W f x} := hB
    rw [actualThinAll_level_eq_rat_union W f a ha'] at hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    exact not_lt_of_ge ((le_iSup (fun j : ℕ=>actualRatThinMaxBounded W ((j:ℝ)+1) f x) j).trans hA.le) hj
  · apply iSup_le
    intro j
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ // 0<r}=>actualThinAverage W r.val f x) ⟨q.val,q.property.1⟩

lemma actualThinAll_measurable {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m} (hf : Measurable f) :
    Measurable (actualThinAll W f) := by
  rw [show actualThinAll W f=fun x=>⨆ j : ℕ,actualRatThinMaxBounded W ((j:ℝ)+1) f x from funext (actualThinAll_eq_ratSup W f)]
  exact Measurable.iSup (fun j=>actualRatThinMaxBounded_measurable W _ hf)

lemma actualThinAll_high_bound {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) {a : ℝ} (ha : 0<a) (x : DVec m) :
    actualThinAll W f x≤actualThinAll W (lineHigh f a) x+ENNReal.ofReal (a/2) := by
  apply iSup_le
  intro r
  have hr : 0<r.val := r.property
  let B := ball (0:DVec k) r.val
  have hb0 : volume B≠0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hbt : volume B≠⊤ := measure_ball_lt_top.ne
  have H := lintegral_mono (μ:=(volume:Measure (DVec k)).restrict B)
    (fun t=>lineHigh_point_bound f ha (x+actualPlaneFrame W t))
  have HM : Measurable (fun t : DVec k=>‖lineHigh f a (x+actualPlaneFrame W t)‖ₑ) :=
    (lineHigh_measurable hf a).enorm.comp (measurable_const.add (actualPlaneFrame W).continuous.measurable)
  rw [lintegral_add_left HM,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  change (volume B)⁻¹*(∫⁻ t in B,‖f (x+actualPlaneFrame W t)‖ₑ)≤_
  refine (mul_le_mul_left' H _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal (a/2)),ENNReal.inv_mul_cancel hb0 hbt,mul_one]
  exact add_le_add_right (le_iSup (fun r : {r : ℝ //0<r}=>actualThinAverage W r.val (lineHigh f a) x) r) _

lemma actualThinAll_level_high_subset {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) {a : ℝ} (ha : 0<a) :
    {x | ENNReal.ofReal a<actualThinAll W f x}⊆{x | ENNReal.ofReal (a/2)<actualThinAll W (lineHigh f a) x} := by
  intro x hx
  change ENNReal.ofReal (a/2)<actualThinAll W (lineHigh f a) x
  by_contra! H
  have HH := (actualThinAll_high_bound W hf ha x).trans (add_le_add_right H _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show a/2+a/2=a by ring] at HH
  exact not_lt_of_ge HH hx

lemma actualThinAll_square_distribution_bound {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal (2*a)*volume {x | ENNReal.ofReal a<actualThinAll W f x}≤
      (4*(10:ℝ≥0∞)^k)*(∫⁻ x,‖lineHigh f a x‖ₑ) := by
  have H := actualThinAll_weak1 hk W (lineHigh_measurable hf a) (a/2) (by positivity)
  have H' := mul_le_mul_left' ((mul_le_mul_left' (measure_mono (actualThinAll_level_high_subset W hf ha)) _).trans H) 4
  rw [← mul_assoc,← mul_assoc,
    show (4:ℝ≥0∞)*ENNReal.ofReal (a/2)=ENNReal.ofReal (2*a) by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1; ring] at H'
  exact H'

theorem actualThinAll_square_bound {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    {f : DInput m} (hf : Measurable f) :
    (∫⁻ x,(actualThinAll W f x)^2)≤(8*(10:ℝ≥0∞)^k)*(∫⁻ x,‖f x‖ₑ^2) := by
  rw [ennreal_square_layer (actualThinAll W f) (actualThinAll_measurable W hf)]
  calc
    _ ≤ ∫⁻ a in Ioi (0:ℝ), (4*(10:ℝ≥0∞)^k)*(∫⁻ x,‖lineHigh f a x‖ₑ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a ha
      exact actualThinAll_square_distribution_bound hk W hf a ha
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness),lineHigh_orbit_mass hf,← mul_assoc]
      congr 1
      ring

def facetWholeSpace (n : ℕ) : ActualGrassmannian n n := ⟨⊤,by simp [DVec]⟩

def facetBallMax {n : ℕ} (f : DInput n) := actualThinAll (facetWholeSpace n) f

lemma facetBallAverage_eq {n : ℕ} (r : ℝ) (f : DInput n) (hf : Measurable f) (x : DVec n) :
    actualThinAverage (facetWholeSpace n) r f x =
      (volume (ball (0:DVec n) r))⁻¹*(∫⁻ y in ball (0:DVec n) r,‖f (x-y)‖ₑ) := by
  let L : DVec n→ₗᵢ[ℝ] DVec n := (LinearIsometryEquiv.neg ℝ (E:=DVec n)).toLinearIsometry
  rw [actualThinAverage_eq_isometric_frame (facetWholeSpace n) L]
  · simp [L,sub_eq_add_neg]
  · ext x
    simp [L,facetWholeSpace]
    exact ⟨-x,neg_neg x⟩
  · exact hf

lemma facetBall_mass_le_max {n : ℕ} {r : ℝ} (hr : 0<r) (f : DInput n) (hf : Measurable f) (x : DVec n) :
    (∫⁻ y in ball (0:DVec n) r,‖f (x-y)‖ₑ)≤volume (ball (0:DVec n) r)*facetBallMax f x := by
  have H := le_iSup (fun s : {s : ℝ //0<s}=>actualThinAverage (facetWholeSpace n) s.val f x) ⟨r,hr⟩
  change actualThinAverage (facetWholeSpace n) r f x≤facetBallMax f x at H
  rw [facetBallAverage_eq r f hf x] at H
  have HH := mul_le_mul_left' H (volume (ball (0:DVec n) r))
  rwa [← mul_assoc,ENNReal.mul_inv_cancel (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne,one_mul] at HH

end
end R411
