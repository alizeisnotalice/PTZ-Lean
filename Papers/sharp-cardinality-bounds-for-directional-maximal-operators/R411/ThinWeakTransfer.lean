import R411.ThinWeakVitali
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualRatThinMaxBounded {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤R}, actualThinAverage W q.val f x

lemma actualThinAverage_measurable {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ)
    {f : DInput m} (hf : Measurable f) : Measurable (actualThinAverage W r f) := by
  unfold actualThinAverage
  have hm : Measurable (Function.uncurry (fun (x : DVec m) (y : DVec k)=> ‖f (x+actualPlaneFrame W y)‖ₑ)) :=
    hf.enorm.comp (measurable_fst.add ((actualPlaneFrame W).continuous.measurable.comp measurable_snd))
  exact measurable_const.mul hm.lintegral_prod_right

lemma actualRatThinMaxBounded_measurable {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ)
    {f : DInput m} (hf : Measurable f) : Measurable (actualRatThinMaxBounded W R f) :=
  Measurable.iSup (fun _=>actualThinAverage_measurable W _ hf)

lemma thinOrbit_lintegral_mass {k m : ℕ} (W : ActualGrassmannian k m) (T : ℝ)
    (g : DVec m→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ t in ball (0:DVec k) T,g (x+actualPlaneFrame W t)) =
      volume (ball (0:DVec k) T)*∫⁻ x,g x := by
  have H : Measurable (Function.uncurry (fun (x : DVec m) (t : DVec k)=>g (x+actualPlaneFrame W t))) :=
    hg.comp (measurable_fst.add ((actualPlaneFrame W).continuous.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap H.aemeasurable]
  simp_rw [lintegral_add_right_eq_self]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

lemma lintegral_ball_translate {k : ℕ} (g : DVec k→ℝ≥0∞) (t : DVec k) (r : ℝ) :
    (∫⁻ s in ball t r,g s)=(∫⁻ u in ball (0:DVec k) r,g (u+t)) := by
  rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball]
  have H : (fun u=>(ball t r).indicator g (u+t)) =
      (ball (0:DVec k) r).indicator (fun u=>g (u+t)) := by
    funext u
    have Ht : u+t∈ball t r ↔ u∈ball (0:DVec k) r := by
      simp [mem_ball,dist_eq_norm]
    by_cases h : u∈ball (0:DVec k) r
    · rw [indicator_of_mem h,indicator_of_mem (Ht.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt Ht.mp h)]
  rw [← H,lintegral_add_right_eq_self]

def thinOrbitCut {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m) (x : DVec m) : DVec k→ℝ≥0∞ :=
  (ball (0:DVec k) (2*R)).indicator (fun t=>‖f (x+actualPlaneFrame W t)‖ₑ)

def thinOrbitLevel {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (E : Set (DVec m)) (x : DVec m) : Set (DVec k) :=
  {t : DVec k | t∈ball (0:DVec k) R ∧ x+actualPlaneFrame W t∈E}

lemma thinOrbitLevel_volume {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ)
    {E : Set (DVec m)} (hE : MeasurableSet E) (x : DVec m) :
    volume (thinOrbitLevel W R E x)= ∫⁻ t in ball (0:DVec k) R,E.indicator (fun _=>1) (x+actualPlaneFrame W t) := by
  let A := {t : DVec k | x+actualPlaneFrame W t∈E}
  have hA : MeasurableSet A := hE.preimage (by exact measurable_const.add (actualPlaneFrame W).continuous.measurable)
  have H : (fun t : DVec k=> E.indicator (fun _ : DVec m=> (1:ℝ≥0∞)) (x+actualPlaneFrame W t)) =
      A.indicator (fun _ : DVec k=>1) := by
    funext t
    by_cases ht : t∈A
    · rw [indicator_of_mem (show x+actualPlaneFrame W t∈E from ht),indicator_of_mem ht]
    · change x+actualPlaneFrame W t∉E at ht
      rw [indicator_of_notMem ht,indicator_of_notMem (show t∉A from ht)]
  rw [H,lintegral_indicator hA,lintegral_const,Measure.restrict_restrict hA,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  rw [show thinOrbitLevel W R E x=A∩ball (0:DVec k) R by ext t; simp [thinOrbitLevel,A,and_comm]]

lemma thinOrbitCut_average {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m)
    (x : DVec m) (t : DVec k) (r : ℝ) (ht : t∈ball (0:DVec k) R) (hrR : r≤R) :
    actualThinAverage W r f (x+actualPlaneFrame W t)=
      (volume (ball (0:DVec k) r))⁻¹*∫⁻ s in ball t r,thinOrbitCut W R f x s := by
  unfold actualThinAverage
  rw [lintegral_ball_translate (thinOrbitCut W R f x) t r]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with s hs
  have H : s+t∈ball (0:DVec k) (2*R) := by
    simp only [mem_ball,dist_zero_right] at ht hs ⊢
    exact (norm_add_le s t).trans_lt (by linarith)
  rw [thinOrbitCut,indicator_of_mem H,map_add]
  congr 2
  abel

lemma positiveBall_threshold {k : ℕ} {a r : ℝ} (ha : 0<a) (hr : 0<r) (I : ℝ≥0∞) :
    ENNReal.ofReal a < (volume (ball (0:DVec k) r))⁻¹*I ↔
      ENNReal.ofReal a*volume (ball (0:DVec k) r) < I := by
  rw [mul_comm,← div_eq_mul_inv,ENNReal.lt_div_iff_mul_lt
    (Or.inl (Metric.measure_ball_pos volume (0:DVec k) hr).ne') (Or.inl measure_ball_lt_top.ne)]

lemma thinOrbitLevel_weak {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m) (R : ℝ)
    (f : DInput m) (a : ℝ) (ha : 0<a) (x : DVec m) :
    ENNReal.ofReal a*volume (thinOrbitLevel W R {y | ENNReal.ofReal a<actualRatThinMaxBounded W R f y} x)
      ≤(5:ℝ≥0∞)^k*∫⁻ s,thinOrbitCut W R f x s := by
  apply euclidVitali_mass hk (thinOrbitCut W R f x) _ (ENNReal.ofReal a) R
  intro t ht
  have htI : t∈ball (0:DVec k) R := ht.1
  have hA : ENNReal.ofReal a<actualRatThinMaxBounded W R f (x+actualPlaneFrame W t) := ht.2
  rcases lt_iSup_iff.mp hA with ⟨q,hq⟩
  have hqpos : 0<(q.val:ℝ) := q.property.1
  have hqR : (q.val:ℝ)≤R := q.property.2
  refine ⟨_,hqpos,hqR,?_⟩
  rw [thinOrbitCut_average W R f x t q.val htI hqR] at hq
  rw [euclid_closedBall_volume hk]
  exact ((positiveBall_threshold (k:=k) ha hqpos _).mp hq).le.trans (lintegral_mono_set ball_subset_closedBall)

theorem actualRatThinMaxBounded_weak1 {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    (R : ℝ) (hR : 0<R) {f : DInput m} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualRatThinMaxBounded W R f x}
      ≤(10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ := by
  let E := {x | ENNReal.ofReal a<actualRatThinMaxBounded W R f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (actualRatThinMaxBounded_measurable W R hf)
  have HF : (∫⁻ x,volume (thinOrbitLevel W R E x))=
      volume (ball (0:DVec k) R)*volume E := by
    simp_rw [thinOrbitLevel_volume W R hE]
    rw [thinOrbit_lintegral_mass W R _ (measurable_const.indicator hE),lintegral_indicator hE,lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  have HC : (∫⁻ x,∫⁻ s,thinOrbitCut W R f x s)=volume (ball (0:DVec k) (2*R))*∫⁻ x,‖f x‖ₑ := by
    simp_rw [thinOrbitCut,lintegral_indicator measurableSet_ball]
    rw [thinOrbit_lintegral_mass W (2*R) _ hf.enorm]
  have H := lintegral_mono (μ:=(volume:Measure (DVec m))) (thinOrbitLevel_weak hk W R f a ha)
  change (∫⁻ x, ENNReal.ofReal a*volume (thinOrbitLevel W R E x))≤
    ∫⁻ x,(5:ℝ≥0∞)^k*∫⁻ s,thinOrbitCut W R f x s at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),HF,HC,euclid_ball_volume_mul hk (0:DVec k) (by norm_num : (0:ℝ)≤2)] at H
  norm_num at H
  apply (ENNReal.mul_le_mul_left (a:=volume (ball (0:DVec k) R))
    (Metric.measure_ball_pos volume (0:DVec k) hR).ne' measure_ball_lt_top.ne).mp
  calc
    _ = ENNReal.ofReal a*(volume (ball (0:DVec k) R)*volume E) := by dsimp [E]; ac_rfl
    _ ≤ (5:ℝ≥0∞)^k*(2^k*volume (ball (0:DVec k) R)*(∫⁻ x,‖f x‖ₑ)) := H
    _ = _ := by
      rw [show (10:ℝ≥0∞)=5*2 by norm_num,mul_pow]
      ac_rfl

end
end R411
