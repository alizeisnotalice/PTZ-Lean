import R411.PositiveWeakVitali
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualRatLineMaxBounded {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤R}, actualLineAverage v q.val f x

lemma actualRatLineMaxBounded_measurable {n : ℕ} (v : DVec n) (R : ℝ)
    {f : DInput n} (hf : Measurable f) : Measurable (actualRatLineMaxBounded v R f) :=
  Measurable.iSup (fun _=>actualLineAverage_measurable v _ hf)

/-- Exact orbit integration identity, using true Lebesgue translation
invariance on the full Euclidean space, not an assumed disintegration. -/
lemma orbit_lintegral_mass {n : ℕ} (v : DVec n) (T : ℝ) (g : DVec n→ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, ∫⁻ t in Icc (-T) T,g (x-t•v)) =
      ENNReal.ofReal (2*T)*∫⁻ x,g x := by
  have H : Measurable (Function.uncurry (fun (x : DVec n) (t : ℝ)=>g (x-t•v))) :=
    hg.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  rw [lintegral_lintegral_swap H.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
    show T-(-T)=2*T by ring,mul_comm]

lemma lintegral_closedBall_translate (g : ℝ→ℝ≥0∞) (t r : ℝ) :
    (∫⁻ s in closedBall t r,g s)=(∫⁻ u in Icc (-r) r,g (u+t)) := by
  rw [← lintegral_indicator measurableSet_closedBall,← lintegral_indicator measurableSet_Icc]
  have H : (fun u=>(closedBall t r).indicator g (u+t)) =
      (Icc (-r) r).indicator (fun u=>g (u+t)) := by
    funext u
    have Ht : u+t∈closedBall t r ↔ u∈Icc (-r) r := by
      rw [Real.closedBall_eq_Icc]
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    by_cases h : u∈Icc (-r) r
    · rw [indicator_of_mem h,indicator_of_mem (Ht.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt Ht.mp h)]
  rw [← H,lintegral_add_right_eq_self]

def orbitCut {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (x : DVec n) : ℝ→ℝ≥0∞ :=
  (Icc (-(2*R)) (2*R)).indicator (fun t=>‖f (x-t•v)‖ₑ)

def orbitLevel {n : ℕ} (v : DVec n) (R : ℝ) (E : Set (DVec n)) (x : DVec n) : Set ℝ :=
  {t : ℝ | t∈Icc (-R) R ∧ x-t•v∈E}

lemma orbitLevel_volume {n : ℕ} (v : DVec n) (R : ℝ) {E : Set (DVec n)} (hE : MeasurableSet E) (x : DVec n) :
    volume (orbitLevel v R E x)= ∫⁻ t in Icc (-R) R,E.indicator (fun _=>1) (x-t•v) := by
  let A := {t : ℝ | x-t•v∈E}
  have hA : MeasurableSet A := hE.preimage (by fun_prop)
  have H : (fun t : ℝ=> E.indicator (fun _ : DVec n=> (1:ℝ≥0∞)) (x-t•v)) =
      A.indicator (fun _ : ℝ=>1) := by
    funext t
    by_cases ht : t∈A
    · rw [indicator_of_mem (show x-t•v∈E from ht),indicator_of_mem ht]
    · change x-t•v∉E at ht
      rw [indicator_of_notMem ht,indicator_of_notMem (show t∉A from ht)]
  rw [H,lintegral_indicator hA,lintegral_const,Measure.restrict_restrict hA,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  rw [show orbitLevel v R E x=A∩Icc (-R) R by ext t; simp [orbitLevel,A,and_comm]]

lemma orbitCut_lineAverage {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n)
    (x : DVec n) (t r : ℝ) (ht : t∈Icc (-R) R) (hr : 0<r) (hrR : r≤R) :
    actualLineAverage v r f (x-t•v)=
      ENNReal.ofReal (1/(2*r))*∫⁻ s in closedBall t r,orbitCut v R f x s := by
  unfold actualLineAverage
  rw [lintegral_closedBall_translate]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
  have H : s+t∈Icc (-(2*R)) (2*R) := by
    constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  rw [orbitCut,indicator_of_mem H,add_smul]
  congr 2
  abel

lemma orbitLevel_weak {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (a : ℝ) (ha : 0<a)
    (x : DVec n) :
    ENNReal.ofReal a*volume (orbitLevel v R {y | ENNReal.ofReal a<actualRatLineMaxBounded v R f y} x)
      ≤5*∫⁻ s,orbitCut v R f x s := by
  apply realVitali_mass (orbitCut v R f x) _ (ENNReal.ofReal a) R
  intro t ht
  have htI : t∈Icc (-R) R := ht.1
  have hA : ENNReal.ofReal a<actualRatLineMaxBounded v R f (x-t•v) := ht.2
  rcases lt_iSup_iff.mp hA with ⟨q,hq⟩
  have hqpos : 0<(q.val:ℝ) := q.property.1
  have hqR : (q.val:ℝ)≤R := q.property.2
  refine ⟨_,hqpos,hqR,?_⟩
  rw [orbitCut_lineAverage v R f x t q.val htI hqpos hqR] at hq
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul ha.le,mul_comm a]
  exact (positiveAverage_threshold ha hqpos _).mp hq |>.le

/-- Weak (1,1) for the measurable maximal over ALL positive rational
radii up to an arbitrary bound R, uniform in R and actual direction. -/
theorem actualRatLineMaxBounded_weak1 {n : ℕ} (v : DVec n) (R : ℝ) (hR : 0<R)
    {f : DInput n} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualRatLineMaxBounded v R f x}
      ≤10*∫⁻ x,‖f x‖ₑ := by
  let E := {x | ENNReal.ofReal a<actualRatLineMaxBounded v R f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (actualRatLineMaxBounded_measurable v R hf)
  have HF : (∫⁻ x, volume (orbitLevel v R E x)) =
      ENNReal.ofReal (2*R)*volume E := by
    simp_rw [orbitLevel_volume v R hE]
    rw [orbit_lintegral_mass v R _ (measurable_const.indicator hE),lintegral_indicator hE,lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  have HC : (∫⁻ x, ∫⁻ s,orbitCut v R f x s)=ENNReal.ofReal (4*R)*∫⁻ x,‖f x‖ₑ := by
    simp_rw [orbitCut,lintegral_indicator measurableSet_Icc]
    rw [orbit_lintegral_mass v (2*R) _ hf.enorm,show 2*(2*R)=4*R by ring]
  have H := lintegral_mono (μ:=(volume:Measure (DVec n))) (orbitLevel_weak v R f a ha)
  change (∫⁻ x, ENNReal.ofReal a*volume (orbitLevel v R E x))≤
    ∫⁻ x,5*∫⁻ s,orbitCut v R f x s at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num),HF,HC] at H
  rw [show ENNReal.ofReal (4*R)=2*ENNReal.ofReal (2*R) by
    rw [show 4*R=2*(2*R) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num] at H
  apply (ENNReal.mul_le_mul_left (a:=ENNReal.ofReal (2*R)) (by positivity) ENNReal.ofReal_ne_top).mp
  calc
    _ = ENNReal.ofReal a*(ENNReal.ofReal (2*R)*volume E) := by dsimp [E]; ac_rfl
    _ ≤ 5*(2*ENNReal.ofReal (2*R)*(∫⁻ x,‖f x‖ₑ)) := H
    _ = _ := by ring

end
end R411
