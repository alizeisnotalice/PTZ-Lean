import R263.HeatHopf

namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

lemma heatSums_compare {d:ℕ} (h:ℝ) (hh:0≤h) {g f:HSpace d→ℝ≥0∞}
    (hf:Measurable f) (B:ℝ≥0∞) (hgf:∀ x,g x≤f x+B) (n:ℕ) (x:HSpace d):
    heatSums h g n x≤heatSums h f n x+(n:ℝ≥0∞)*B := by
  induction n generalizing x with
  | zero => simp [heatSums]
  | succ n ih =>
    calc
      _ = g x+heatPos h (heatSums h g n) x := rfl
      _ ≤ f x+B+heatPos h (fun z=>heatSums h f n z+(n:ℝ≥0∞)*B) x :=
        add_le_add (hgf x) (heatPos_mono h ih x)
      _ = _ := by
        rw [heatPos_add h (heatSums_measurable h hf n) measurable_const,heatPos_const _ hh]
        simp only [heatSums,Nat.cast_succ,add_mul,one_mul]
        simp only [add_assoc,add_left_comm,add_comm]

lemma heatAvg_compare {d:ℕ} (h:ℝ) (hh:0≤h) {g f:HSpace d→ℝ≥0∞}
    (hf:Measurable f) (B:ℝ≥0∞) (hgf:∀ x,g x≤f x+B) {n:ℕ} (hn:0<n) (x:HSpace d):
    discreteHeatAvg h g n x≤discreteHeatAvg h f n x+B := by
  unfold discreteHeatAvg
  calc
    _ ≤ (n:ℝ≥0∞)⁻¹*(heatSums h f n x+(n:ℝ≥0∞)*B) :=
      mul_le_mul_left' (heatSums_compare h hh hf B hgf n x) _
    _ = _ := by rw [mul_add,← mul_assoc,ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),one_mul]

lemma heatMax_compare {d:ℕ} (h:ℝ) (hh:0≤h) {g f:HSpace d→ℝ≥0∞}
    (hf:Measurable f) (B:ℝ≥0∞) (hgf:∀ x,g x≤f x+B) (N:ℕ) (x:HSpace d):
    discreteHeatMax h g N x≤discreteHeatMax h f N x+B := by
  apply iSup_le
  intro j
  exact (heatAvg_compare h hh hf B hgf (by omega:0<j.val+1) x).trans
    (add_le_add_right (le_iSup (fun n:Fin N=>discreteHeatAvg h f (n.val+1) x) j) _)

lemma heatSums_zero {d:ℕ} (h:ℝ) (hh:0≤h) (n:ℕ) (x:HSpace d) :
    heatSums h (fun _=>0) n x=0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change 0+heatPos h (heatSums h (fun _ : HSpace d=>0) n) x=0
    rw [zero_add,show heatSums h (fun _ : HSpace d=>0) n=(fun _=>0) by funext z;exact ih z,
      heatPos_const h hh]
lemma heatMax_zero {d:ℕ} (h:ℝ) (hh:0≤h) (N:ℕ) (x:HSpace d) :
    discreteHeatMax h (fun _=>0) N x=0 := by
  unfold discreteHeatMax discreteHeatAvg
  simp_rw [heatSums_zero h hh,mul_zero]
  simp

lemma heatMax_bounded {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞}
    (B:ℝ≥0∞) (hB:∀x,g x≤B) (N:ℕ) (x:HSpace d) :
    discreteHeatMax h g N x≤B := by
  have h1:=heatMax_compare h hh (f:=fun _=>0) measurable_const B (by simpa) N x
  simpa [heatMax_zero h hh] using h1

lemma heatMax_trunc_weak {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (hgi:(∫⁻ x,g x)≠⊤) (t:ℝ) (ht:0<t) (N:ℕ):
    ENNReal.ofReal (t/2)*volume {x|ENNReal.ofReal t<discreteHeatMax h g N x} ≤
      ∫⁻ x in {x|ENNReal.ofReal (t/2)<g x},g x := by
  let E: Set (HSpace d):={x|ENNReal.ofReal (t/2)<g x}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hg
  let g':HSpace d→ℝ≥0∞:=E.indicator g
  have hg':Measurable g':=hg.indicator hE
  have hgi':(∫⁻x,g' x)≠⊤:=ne_top_of_le_ne_top hgi (lintegral_mono fun x=>indicator_le_self' (fun _ _=>bot_le) x)
  have hcompare:∀x,g x≤g' x+ENNReal.ofReal (t/2) := by
    intro x
    by_cases hx:x∈E
    · simp [g',hx]
    · simp [g',hx]
      exact le_of_not_gt hx
  have hsub:{x|ENNReal.ofReal t<discreteHeatMax h g N x}⊆
      {x|ENNReal.ofReal (t/2)<discreteHeatMax h g' N x} := by
    intro x hx
    have hcmp:=heatMax_compare h hh hg' _ hcompare N x
    have H:ENNReal.ofReal (t/2)+ENNReal.ofReal (t/2)<discreteHeatMax h g' N x+ENNReal.ofReal (t/2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring]
      exact hx.trans_le hcmp
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp H
  calc
    _ ≤ ENNReal.ofReal (t/2)*volume {x|ENNReal.ofReal (t/2)<discreteHeatMax h g' N x} :=
      mul_le_mul_left' (measure_mono hsub) _
    _ ≤ ∫⁻x,g' x := discreteHeatMax_weak h hh hg' hgi' _ N
    _ = _ := lintegral_indicator hE g

lemma power_tail_integral (p a:ℝ) (hp:1<p) (ha:0≤a):
    ∫⁻ t in Ioi (0:ℝ), (Iio (2*a)).indicator (fun t=>ENNReal.ofReal (t^(p-2))) t =
      ENNReal.ofReal ((2*a)^(p-1)/(p-1)) := by
  rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,show Iio (2*a)∩Ioi (0:ℝ)=Ioo 0 (2*a) by ext x; simp [and_comm]]
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi:IntervalIntegrable (fun t:ℝ=>t^(p-2)) volume 0 (2*a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint:=integral_rpow (a:=0) (b:=2*a) (r:=p-2) (Or.inl (by linarith: -1<p-2))
  simp only [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith: p-1≠0),sub_zero] at hint
  have hnn:0≤ᵐ[volume.restrict (Ioc 0 (2*a))] fun t:ℝ=>t^(p-2) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnn,← intervalIntegral.integral_of_le (by positivity:0≤2*a),hint]

end
end R263
