import R136.BVLocalCutoffMass
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def perimeterVolume {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):ℝ:=
  (volume (E∩ball x r)).toReal

lemma perimeterVolume_nonneg {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):
    0≤perimeterVolume E x r:=ENNReal.toReal_nonneg
lemma perimeterVolume_mono {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):Monotone (perimeterVolume E x):=by
  intro r R hr
  exact ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    (measure_mono (inter_subset_inter_right E (ball_subset_ball hr)))

lemma perimeterVolume_shell_measure {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h):
    (volume (E∩(closedBall x (r+h)\ball x r))).toReal=perimeterVolume E x (r+h)-perimeterVolume E x r:=by
  have hSub:E∩ball x r⊆E∩closedBall x (r+h):=inter_subset_inter_right E ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
  have hD:E∩(closedBall x (r+h)\ball x r)=(E∩closedBall x (r+h))\(E∩ball x r):=by
    ext y;constructor
    · rintro ⟨hy,h1,h2⟩;exact ⟨⟨hy,h1⟩,fun H=>h2 H.2⟩
    · rintro ⟨⟨hy,h1⟩,h2⟩;exact ⟨hy,h1,fun H=>h2 ⟨hy,H⟩⟩
  rw [hD,measure_diff hSub (hE.inter measurableSet_ball).nullMeasurableSet
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne,ENNReal.toReal_sub_of_le (measure_mono hSub)
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne]
  have he:closedBall x (r+h)=ᵐ[(volume:Measure (BVSpace d))] ball x (r+h):=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (BVSpace d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x (r+h)).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hEB:(E∩closedBall x (r+h):Set (BVSpace d))=ᵐ[(volume:Measure (BVSpace d))] (E∩ball x (r+h):Set (BVSpace d)):=by
    filter_upwards [he] with y hy
    exact propext (and_congr_right fun _=>eq_iff_iff.mp hy)
  rw [measure_congr hEB]
  rfl

/-- For actual indicator data, a smooth annular test directional derivative
has integral bounded by C |v|/h times the true annular volume. -/
lemma indicator_annular_action_bound {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h) (v:BVSpace d):
    (∫ y,|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|)≤
      annularCutoffC/h*‖v‖*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
  let S:=E∩(closedBall x (r+h)\ball x r)
  have hS:MeasurableSet S:=hE.inter (measurableSet_closedBall.diff measurableSet_ball)
  have hSF:volume S<⊤:=(measure_mono (fun _ h=>h.2.1)).trans_lt measure_closedBall_lt_top
  let C:=annularCutoffC/h*‖v‖
  have hC:0≤C:=mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le) (norm_nonneg _)
  have hI:Integrable (fun y=>|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|) volume:=
    (local_test_product_integrable (setIndicator_localIntegrable hE) _ ((annularCutoff_smooth x r h).of_le (by norm_num))
      (annularCutoff_compact x hr hh) v).abs
  have hJ:Integrable (S.indicator (fun _=>C)) volume:=
    (integrable_indicator_iff hS).mpr (integrableOn_const (hs:=hSF.ne))
  have hP(y:BVSpace d):|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|≤S.indicator (fun _=>C) y:=by
    by_cases hy:y∈S
    · rw [indicator_of_mem hy,show setIndicator E y=1 from indicator_of_mem hy.1 _,one_mul]
      exact annularCutoff_deriv_bound x hr hh y v
    · rw [indicator_of_notMem hy]
      by_cases hEy:y∈E
      · have H: y∈ball x r ∨ y∉closedBall x (r+h):=by
          by_contra! H
          exact hy ⟨hEy,H.2,H.1⟩
        rcases H with H|H
        · rw [annularCutoff_deriv_zero_inside x hr hh H,ContinuousLinearMap.zero_apply,mul_zero,abs_zero]
        · rw [annularCutoff_deriv_zero_outside x hr hh H,ContinuousLinearMap.zero_apply,mul_zero,abs_zero]
      · simp [setIndicator,indicator_of_notMem hEy]
  refine (integral_mono hI hJ hP).trans_eq ?_
  rw [integral_indicator hS,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm]
  exact congrArg (fun t=>C*t) (perimeterVolume_shell_measure hE x hr hh)

/-- Actual compact smooth truncation of a finite-perimeter indicator;
the BV variation estimate only charges the outer ball and the annulus
volume. A fixed dimensional factor is harmless for the density theorem. -/
theorem annular_indicator_BV {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h):
    ∃ H:PolarGradient univ (fun y=>annularCutoff x r h y*setIndicator E y),
      H.mass univ≤ENNReal.ofReal
        (3*(d:ℝ)*((G.mass (closedBall x (r+h))).toReal+
          annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r))):=by
  obtain ⟨H,hH⟩:=actualBV_cutoff_mass_bound (setIndicator_localIntegrable hE) G
    (annularCutoff_smooth x r h) (annularCutoff_compact x hr hh) measurableSet_closedBall
    (annularCutoff_support x hr hh) 1 zero_le_one
    (fun y=>by rw [Real.norm_of_nonneg (annularCutoff_range x r h y).1];exact (annularCutoff_range x r h y).2)
  refine ⟨H,hH.trans ?_⟩
  let M:ℝ:=(G.mass (closedBall x (r+h))).toReal+annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)
  have hM:0≤M:=add_nonneg ENNReal.toReal_nonneg (mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le) (sub_nonneg.mpr (perimeterVolume_mono E x (le_add_of_nonneg_right hh.le))))
  have HH(i:Fin d): (ENNReal.ofReal (3*(1*(G.mass (closedBall x (r+h))).toReal+
        ∫ y,|setIndicator E y*fderiv ℝ (annularCutoff x r h) y (EuclideanSpace.single i 1)|)))≤ENNReal.ofReal (3*M):=by
    have Hh:=indicator_annular_action_bound hE x hr hh (EuclideanSpace.single i (1:ℝ))
    have hv:‖EuclideanSpace.single i (1:ℝ)‖=1:=by simp
    rw [hv,mul_one] at Hh
    apply ENNReal.ofReal_le_ofReal
    unfold M
    linarith
  calc
    _≤∑ _i:Fin d,ENNReal.ofReal (3*M):=Finset.sum_le_sum fun i _=>HH i
    _=ENNReal.ofReal (3*(d:ℝ)*M):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (by norm_num:0≤(3:ℝ)) hM)]
      simp [Finset.sum_const,nsmul_eq_mul]
      ring

end
end R136
