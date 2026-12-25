import R136.PerimeterIsoperimetric
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000

lemma closedBall_mass_right_double {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (x:BVSpace d) {r:ℝ} (hPos:0<μ (closedBall x r)):
    ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →μ (closedBall x (r+h))≤2*μ (closedBall x r):=by
  let s (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hs (k:ℕ):0<s k:=by unfold s;positivity
  let F (k:ℕ):Set (BVSpace d):=closedBall x (r+s k)
  have hF:Antitone F:=by
    intro m n hmn
    apply closedBall_subset_closedBall
    unfold s
    gcongr
  have hInter:(⋂ k,F k)=closedBall x r:=by
    ext y
    constructor
    · intro hy
      change dist y x≤r
      by_contra! h
      obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr h)
      have hY:dist y x≤r+s k:=mem_iInter.mp hy k
      change 1/((k:ℝ)+1)<dist y x-r at hk
      unfold s at hY
      linarith
    · intro hy
      exact mem_iInter.mpr (fun k=>closedBall_subset_closedBall (le_add_of_nonneg_right (hs k).le) hy)
  have hT:=tendsto_measure_iInter_atTop (μ:=μ) (fun k=>(measurableSet_closedBall (x:=x) (ε:=r+s k)).nullMeasurableSet) hF
    ⟨0,measure_ne_top _ _⟩
  rw [hInter] at hT
  have hLt:μ (closedBall x r)<2*μ (closedBall x r):=by
    conv_lhs => rw [←one_mul (μ (closedBall x r))]
    exact (ENNReal.mul_lt_mul_right hPos.ne' (measure_ne_top _ _)).mpr (by norm_num)
  obtain ⟨k,hk⟩:=(hT.eventually (Iio_mem_nhds hLt)).exists
  refine ⟨s k,hs k,?_⟩
  intro h hh hε
  exact (measure_mono (closedBall_subset_closedBall (add_le_add_left hε.le _))).trans hk.le

/-- At actual variation-typical points the integral of the polar error over
every sufficiently small closed ball is at most one quarter of its mass.
This is differentiation of the genuine polar field against its measure. -/
theorem polar_reduced_orientation_ae {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass, ‖G.polar x‖=1 ∧ (∀ r : ℝ, 0 < r → 0 < G.mass (closedBall x r)) ∧
      ∃ρ:ℝ,0<ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
        (∫ y in closedBall x r,‖G.polar y-G.polar x‖ ∂G.mass)≤
          (G.mass (closedBall x r)).toReal/4:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable
    (Besicovitch.vitaliFamily G.mass) (polarGradient_integrable G)
  filter_upwards [H,G.polar_unit,ae_all_ball_mass_pos G.mass] with x hx hUnit hMass
  have hT:Tendsto (fun r:ℝ=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/G.mass (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_norm_eq_enorm] using hx.comp (Besicovitch.tendsto_filterAt G.mass x)
  obtain ⟨ρ,hρ,hE⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (Iio_mem_nhds (show 0<(1/4:ℝ≥0∞) by norm_num)))
  refine ⟨hUnit,fun r hr=>(hMass r hr).trans_le (measure_mono ball_subset_closedBall),ρ,hρ,?_⟩
  intro r hr hR
  have hμ:G.mass (closedBall x r)≠0:=((hMass r hr).trans_le (measure_mono ball_subset_closedBall)).ne'
  have hI:Integrable (fun y=>‖G.polar y-G.polar x‖) (G.mass.restrict (closedBall x r)):=
    ((polarGradient_integrable G).sub (integrable_const _)).norm.integrableOn
  have HH: (∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)≤
      (1/4:ℝ≥0∞)*G.mass (closedBall x r):=
    (ENNReal.div_le_iff_le_mul (Or.inl hμ) (Or.inl (measure_ne_top _ _))).mp (hE ⟨hr,hR⟩).le
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)] at HH
  have Hreal:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) HH
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_ofNat] at Hreal
  linarith

/-- The true directional flux of an annular test against the polar gradient
has a positive lower bound when the polar direction is nearly constant
on the outer ball. Only the actual variation measure and polar integrals
enter, no unproved Gauss–Green formula. -/
theorem annular_polar_flux_lower {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {r h:ℝ} (hr:0<r) (hh:0<h)
    (hError:(∫ y in closedBall x (r+h),‖G.polar y-e‖ ∂G.mass)≤
      (G.mass (closedBall x (r+h))).toReal/4)
    (hDouble:G.mass (closedBall x (r+h))≤2*G.mass (closedBall x r)):
    (G.mass (closedBall x r)).toReal/2≤
      annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=annularCutoff x r h
  let A:=closedBall x r
  let B:=closedBall x (r+h)
  let D:=fun y=>‖G.polar y-e‖
  let P:=fun y=>@inner ℝ _ _ (G.polar y) e
  have hD:Integrable D G.mass:=((polarGradient_integrable G).sub (integrable_const _)).norm
  have hI:Integrable (fun y=>φ y*P y) G.mass:=
    polar_test_integrable G φ (annularCutoff_smooth x r h).continuous (annularCutoff_compact x hr hh) e
  have hJ:Integrable (fun y=>A.indicator (fun _=>(1:ℝ)) y-B.indicator D y) G.mass:=
    ((integrable_const _).indicator measurableSet_closedBall).sub (hD.indicator measurableSet_closedBall)
  have hP (y:BVSpace d):1-D y≤P y:=by
    have H:=abs_real_inner_le_norm (G.polar y-e) e
    rw [he,mul_one,inner_sub_left,real_inner_self_eq_norm_sq,he,one_pow] at H
    unfold D P
    linarith [neg_abs_le (@inner ℝ _ _ (G.polar y) e-1)]
  have hPoint (y:BVSpace d):A.indicator (fun _=>(1:ℝ)) y-B.indicator D y≤φ y*P y:=by
    by_cases hy:y∈A
    · have hyB:y∈B:=closedBall_subset_closedBall (le_add_of_nonneg_right hh.le) hy
      rw [indicator_of_mem hy,indicator_of_mem hyB,show φ y=1 from annularCutoff_one x hr hh hy,one_mul]
      exact hP y
    · rw [indicator_of_notMem hy]
      by_cases hyB:y∈B
      · rw [indicator_of_mem hyB,_root_.zero_sub]
        have hφ:=annularCutoff_range x r h y
        have HD:0≤D y:=norm_nonneg _
        have H:=mul_le_mul_of_nonneg_left (hP y) hφ.1
        have H2:=mul_le_mul_of_nonneg_right hφ.2 HD
        have hφ0:0≤φ y:=hφ.1
        have hφ1:φ y≤1:=hφ.2
        change φ y*(1-D y)≤φ y*P y at H
        change φ y*D y≤1*D y at H2
        nlinarith
      · rw [indicator_of_notMem hyB,_root_.zero_sub,show φ y=0 from annularCutoff_zero x hr hh (fun hy'=>hyB (ball_subset_closedBall hy')),zero_mul];norm_num
  have hLower:=integral_mono hJ hI hPoint
  rw [integral_sub ((integrable_const _).indicator measurableSet_closedBall) (hD.indicator measurableSet_closedBall),
    integral_indicator measurableSet_closedBall,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    integral_indicator measurableSet_closedBall] at hLower
  have hDoubleR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDoubleR
  have H:=G.ibp φ (annularCutoff_smooth x r h) (annularCutoff_compact x hr hh) (subset_univ _) e
  have hBound:=indicator_annular_action_bound hE x hr hh e
  rw [he,mul_one] at hBound
  have hAbs: |∫ y,setIndicator E y*fderiv ℝ φ y e|≤∫ y,|setIndicator E y*fderiv ℝ φ y e|:=by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun y=>setIndicator E y*fderiv ℝ φ y e))
  have hUp:(∫ y,φ y*P y ∂G.mass)≤annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
    rw [←H]
    exact (neg_le_abs _).trans (hAbs.trans hBound)
  change (G.mass (closedBall x r)).toReal-(∫ y in closedBall x (r+h),‖G.polar y-e‖ ∂G.mass)≤∫ y,φ y*P y ∂G.mass at hLower
  linarith

end
end R136
