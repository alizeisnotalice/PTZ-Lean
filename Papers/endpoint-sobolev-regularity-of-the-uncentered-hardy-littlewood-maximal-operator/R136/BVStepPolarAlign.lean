import R136.BVStepPolarFlux
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- At a genuine nontrivial strong step, the actual polar vector
equals the geometric normal pointing toward the higher trace. -/
theorem actual_step_polar_alignment {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x ν:BVSpace (n+1))
    (hν:‖ν‖=1) (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a<b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-ν‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):ν=B i:=by
  let r:=fun j:ℕ=>ρ/(8*((j:ℝ)+1))
  have hr(j:ℕ):0<r j:=by unfold r;positivity
  have hR:Tendsto r atTop (𝓝 0):=by
    have HE:r=(fun j:ℕ=>(ρ/8)*(1/((j:ℝ)+1))):=by funext j;unfold r;field_simp [show (j:ℝ)+1≠0 by positivity]
    rw [HE]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ/8)
  have hSmall(j:ℕ):2*r j*2<ρ:=by
    unfold r
    have H:ρ/(8*((j:ℝ)+1))≤ρ/8:=div_le_div_of_nonneg_left hρ.le (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
    linarith
  obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
    isOpen_ball (closedBall_subset_ball (by norm_num: (1:ℝ)<2))
  let L:=∫ z:Fin n→ℝ,φ (lineChart B i (0,z))
  have hL:0<L:=by
    have H:0<(unitVolume n).toReal*1^n:=mul_pos
      (ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)) (by positivity)
    exact H.trans_le (plane_integral_bounds B i hφ.continuous (by norm_num) (by norm_num) hRange hOne hSupp).1
  have he:‖B i‖=1:=B.orthonormal.norm_eq_one i
  have hI:@inner ℝ _ _ (B i) ν=@inner ℝ _ _ ν (B i):=real_inner_comm _ _
  let q:=fun j=>∫ y in ball (0:BVSpace (n+1)) 2,φ y ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass
  have hA:=normalized_step_test_flux hu G x ν hν B i hE hC hρ hUpper hMass hRatio r hr hR
    (by norm_num:0<(2:ℝ)) hSmall φ hφ hK hSupp ν
  have hA':Tendsto q atTop (𝓝 ((b-a)*@inner ℝ _ _ ν (B i)*L)):=by
    simp only [real_inner_self_eq_norm_sq,hν,one_pow,one_mul,hI] at hA
    exact hA
  have hB:=normalized_step_test_flux hu G x ν hν B i hE hC hρ hUpper hMass hRatio r hr hR
    (by norm_num:0<(2:ℝ)) hSmall φ hφ hK hSupp (B i)
  have hB':Tendsto (fun j=>@inner ℝ _ _ ν (B i)*q j) atTop (𝓝 ((b-a)*L)):=by
    rw [real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hB
    exact hB
  have hU:=tendsto_nhds_unique ((tendsto_const_nhds (x:=@inner ℝ _ _ ν (B i))).mul hA') hB'
  have hNN:0≤(b-a)*@inner ℝ _ _ ν (B i)*L:=ge_of_tendsto' hA' (fun j=>integral_nonneg fun y=>(hRange y).1)
  have hQ:0≤@inner ℝ _ _ ν (B i):=by
    have H:0≤(b-a)*L*@inner ℝ _ _ ν (B i):=by linarith only [hNN]
    exact nonneg_of_mul_nonneg_right H (mul_pos (sub_pos.mpr hab) hL)
  have hEq:@inner ℝ _ _ ν (B i)=1:=by
    have H:(b-a)*L*((@inner ℝ _ _ ν (B i))^2-1)=0:=by
      calc
        _ = @inner ℝ _ _ ν (B i)*((b-a)*@inner ℝ _ _ ν (B i)*L)-(b-a)*L:=by ring
        _ = 0:=by rw [hU,_root_.sub_self]
    have H':(@inner ℝ _ _ ν (B i))^2=1:=sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_pos (sub_pos.mpr hab) hL).ne')
    nlinarith
  have H:=norm_sub_sq_real ν (B i)
  rw [hν,he,hEq] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ν-B i)]))

/-- Sequential density limit of actual rescaled variation at a step,
once its actual polar has been identified. -/
theorem actual_step_mass_density_seq {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a<b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-B i‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hR:Tendsto r atTop (𝓝 0)) (hSmall:∀j,4*r j<ρ):
    Tendsto (fun j=>(G.mass (ball x (r j))).toReal/(r j)^n) atTop (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  let F:=fun j=>((P j).mass (ball 0 1)).toReal
  have hEq(j:ℕ):F j=(G.mass (ball x (r j))).toReal/(r j)^n:=by
    unfold F P;rw [normalizedBV_mass_real_ball hu G x (hr j),mul_one]
  suffices H:Tendsto F atTop (𝓝 ((b-a)*(unitVolume n).toReal)) by exact H.congr hEq
  have he:‖B i‖=1:=B.orthonormal.norm_eq_one i
  let W:ℝ:=(b-a)*(unitVolume n).toReal
  have hW:0<W:=mul_pos (sub_pos.mpr hab) (ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n))
  have hTest(φ:BVSpace (n+1)→ℝ)(hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)(hK:HasCompactSupport φ)
      (hSupp:tsupport φ⊆ball 0 2):
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 2,φ y ∂(P j).mass)
        atTop (𝓝 ((b-a)*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))) :=by
    have H:=normalized_step_test_flux hu G x (B i) he B i hE hC hρ hUpper hMass hRatio r hr hR
      (by norm_num:0<(2:ℝ)) (fun j=>by linarith [hSmall j]) φ hφ hK hSupp (B i)
    simpa only [real_inner_self_eq_norm_sq,he,one_pow,one_mul,mul_one] using H
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro z hz
    have hCont:ContinuousAt (fun t:ℝ=>W*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have H:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),z<W*t^n:=by
      exact (hCont.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds (by simpa using hz)))
    obtain ⟨t,⟨ht1,ht2⟩,hT⟩:=(((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1 from Ioo_mem_nhdsLT (by norm_num))).and H).exists
    obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) t)
      isOpen_ball (closedBall_subset_ball ht2)
    have hPlane:=plane_integral_bounds B i hφ.continuous ht1 ht2 hRange hOne hSupp
    have hL:z<(b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z'))):=
      hT.trans_le (by unfold W;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hPlane.1 (sub_nonneg.mpr hab.le))
    have hTT:=hTest φ hφ hK (hSupp.trans (ball_subset_ball (by norm_num)))
    filter_upwards [hTT.eventually (Ioi_mem_nhds hL)] with j hj
    refine hj.trans_le ?_
    letI:IsFiniteMeasure (P j).mass:=⟨(P j).finite⟩
    have hI:Integrable φ ((P j).mass.restrict (ball 0 2)):=by
      apply (integrable_const (1:ℝ)).mono' hφ.continuous.aestronglyMeasurable
      exact Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hRange y).1];exact (hRange y).2
    have hJ:Integrable ((ball (0:BVSpace (n+1)) 1).indicator (fun _=>1:BVSpace (n+1)→ℝ))
      ((P j).mass.restrict (ball 0 2)):=(integrable_const _).indicator measurableSet_ball
    have H:=integral_mono hI hJ (fun y=>by
      by_cases hy:y∈ball (0:BVSpace (n+1)) 1
      · rw [indicator_of_mem hy];exact (hRange y).2
      · rw [indicator_of_notMem hy];exact le_of_eq (image_eq_zero_of_notMem_tsupport (fun h=>hy (hSupp h))))
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball (by norm_num)),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at H
    exact H
  · intro z hz
    have hCont:ContinuousAt (fun t:ℝ=>W*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have H:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),W*t^n<z:=hCont.continuousWithinAt.tendsto.eventually (Iio_mem_nhds (by simpa using hz))
    obtain ⟨t,⟨ht1,ht2⟩,hT⟩:=(((show ∀ᶠ t:ℝ in 𝓝[>] 1,t∈Ioo 1 2 from Ioo_mem_nhdsGT (by norm_num))).and H).exists
    obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
      isOpen_ball (closedBall_subset_ball ht1)
    have hPlane:=plane_integral_bounds B i hφ.continuous (by norm_num) ht1 hRange hOne hSupp
    have hL:(b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z')))<z:=
      (show (b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z')))≤W*t^n by unfold W;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hPlane.2 (sub_nonneg.mpr hab.le)).trans_lt hT
    have hTT:=hTest φ hφ hK (hSupp.trans (ball_subset_ball ht2.le))
    filter_upwards [hTT.eventually (Iio_mem_nhds hL)] with j hj
    apply lt_of_le_of_lt _ hj
    letI:IsFiniteMeasure (P j).mass:=⟨(P j).finite⟩
    have hI:Integrable φ ((P j).mass.restrict (ball 0 2)):=by
      apply (integrable_const (1:ℝ)).mono' hφ.continuous.aestronglyMeasurable
      exact Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hRange y).1];exact (hRange y).2
    have hJ:Integrable ((ball (0:BVSpace (n+1)) 1).indicator (fun _=>1:BVSpace (n+1)→ℝ))
      ((P j).mass.restrict (ball 0 2)):=(integrable_const _).indicator measurableSet_ball
    have H:=integral_mono hJ hI (fun y=>by
      by_cases hy:y∈ball (0:BVSpace (n+1)) 1
      · rw [indicator_of_mem hy,hOne y (ball_subset_closedBall hy)]
      · rw [indicator_of_notMem hy];exact (hRange y).1)
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball (by norm_num)),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at H
    exact H

end
end R136
