import R136.PerimeterRescaling
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma localL1_integral_inner_tendsto {d:ℕ} {us:ℕ→BVSpace d→ℝ} {u:BVSpace d→ℝ}
    {D A:Set (BVSpace d)} (hAD:A⊆D) (hu:IntegrableOn u D volume)
    (hus:∀ j,IntegrableOn (us j) D volume)
    (hT:Tendsto (fun j=>∫ y in D,‖us j y-u y‖) atTop (𝓝 0)):
    Tendsto (fun j=>∫ y in A,us j y) atTop (𝓝 (∫ y in A,u y)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm _ hT
  intro j
  rw [norm_norm,←integral_sub ((hus j).mono_set hAD) (hu.mono_set hAD)]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_mono_set ((hus j).sub hu).norm (Eventually.of_forall fun _=>norm_nonneg _)
    (Eventually.of_forall hAD)

lemma perimeterRescale_uniform_phase {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r s:ℝ} (hr:0<r) (hs:0<s)
    (hV:perimeterLowerPhaseC d*(r*s)^d≤perimeterVolume E x (r*s)):
    perimeterLowerPhaseC d*s^d≤∫ y in ball (0:BVSpace d) s,perimeterRescale E x r hr y:=by
  rw [perimeterRescale_integral_ball hE x hr s]
  have H:=mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (pow_nonneg hr.le d))
  rw [mul_pow] at H
  have hEq:(r^d)⁻¹*(perimeterLowerPhaseC d*(r^d*s^d))=perimeterLowerPhaseC d*s^d:=by
    field_simp [hr.ne']; ring
  rwa [hEq] at H

lemma perimeterRescale_error_tends {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x e:BVSpace d)
    {r:ℕ→ℝ} (hr:∀ j,0<r j) (hrt:Tendsto r atTop (𝓝 0))
    {s:ℝ} (hs:0<s) (hMass:∀ t : ℝ, 0<t → 0<G.mass (closedBall x t))
    (hUpper:∀ j,(G.mass (closedBall x (r j*s))).toReal≤perimeterUpperMassC d*(r j*s)^(d-1))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
          G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x (hr j)).polar y-e‖
      ∂(perimeterRescalePolar hE G x (hr j)).mass) atTop (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hT:Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
    simpa using hrt.mul_const s
  let Q:=fun j=>((∫⁻ y in closedBall x (r j*s),ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x (r j*s))).toReal
  have hQ:Tendsto Q atTop (𝓝 0):=by
    simpa only [ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hRatio.comp hT)
  let C:=perimeterUpperMassC d*s^(d-1)
  have hC:0≤C:=mul_nonneg (perimeterUpperMassC_pos hd).le (pow_nonneg hs.le _)
  have hQT:Tendsto (fun j=>C*Q j) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=C)).mul hQ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQT
    (fun j=>integral_nonneg fun _=>norm_nonneg _)
  intro j
  let v:=r j
  let M:=G.mass (closedBall x (v*s))
  have hM0:0<M:=hMass _ (mul_pos (hr j) hs)
  have hMF:M≠⊤:=measure_ne_top _ _
  have hMR:0<M.toReal:=ENNReal.toReal_pos hM0.ne' hMF
  have hI:Integrable (fun y=>‖G.polar y-e‖) (G.mass.restrict (closedBall x (v*s))):=
    ((polarGradient_integrable G).sub (integrable_const _)).norm.integrableOn
  have hQeq:Q j=(∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass)/M.toReal:=by
    unfold Q v M
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _),ENNReal.toReal_div,
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  have hv:0<v:=hr j
  have hVV:0≤v/v^d:=div_nonneg hv.le (pow_nonneg hv.le _)
  have hMbound:v/v^d*M.toReal≤C:=by
    have hUpper':M.toReal≤perimeterUpperMassC d*(v*s)^(d-1):=hUpper j
    refine (mul_le_mul_of_nonneg_left hUpper' hVV).trans_eq ?_
    unfold C
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [hn,Nat.succ_sub_one,mul_pow,pow_succ]
    field_simp [hv.ne']
    ring
  have hInt:∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass=M.toReal*Q j:=by
    rw [hQeq]
    field_simp [hMR.ne']
  change (∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x (hr j)).polar y-e‖ ∂(perimeterRescalePolar hE G x (hr j)).mass)≤C*Q j
  rw [perimeterRescale_polar_error]
  calc
    _≤v/v^d*(∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass):=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall ball_subset_closedBall)) hVV
    _=(v/v^d*M.toReal)*Q j:=by rw [hInt,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_right hMbound ENNReal.toReal_nonneg

/-- Any actual sequence of shrinking radii at a reduced-orientation
finite-perimeter point has a subsequence whose centered rescalings converge
in L1 on the unit ball to the centered halfspace with the actual polar normal.
All density and compactness inputs come from actual proofs above. -/
theorem perimeter_tangent_subsequence {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ t : ℝ, 0<t → 0<G.mass (closedBall x t))
    (hOri:∀ t : ℝ, 0<t → t<ρ →(∫ y in closedBall x t,‖G.polar y-e‖ ∂G.mass)≤(G.mass (closedBall x t)).toReal/4)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hrsmall:∀ j,3*r j<ρ)
    (hrt:Tendsto r atTop (𝓝 0)):
    ∃ ι:ℕ→ℕ,StrictMono ι ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,‖perimeterRescale E x (r (ι j)) (hr (ι j)) y-setIndicator (highHalf 0 e) y‖)
        atTop (𝓝 0):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let V:=fun j=>perimeterRescale E x (r j) (hr j)
  let P:=fun j=>perimeterRescalePolar hE G x (hr j)
  have hVL:∀ j,LocallyIntegrable (V j) volume:=fun j=>perimeterRescale_locallyIntegrable hE x (hr j)
  have h01:=fun j y=>perimeterRescale_values E x (hr j) y
  have hDens (t:ℝ) (ht:0<t) (htR:t<ρ):=
    perimeter_density_of_reduced_orientation hd hE G x e he hρ hMass hOri t ht htR
  let N:=perimeterUpperMassC d*3^(d-1)
  have hN:0≤N:=mul_nonneg (perimeterUpperMassC_pos hd).le (by positivity)
  have hVar (j:ℕ):(P j).mass (ball 0 3)≤ENNReal.ofReal N:=
    perimeterRescale_mass_uniform hd hE G x (hr j) (by norm_num) (hDens (r j*3) (mul_pos (hr j) (by norm_num)) (by linarith [hrsmall j])).2.2
  let B:=ball (0:BVSpace d) 2
  let M:ℝ:=(volume (ball (0:BVSpace d) 3)).toReal
  have hL1 (j:ℕ):(∫ y in ball (0:BVSpace d) 3,‖V j y‖)≤M:=by
    haveI:IsFiniteMeasure (volume.restrict (ball (0:BVSpace d) 3)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integral_mono ((localIntegrable_ball (hVL j) 0 3).norm) (integrable_const (1:ℝ))
      (fun y=>by change ‖V j y‖≤(1:ℝ);have hh:V j y=0∨V j y=1:=h01 j y;rcases hh with h|h <;> simp [h])).trans_eq ?_
    rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
  obtain ⟨u,ι,hι,hu,hConv⟩:=bv_local_compactness V hVL P 0 (r:=2) (s:=3) (R:=3)
    (by norm_num) le_rfl ENNReal.toReal_nonneg hN hL1 hVar
  let w:=B.indicator u
  have hw:Integrable w volume:=hu.integrable_indicator measurableSet_ball
  have hwI:IntegrableOn w B volume:=hw.integrableOn
  have hWB:∀ᵐ y ∂volume.restrict B,w y=u y:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=2))] with y hy
    exact indicator_of_mem hy u
  have hConvW:Tendsto (fun j=>∫ y in B,‖V (ι j) y-w y‖) atTop (𝓝 0):=by
    apply hConv.congr
    intro j
    apply integral_congr_ae
    filter_upwards [hWB] with y hy
    rw [hy]
  have hErr:=perimeterRescale_error_tends hd hE G x e hr hrt (s:=2) (by norm_num) hMass
    (fun j=>(hDens (r j*2) (mul_pos (hr j) (by norm_num)) (by linarith [hrsmall j,hr j])).2.2) hRatio
  have hAx:=axialDistribution_of_L1_polar_limit (fun j=>P (ι j)) (fun j=>hVL (ι j)) measurableSet_ball
    hwI (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) hConvW e he (hErr.comp hι.tendsto_atTop)
  have hw01:=actual_indicator_L1_limit measurableSet_ball measure_ball_lt_top hwI
    (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) (fun j=>h01 (ι j)) hConvW
  have hPos (s:ℝ) (hs:0<s) (hsR:s<2):0<∫ y in ball (0:BVSpace d) s,w y:=by
    have hT:=localL1_integral_inner_tendsto (ball_subset_ball hsR.le) hwI
      (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) hConvW
    have hLow:=ge_of_tendsto' hT (fun j=>perimeterRescale_uniform_phase hd hE x (hr (ι j)) hs
      (hDens (r (ι j)*s) (mul_pos (hr (ι j)) hs) (by nlinarith [hrsmall (ι j),hr (ι j),hsR])).1)
    exact (mul_pos (perimeterLowerPhaseC_pos hd) (pow_pos hs _)).trans_le hLow
  have hNeg (s:ℝ) (hs:0<s) (hsR:s<2):0<∫ y in ball (0:BVSpace d) s,(1-w y):=by
    have hT:Tendsto (fun j=>∫ y in B,‖(1-V (ι j) y)-(1-w y)‖) atTop (𝓝 0):=by
      apply hConvW.congr
      intro j
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change ‖V (ι j) y-w y‖=‖(1-V (ι j) y)-(1-w y)‖
      rw [show (1-V (ι j) y)-(1-w y)= -(V (ι j) y-w y) by ring,norm_neg]
    have hV':∀ j,IntegrableOn (fun y=>1-V (ι j) y) B volume:=fun j=>
      (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)).sub (localIntegrable_ball (hVL (ι j)) 0 2)
    have hw':IntegrableOn (fun y=>1-w y) B volume:=(integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)).sub hwI
    have H:=localL1_integral_inner_tendsto (ball_subset_ball hsR.le) hw' hV' hT
    have hB (j:ℕ):perimeterLowerPhaseC d*s^d≤∫ y in ball (0:BVSpace d) s,(1-V (ι j) y):=by
      simp_rw [show (fun y=>1-V (ι j) y)=perimeterRescale Eᶜ x (r (ι j)) (hr (ι j)) from funext (fun y=>by
        unfold V
        rw [perimeterRescale_apply,perimeterRescale_apply,setIndicator_complement])]
      exact perimeterRescale_uniform_phase hd hE.compl x (hr (ι j)) hs
        (hDens (r (ι j)*s) (mul_pos (hr (ι j)) hs) (by nlinarith [hrsmall (ι j),hr (ι j),hsR])).2.1
    exact (mul_pos (perimeterLowerPhaseC_pos hd) (pow_pos hs _)).trans_le (ge_of_tendsto' H hB)
  have hAE:=axial_indicator_centered_halfspace hw.locallyIntegrable (by norm_num:0<(2:ℝ)) e he hAx hw01 hPos hNeg
  refine ⟨ι,hι,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConvW (fun j=>integral_nonneg fun _=>norm_nonneg _) 
  intro j
  have hEq:(∫ y in B,‖V (ι j) y-setIndicator (highHalf 0 e) y‖)=∫ y in B,‖V (ι j) y-w y‖:=by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    rw [hy]
  change (∫ y in ball (0:BVSpace d) 1,‖V (ι j) y-setIndicator (highHalf 0 e) y‖)≤∫ y in B,‖V (ι j) y-w y‖
  rw [←hEq]
  exact setIntegral_mono_set ((localIntegrable_ball (hVL (ι j)) 0 2).sub
      (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 2)).norm
    (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall (ball_subset_ball (by norm_num)))

end
end R136
