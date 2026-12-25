import R411.ActualLinearChange
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

lemma actualDualChange_involutive {n : ℕ} (A : ActualLinearChange n) :
    actualDualChange (actualDualChange A)=A := by
  apply ContinuousLinearEquiv.ext
  funext x
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (A:DVec n→L[ℝ]DVec n)) x=A x
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

def actualPulledSymbol {n : ℕ} (B : ActualLinearChange n) (m : ActualSymbol n) : ActualSymbol n where
  m ξ := m.m (B ξ)
  C := m.C
  measurable := m.measurable.comp B.continuous.measurable
  bound ξ := m.bound (B ξ)

lemma actualFourierL2_pullback_ae {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    (actualFourierL2 n (actualPullback A u) : DVec n→ℂ)=ᵐ[volume]
      fun ξ=>(actualJacobianFactor A:ℂ)*actualFourierL2 n u (actualDualChange A ξ) := by
  rw [actualFourierL2_pullback]
  filter_upwards [Lp.coeFn_smul (actualJacobianFactor A:ℂ) (actualPullback (actualDualChange A) (actualFourierL2 n u)),
    actualPullback_ae (actualDualChange A) (actualFourierL2 n u)] with ξ hx hy
  rw [hx,Pi.smul_apply,hy]
  rfl

/-- Genuine physical conjugacy of completed Fourier multipliers under
invertible real linear coordinates. No assumption of an isometry,
determinant-one map, or bounded condition number is used. -/
theorem actualFourierMultiplier_pullback {n : ℕ} (A : ActualLinearChange n)
    (m : ActualSymbol n) (u : ActualL2 n) :
    actualPullback A (actualFourierMultiplier m u)=
      actualFourierMultiplier (actualPulledSymbol (actualDualChange A) m) (actualPullback A u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierL2_pullback_ae A (actualFourierMultiplier m u),
    actualFourierL2_pullback_ae A u,
    (actualLinearChange_qmp (actualDualChange A)).ae_eq (actualFourierMultiplier_freq_ae m u),
    actualFourierMultiplier_freq_ae (actualPulledSymbol (actualDualChange A) m) (actualPullback A u)] with ξ h1 h2 h3 h4
  rw [h1,h4,h2]
  change actualFourierL2 n (actualFourierMultiplier m u) (actualDualChange A ξ)=
    m.m (actualDualChange A ξ)*actualFourierL2 n u (actualDualChange A ξ) at h3
  rw [h3]
  unfold actualPulledSymbol
  ring

/-- A common physical change of variables rescales the true maximal-family
square integral by one and the same Jacobian, for arbitrary countable
families of actual completed L² outputs. -/
theorem actualPullback_family_square_mass {n : ℕ} {Q : Type*} [Countable Q]
    (A : ActualLinearChange n) (F : Q→ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : Q,‖actualPullback A (F a) x‖ₑ)^2) =
    ENNReal.ofReal (actualJacobianFactor A)*(∫⁻ x : DVec n,(⨆ a : Q,‖F a x‖ₑ)^2) := by
  let g (x : DVec n) := (⨆ a : Q,‖F a x‖ₑ)^2
  have hM : Measurable g := (Measurable.iSup (fun a=>(Lp.stronglyMeasurable (F a)).measurable.enorm)).pow_const 2
  have H : (∫⁻ x : DVec n,(⨆ a : Q,‖actualPullback A (F a) x‖ₑ)^2) = ∫⁻ x,g (A x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun a=>actualPullback_ae A (F a))] with x hx
    unfold g
    simp_rw [hx]
  rw [H,← lintegral_map hM A.continuous.measurable,actualLinearChange_map,lintegral_smul_measure,smul_eq_mul]

/-- Exact transfer of the actual maximal L² square inequality under any
invertible frequency coordinate change, with no geometric loss. The local
bound is an explicit input, to be supplied by the actual Honzík theorem
or other proved estimate. -/
theorem actual_symbol_family_coordinate_bound {n : ℕ} {Q : Type*} [Countable Q]
    (B : ActualLinearChange n) (m : Q→ActualSymbol n) (C : ℝ≥0∞)
    (h : ∀ u : ActualL2 n,
      (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)^2) ≤
        C*(∫⁻ x,‖u x‖ₑ^2)) (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (actualPulledSymbol B (m a)) u x‖ₑ)^2) ≤
      C*(∫⁻ x,‖u x‖ₑ^2) := by
  let A := actualDualChange B
  let w := actualPullback A.symm u
  have hu : actualPullback A w=u := actualPullback_inverse A u
  have hB : actualDualChange A=B := actualDualChange_involutive B
  have hEq (a : Q) : actualFourierMultiplier (actualPulledSymbol B (m a)) u =
      actualPullback A (actualFourierMultiplier (m a) w) := by
    rw [actualFourierMultiplier_pullback,hB,hu]
  simp_rw [hEq]
  rw [actualPullback_family_square_mass A (fun a=>actualFourierMultiplier (m a) w)]
  calc
    _ ≤ ENNReal.ofReal (actualJacobianFactor A)*(C*(∫⁻ x,‖w x‖ₑ^2)) :=
      mul_le_mul_left' (h w) _
    _ = C*(ENNReal.ofReal (actualJacobianFactor A)*(∫⁻ x,‖w x‖ₑ^2)) := by ring
    _ = _ := by
      rw [← actualL2_norm_sq_energy,← actualL2_norm_sq_energy,← ENNReal.ofReal_mul (actualJacobianFactor_pos A).le,
        ← actualPullback_norm_sq,hu]

lemma actual_symbol_family_coordinate_bound_L2 {n : ℕ} {Q : Type*} [Countable Q]
    (B : ActualLinearChange n) (m : Q→ActualSymbol n) (C : ℝ) (hC : 0≤C)
    (h : ∀ u : ActualL2 n,
      actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ) ≤
      ENNReal.ofReal C*ENNReal.ofReal ‖u‖) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (actualPulledSymbol B (m a)) u x‖ₑ)≤
      ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  have h' (v : ActualL2 n) :
      (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (m a) v x‖ₑ)^2) ≤
        ENNReal.ofReal (C^2)*(∫⁻ x,‖v x‖ₑ^2) := by
    have H := h v
    rw [actualOutputLp] at H
    norm_num [ENNReal.rpow_ofNat] at H
    have H2 := ENNReal.rpow_le_rpow H (show (0:ℝ)≤2 by norm_num)
    rw [← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_ofNat,
      mul_pow,← ENNReal.ofReal_pow hC,eLpNorm_two_square_eq] at H2
    exact H2
  have H := actual_symbol_family_coordinate_bound B m _ h' u
  have Hhalf := ENNReal.rpow_le_rpow H (show 0≤(1/2:ℝ) by norm_num)
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow hC,ENNReal.ofReal_pow (norm_nonneg u),← mul_pow,
    ← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at Hhalf
  norm_num at Hhalf
  simpa only [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne] using Hhalf

end
end R411
