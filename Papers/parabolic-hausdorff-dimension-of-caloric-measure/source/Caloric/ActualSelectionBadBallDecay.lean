import Caloric.ActualSelectionBadBall
import Caloric.ActualLiteralPropositionTwo

/-! Actual probability bound C (j+1)^−6 for the source finite-stage
bad ball event, using the true geometric/measure inequality and
literal Proposition2. All constants are retained; no independence
of neighbouring boxes or conditional densities is asserted. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real
set_option maxHeartbeats 1000000

theorem actual_selection_stage_bad_ball_decay {M:ℕ}(hM:19≤M)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{θ γ E₀:ℝ}
    (hθ:0<θ)(hθ1:θ≤1)(hγ:0<γ)(hγ1:γ<1)(hE₀:0≤E₀)
    (hAll:actualLiteralPropTwoConclusion M hM η θ γ)
    (hBase:literalSourceStageEnergy M hM η 0 (1+θ)≤ENNReal.ofReal E₀)
    (j:ℕ):
    let ρ:=contractRho M
    let R:=selectionRadius ρ j
    let A:=ENNReal.ofReal (((j+1:ℕ):ℝ)^(selectionLogPower θ)*R^(selectionExponent M θ γ))
    (∫⁻w,selectionConditionalBadBallMass (actualSelectionStageKernel M hM η (j+1)) R A w
      ∂renewalEnvironment (j+1))≤
      ENNReal.ofReal (385*(8/((1/2:ℝ)^18))^θ*E₀*((j+1:ℕ):ℝ)^(-6:ℝ)):=by
  dsimp only
  let ρ:=contractRho M
  let L:=ρ^j
  let R:=selectionRadius ρ j
  let J:ℝ:=((j+1:ℕ):ℝ)
  let A:=J^(selectionLogPower θ)*R^(selectionExponent M θ γ)
  let b:ℝ:=(1/2:ℝ)^18
  let D:=8*R/(b*L)
  let c:=1-γ
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hL:0<L:=pow_pos hρ _
  have hR:0<R:=selectionRadius_pos hρ j
  have hJ:0<J:=by unfold J;positivity
  have hA:0<A:=by unfold A;positivity
  have hb:0<b:=by unfold b;positivity
  have hD:0<D:=by unfold D;positivity
  have hc:0<c:=by unfold c;linarith
  have hLR:L≤R:=by
    unfold L R selectionRadius
    apply le_mul_of_one_le_left (pow_nonneg hρ.le _) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos j))
  have hEnergy:
      literalSourceStageEnergy M hM η (j+1) (1+θ)≤ENNReal.ofReal (c^(j+1)*E₀):=by
    obtain ⟨_,_,_,hIter⟩:=hAll (j+1)
    apply hIter.trans
    rw [ENNReal.ofReal_mul (pow_nonneg hc.le _),ENNReal.ofReal_pow hc.le]
    exact mul_le_mul_right hBase _
  have hBad:=actual_selection_stage_bad_ball_average M hM η (by omega:0<j+1) (hAll (j+1)).1
    (R:=R) (by simpa only [Nat.add_sub_cancel] using hLR) hθ hθ1 (ENNReal.ofReal A)
  let P:=∫⁻w,selectionConditionalBadBallMass (actualSelectionStageKernel M hM η (j+1)) R (ENNReal.ofReal A) w
    ∂renewalEnvironment (j+1)
  have hBound:P*(ENNReal.ofReal A)^θ≤
      (385:ℝ≥0∞)*(ENNReal.ofReal D)^θ*(ENNReal.ofReal (R^2))^θ*ENNReal.ofReal (c^(j+1)*E₀):=by
    apply hBad.trans
    exact mul_le_mul_right hEnergy _
  have hAn:(ENNReal.ofReal A)^θ=ENNReal.ofReal (A^θ):=
    ENNReal.ofReal_rpow_of_nonneg hA.le hθ.le
  rw [hAn] at hBound
  have hDpow:(ENNReal.ofReal D)^θ=ENNReal.ofReal (D^θ):=
    ENNReal.ofReal_rpow_of_nonneg hD.le hθ.le
  have hRpow:(ENNReal.ofReal (R^2))^θ=ENNReal.ofReal (R^(2*θ)):=by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg R) hθ.le,←Real.rpow_natCast,←Real.rpow_mul hR.le]
    norm_num
  rw [hDpow,hRpow,show (385:ℝ≥0∞)=ENNReal.ofReal 385 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at hBound
  have hNZ:ENNReal.ofReal (A^θ)≠0:= (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hA _)).ne'
  have hNT:ENNReal.ofReal (A^θ)≠⊤:=ENNReal.ofReal_ne_top
  have hQuot:= (ENNReal.le_div_iff_mul_le (Or.inl hNZ) (Or.inl hNT)).mpr hBound
  rw [←ENNReal.ofReal_div_of_pos (rpow_pos_of_pos hA _)] at hQuot
  change P≤ENNReal.ofReal (385*(8/b)^θ*E₀*J^(-6:ℝ))
  apply hQuot.trans
  apply ENNReal.ofReal_le_ofReal
  have hDp:D=(8/b)*(R/L):=by unfold D;field_simp [hb.ne',hL.ne']
  rw [hDp,Real.mul_rpow (by positivity) (by positivity)]
  calc
    _=(385*(8/b)^θ*E₀)*((R/L)^θ*R^(2*θ)*c^(j+1)/A^θ):=by field_simp [show A^θ≠0 by positivity]
    _≤(385*(8/b)^θ*E₀)*J^(-6:ℝ):=
      mul_le_mul_of_nonneg_left (actual_selection_scalar_decay_source (by omega:0<M) hθ hγ hγ1 j) (by positivity)

end Caloric.Actual
