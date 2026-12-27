import PlanarFourier.OSTRestrictedInput
import PlanarFourier.OSTBadLayerPacking
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

lemma smallWeight_sq_le {I:Dyadic}(x:ℝ): (smallWeight I x)^2≤4*packetWeight 4 I.len I.center x:=by
  let a:=|x-I.center|/I.len
  have ha:0≤a:=div_nonneg (abs_nonneg _) I.len_pos.le
  have hpoly:polyWeight I x=1+a^2:=by
    unfold polyWeight a
    simp only [div_pow,sq_abs]
  have h:(1+a)^2≤2*(1+a^2):=by nlinarith [sq_nonneg (a-1)]
  unfold smallWeight packetWeight
  rw [hpoly,inv_pow]
  have h₁:0<(1+a^2)^2:=by positivity
  have h₂:0<(1+a)^4:=by positivity
  have hQ:(1+a)^4≤4*(1+a^2)^2:=by
    calc
      _=((1+a)^2)^2:=by ring
      _≤(2*(1+a^2))^2:=pow_le_pow_left₀ (sq_nonneg (1+a)) h 2
      _=_:=by ring
  simpa only [one_div,div_eq_mul_inv,one_mul] using
    (div_le_div_iff₀ h₁ h₂).2 (show (1:ℝ)*(1+a)^4≤4*(1+a^2)^2 by simpa only [one_mul] using hQ)

theorem weightedInput_bad_bound {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}{I:Dyadic}(hF:MeasurableSet F)(hlam:0<lam)
    (hI:badLayer F lam ℓ I){f:TimeL2}(hf:restrictedInput f F):
    ‖weightedInput I f‖^2≤4096*lam*(2:ℝ)^ℓ*I.len:=by
  have he:timeEnergy volume (weightedInput I f)=
      timeEnergy volume (weightedInputFn I f):=timeEnergy_congr (MemLp.coeFn_toLp (weightedInput_memLp I f))
  have hpoint:∀ᵐ x∂volume,ENNReal.ofReal (‖weightedInputFn I f x‖^2)≤
      F.indicator (fun y=>ENNReal.ofReal (4*I.len)*timeWeight I 4 y) x:=by
    filter_upwards [hf] with x hx
    by_cases hmem:x∈F
    · rw [indicator_of_mem hmem] at hx ⊢
      rw [weightedInputFn,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤smallWeight I x from inv_nonneg.mpr (polyWeight_pos I x).le),mul_pow]
      rw [timeWeight,←ENNReal.ofReal_mul (mul_nonneg (by norm_num:0≤(4:ℝ)) I.len_pos.le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤(smallWeight I x)^2:=mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
        _≤_ := (smallWeight_sq_le x).trans_eq (by rw [packetWeight_as_normalized];ring)
    · rw [indicator_of_not_mem hmem] at hx ⊢
      simp [weightedInputFn,le_antisymm hx (norm_nonneg _)]
  have hh:ENNReal.ofReal (‖weightedInput I f‖^2)≤ENNReal.ofReal (4096*lam*(2:ℝ)^ℓ*I.len):=by
    rw [←timeL2_energy,he]
    unfold timeEnergy
    calc
      _≤∫⁻ x,F.indicator (fun y=>ENNReal.ofReal (4*I.len)*timeWeight I 4 y) x:=lintegral_mono_ae hpoint
      _≤_:=by
        rw [lintegral_indicator hF,lintegral_const_mul _ (timeWeight_measurable _ _)]
        refine (mul_le_mul_left' (badLayer_weighted_mass hlam hI) _).trans_eq ?_
        rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num:0≤(4:ℝ)) I.len_pos.le)]
        congr 1;ring
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam.le) (pow_nonneg (by norm_num) ℓ)) I.len_pos.le)).mp hh

theorem actual_bad_coefficient_l2 :
    ∃ C:ℝ,0<C∧∀ ρ:TreeClass,∀ S:Finset (MultiTile ρ),∀ I:Dyadic,
      separated S→(∀ P∈S,P.time=I)→∀ F:Set ℝ,MeasurableSet F→∀lam>0,∀ ℓ:ℕ,
      badLayer F lam ℓ I→∀ f:TimeL2,restrictedInput f F→
      ∑ P∈S,‖packetCoefficient f P‖^2≤C*lam*(2:ℝ)^ℓ*I.len:=by
  obtain ⟨B,hB,hNorm⟩:=uniform_weightedVector_norm
  refine ⟨4096*B,by positivity,fun ρ S I hS ht F hF lam hlam ℓ hI f hf=>?_⟩
  have h:=actual_same_time_weighted_bessel S I hS ht f B hB hNorm
  refine h.trans (mul_le_mul_of_nonneg_left (weightedInput_bad_bound hF hlam hI hf) hB.le) |>.trans_eq ?_
  ring

theorem actual_bad_coefficient_linf:
    ∃ C:ℝ,0<C∧∀ ρ:TreeClass,∀ P:MultiTile ρ,∀ F:Set ℝ,MeasurableSet F→∀lam>0,∀ ℓ:ℕ,
      badLayer F lam ℓ P.time→∀ f:TimeL2,restrictedInput f F→
      ‖packetCoefficient f P‖≤C*lam*(2:ℝ)^ℓ*Real.sqrt P.time.len:=by
  obtain ⟨K,hK,hdecay⟩:=uniform_modelPacket_decay 4
  refine ⟨1024*K,by positivity,fun ρ P F hF lam hlam ℓ hI f hf=>?_⟩
  have hpoint:∀ᵐ x∂volume,ENNReal.ofReal (‖star (tilePhysical P x)*f x‖)≤
      F.indicator (fun y=>ENNReal.ofReal (K*Real.sqrt P.time.len)*timeWeight P.time 4 y) x:=by
    filter_upwards [hf] with x hx
    by_cases hh:x∈F
    · rw [indicator_of_mem hh] at hx ⊢
      rw [norm_mul,norm_star]
      unfold timeWeight
      rw [←ENNReal.ofReal_mul (mul_nonneg hK.le (Real.sqrt_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_of_le_one_right (norm_nonneg _) hx).trans ((hdecay ρ P x).trans_eq ?_)
      have hSL:P.time.len/Real.sqrt P.time.len=Real.sqrt P.time.len:=
        (div_eq_iff (Real.sqrt_pos.mpr P.time.len_pos).ne').2 (by rw [←pow_two,Real.sq_sqrt P.time.len_pos.le])
      calc
        _=K/Real.sqrt P.time.len*packetWeight 4 P.time.len P.time.center x:=by
          simp only [packetWeight,div_eq_mul_inv,mul_inv_rev]
          ring
        _=K*(P.time.len/Real.sqrt P.time.len)*timeWeightReal P.time 4 x:=by
          rw [packetWeight_as_normalized]
          ring
        _=_:=by rw [hSL]
    · rw [indicator_of_not_mem hh] at hx ⊢
      simp [le_antisymm hx (norm_nonneg _)]
  have hLin : (∫⁻ x,ENNReal.ofReal ‖star (tilePhysical P x)*f x‖)≤
      ENNReal.ofReal ((1024*K)*lam*(2:ℝ)^ℓ*Real.sqrt P.time.len):=by
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_indicator hF,lintegral_const_mul _ (timeWeight_measurable _ _)]
    refine (mul_le_mul_left' (badLayer_weighted_mass hlam hI) _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1;ring
  rw [packetCoeff_integral]
  apply le_trans (norm_integral_le_integral_norm _)
  rw [←ofReal_integral_eq_lintegral_ofReal (coeff_integrable P f).norm (ae_of_all _ (fun _=>norm_nonneg _))] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLin

end
end PlanarFourier.OST
