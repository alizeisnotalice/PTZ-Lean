import R248.ActualLargeHeat
import R248.ActualCubeSmallTail

/-! The three physical time regimes assembled with the exact normalized
source energy. This theorem is still stated on the true product heat
representation; the physical Riesz/BMO bridge is a separate module. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeUniformEnergy_eq {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    cubeUniformEnergy q=ENNReal.ofReal (∫ y,q y^2 ∂cubeProb d):=by
  unfold cubeUniformEnergy
  rw [cubeProb_integral_eq,ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (cubeUniform_nonneg _)]
  · exact cubeInput_integrable (hq.pow_const (2:ℕ)) (sq_nonneg _) (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
  · exact Eventually.of_forall fun y=>mul_nonneg (cubeUniform_nonneg _) (sq_nonneg _)

theorem cubeInput_L1_eq {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    ∫⁻ y,ENNReal.ofReal |cubeInput q y|=ENNReal.ofReal (∫ y,|q y| ∂cubeProb d):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (cubeInput_integrable hq hM hb).abs
    (Eventually.of_forall fun _=>abs_nonneg _),cubeProb_integral_eq]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    unfold cubeInput;dsimp only
    rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]

theorem cubeInput_L1_le_one {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M) (hE:∫ y,(q y)^2 ∂cubeProb d≤1):
    ∫⁻ y,ENNReal.ofReal |cubeInput q y|≤1:=by
  rw [cubeInput_L1_eq hq hM hb]
  have H:=probability_Jensen_square (μ:=cubeProb d) (continuous_abs.measurable.comp hq) hM (fun y=>by simpa using hb y)
  change (∫ y,|q y| ∂cubeProb d)^2≤∫ y,|q y|^2 ∂cubeProb d at H
  simp_rw [sq_abs] at H
  have hp:0≤∫ y,|q y| ∂cubeProb d:=integral_nonneg fun _=>abs_nonneg _
  have h:=le_of_sq_le_sq (H.trans (show (∫ y,q y^2 ∂cubeProb d)≤(1:ℝ)^2 by simpa using hE)) (by norm_num:0≤(1:ℝ))
  exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one

def cubeWholeTimeBound (d:ℕ):ℝ≥0∞:=
    ENNReal.ofReal (4*48^3:ℝ)+
      (ENNReal.ofReal (Real.log ((d:ℝ)^3)))^((1:ℝ)/2)*
        (((1/2:ℝ≥0∞)+intervalHardyConstant))^((1:ℝ)/2)+ENNReal.ofReal 4

theorem cube_whole_time_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal ((Real.sqrt t)⁻¹)*
       (∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|)≤cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let a:ℝ:=((d:ℝ)^3)⁻¹
  let F:=fun t:ℝ=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x in cubeExterior d,ENNReal.ofReal |cubeDivergence t q x|)
  have hD:0<d:=by unfold d;omega
  have hd:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hD
  have ha:0<a:=by dsimp [a];positivity
  have ha1:a≤1:=by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hd
  have h1:∑ j:Fin d,∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|≤(d:ℝ≥0∞):=by
    calc
      _≤∑ _j:Fin d,(1:ℝ≥0∞):=Finset.sum_le_sum fun i _=>
        cubeInput_L1_le_one (hq i) hM (hb i) ((Finset.single_le_sum (fun j _=>integral_nonneg fun y=>sq_nonneg (q j y)) (Finset.mem_univ i)).trans hE)
      _=_:=by simp
  have hSmall:=cube_small_exterior_budget q hq hM hb h1
  have hTotalEnergy:∑ i:Fin d,cubeUniformEnergy (q i)≤1:=by
    have H:∀ i:Fin d,cubeUniformEnergy (q i)=ENNReal.ofReal (∫ y,(q i y)^2 ∂cubeProb d):=fun i=>cubeUniformEnergy_eq (hq i) hM (hb i)
    simp_rw [H]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg fun y=>sq_nonneg (q i y))]
    exact (ENNReal.ofReal_le_ofReal hE).trans_eq ENNReal.ofReal_one
  have hMiddle:∫⁻ t in Ioc a 1,F t≤(ENNReal.ofReal (Real.log ((d:ℝ)^3)))^((1:ℝ)/2)*
       (((1/2:ℝ≥0∞)+intervalHardyConstant))^((1:ℝ)/2):=by
    have H:=cubeDivergence_middle_budget ha ha1 q hq hM hb
    have hA:1/a=(d:ℝ)^3:=by dsimp [a];rw [one_div,inv_inv]
    rw [hA] at H
    apply le_trans ?_ (H.trans ?_)
    · apply lintegral_mono
      intro t
      exact mul_le_mul_left' (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    · apply mul_le_mul_left'
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact (mul_le_mul_left' hTotalEnergy _).trans_eq (mul_one _)
  have hLarge:∫⁻ t in Ioi (1:ℝ),F t≤ENNReal.ofReal 4:=by
    apply le_trans _ (cubeDivergence_large_budget q hq hM hb hzero |>.trans ?_)
    · apply lintegral_mono
      intro t
      exact mul_le_mul_left' (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    · apply ENNReal.ofReal_le_ofReal
      have H:=Real.sqrt_le_sqrt hE
      rw [Real.sqrt_one] at H
      linarith
  have hEq:Ioi (0:ℝ)=(Ioc 0 a∪Ioc a 1)∪Ioi 1:=by
    ext t; simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Ioc];constructor
    · intro ht
      by_cases h:t≤a
      · exact Or.inl (Or.inl ⟨ht,h⟩)
      · by_cases h':t≤1
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h,h'⟩)
        · exact Or.inr (lt_of_not_ge h')
    · intro h;rcases h with (h|h)|h
      · exact h.1
      · exact ha.trans h.1
      · exact zero_lt_one.trans h
  change (∫⁻ t in Ioi (0:ℝ),F t)≤_
  rw [hEq]
  exact (lintegral_union_le _ _ _).trans (add_le_add
    ((lintegral_union_le _ _ _).trans (add_le_add hSmall hMiddle)) hLarge)

end
end R248.Actual
