import R324.ActualWeightedJumpAverage
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

/-- Actual arbitrary finite sum of families with nonuniform L² jump budgets.
The nonlinear jump quasi-seminorm incurs a single universal loss, not a
loss depending on the number of summands. -/
theorem actual_finite_weighted_sum_jump_L2 (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι]
    (a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {lam:ℝ}(hlam:0<lam)
    (hJump:∀j u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,(finiteJumpCount (a j x) u:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal ((w j)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*H^2):=by
  letI:MeasurableSpace ι:=⊤
  letI:DiscreteMeasurableSpace ι:=⟨fun _=>trivial⟩
  let ν:Measure ι:=Measure.count
  have hM:∀i,Measurable (fun z:ι×X=>a z.1 z.2 i):=by
    intro i
    exact (measurable_from_prod_countable (f:=fun z:X×ι=>a z.2 z.1 i) (fun j=>ha j i)).comp measurable_swap
  have hI:∀x i,Integrable (fun j=>a j x i) ν:=by
    intro x i
    exact Integrable.of_finite
  have hInt:∫⁻j,ENNReal.ofReal (w j) ∂ν=ENNReal.ofReal H:=by
    rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum]
  have hJ:∀ᵐ j ∂ν,∀u,0<u→positiveMoment μ 1 (fun x=>(finiteJumpCount (a j x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w j/u)^(2*min 1 (1:ℝ))):=by
    apply Eventually.of_forall
    intro j u hu
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two]
    have h:=hJump j u hu
    have he:ENNReal.ofReal (u^2)*ENNReal.ofReal ((w j/u)^2)=ENNReal.ofReal ((w j)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    rw [←he] at h
    exact (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0<u^2 by positivity))) ENNReal.ofReal_ne_top).1 h
  have h := actual_weighted_finite_jump_average μ ν (fun z=>a z.1 z.2) hM hI w (measurable_of_countable _) hw H hH hInt (r:=1) (s:=1) (lam:=lam/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hJ
  have he:∀x i,(∫j,a j x i ∂ν)=∑j,a j x i:=fun x i=>integral_count _
  simp_rw [he,show 4*(lam/4)=lam by ring] at h
  simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two] at h
  have hGeo:geometricJumpFactor 1 1=3:=by
    unfold geometricJumpFactor
    have he:(1-2:ℝ)*min 1 1=(-1:ℝ):=by norm_num
    simp_rw [he,Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
    rw [ENNReal.tsum_geometric]
    norm_num
  rw [hGeo] at h
  refine (mul_le_mul_left' h (ENNReal.ofReal (lam^2))).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp <;> ring
end
end R324
