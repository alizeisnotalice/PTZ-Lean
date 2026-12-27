import Caloric.ActualCycleEntropyGain
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Literal expected cycle Taylor budget 1024+6·27, for all
0≤θ≤1/4 as used in the original theorem. The singular early interval
is integrated rather than a pointwise bounded density assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral

def pairCyclePower (θ:ℝ) (p:PalmAge) :=
  (actualPairClosedOutput p.1 0 false p.2).toReal^(1+θ)+
    (actualPairClosedOutput p.1 0 true p.2).toReal^(1+θ)

def pairCycleTaylorEnvelope (p:PalmAge) : ℝ :=
  (if p.2∈Ioo (0:ℝ) 1 then 128*p.2^(-7/8:ℝ) else 0)+6

lemma pairCyclePower_measurable (θ:ℝ) : Measurable (pairCyclePower θ) := by
  unfold pairCyclePower
  exact ((ENNReal.measurable_toReal.comp (actualPairClosedOutput_measurable 0 false)).pow_const _).add
    ((ENNReal.measurable_toReal.comp (actualPairClosedOutput_measurable 0 true)).pow_const _)

lemma pairCyclePower_nonneg (θ:ℝ) (p:PalmAge) : 0≤pairCyclePower θ p := by
  unfold pairCyclePower; positivity

lemma pairCycleTaylorEnvelope_measurable : Measurable pairCycleTaylorEnvelope := by
  let S:Set PalmAge:=Prod.snd ⁻¹' Ioo (0:ℝ) 1
  have hS:MeasurableSet S:=measurable_snd measurableSet_Ioo
  let A(p:PalmAge):ℝ:=128*p.2^(-7/8:ℝ)
  have hP:Measurable (fun p:PalmAge=>p.2^(-7/8:ℝ)):=
    (show Measurable (fun p:PalmAge=>p.2) from measurable_snd).pow_const (-7/8:ℝ)
  have hA:Measurable A:=(measurable_const : Measurable (fun _:PalmAge=>(128:ℝ))).mul hP
  exact (Measurable.ite hS hA measurable_const).add measurable_const

lemma pairCycleTaylorEnvelope_nonneg (p:PalmAge) : 0≤pairCycleTaylorEnvelope p := by
  unfold pairCycleTaylorEnvelope
  split_ifs with h
  · have hp:=h.1
    positivity
  · norm_num

lemma entropyTaylor_early_common {r u s:ℝ} (hr:0<r) (hr1:r≤1) (hu:0≤u)
    (hU:u≤2/√r) (hs0:0≤s) (hs1:s≤1/4) : u^(1+s)*log u^2≤64*r^(-7/8:ℝ) := by
  have hR:1≤r^(-7/8:ℝ) := by
    have he := rpow_le_rpow_of_nonpos hr hr1 (by norm_num : (-7/8:ℝ)≤0)
    simpa using he
  by_cases h:u≤1
  · exact (entropyTaylor_second_bound hu hs0 hs1).trans (by simp [entropyTaylorEnvelope,h];linarith)
  · have hT := entropyTaylor_second_bound hu hs0 hs1
    rw [entropyTaylorEnvelope,if_neg h] at hT
    have hU' := rpow_le_rpow hu hU (by norm_num : (0:ℝ)≤7/4)
    have hE : (2/√r)^(7/4:ℝ)=(2:ℝ)^(7/4:ℝ)*r^(-7/8:ℝ) := by
      rw [div_eq_mul_inv,Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow (sqrt_nonneg _),sqrt_eq_rpow,
        ←Real.rpow_mul hr.le,←Real.rpow_neg hr.le]
      congr 1 <;> ring
    have h2:(2:ℝ)^(7/4:ℝ)≤4 := by
      calc
        _≤(2:ℝ)^(2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _=4 := by norm_num
    rw [hE] at hU'
    have hUp := hU'.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    linarith [hT]

lemma pairCycleTaylor_AE {θ:ℝ} (hθ0:0≤θ) (hθ1:θ≤1/4) :
    ∀ᵐ p∂pairCycleMeasure,pairCyclePower θ p≤pairCyclePower 0 p+
      θ*pairEntropyOnCycle p+(θ^2/2)*pairCycleTaylorEnvelope p := by
  have hAE : ∀ᵐ p∂pairAgeProduct,
      ∀side:Bool,0<p.2→
        (p.2<1→actualPairClosedOutput p.1 0 side p.2≤ENNReal.ofReal (2/√p.2)) := by
    let P (side:Bool)(p:PalmAge):Prop:=0<p.2→p.2<1→actualPairClosedOutput p.1 0 side p.2≤ENNReal.ofReal (2/√p.2)
    have hM (side:Bool):MeasurableSet {p:PalmAge|P side p}:=by
      classical
      have he:{p:PalmAge|P side p}={p:PalmAge|¬0<p.2}∪({p:PalmAge|¬p.2<1}∪
        {p:PalmAge|actualPairClosedOutput p.1 0 side p.2≤ENNReal.ofReal (2/√p.2)}):=by
        ext p;simp only [P,Set.mem_setOf_eq,Set.mem_union];tauto
      rw [he]
      exact (measurableSet_lt (measurable_const : Measurable (fun _:PalmAge=>(0:ℝ))) measurable_snd).compl.union
        ((measurableSet_lt measurable_snd (measurable_const : Measurable (fun _:PalmAge=>(1:ℝ)))).compl.union
          (measurableSet_le (actualPairClosedOutput_measurable 0 side) (by fun_prop)))
    have hB:MeasurableSet {p:PalmAge|∀side:Bool,P side p}:=by
      have he:{p:PalmAge|∀side:Bool,P side p}={p:PalmAge|P false p}∩{p:PalmAge|P true p}:=by
        ext p;simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Bool.forall_bool] <;> tauto
      rw [he];exact (hM false).inter (hM true)
    unfold pairAgeProduct
    apply (Measure.ae_prod_iff_ae_ae hB).2
    apply ae_of_all
    intro ω
    filter_upwards [actual_closed_output_small_caps] with r hr side h0 h1
    exact (hr h0 ω side).1 h1.le
  filter_upwards [ae_mono Measure.restrict_le_self hAE,pairCycle_age_AE] with p hC hp
  let u (side:Bool):ℝ := (actualPairClosedOutput p.1 0 side p.2).toReal
  have hu (side:Bool):0≤u side:=ENNReal.toReal_nonneg
  have hPos : 0<p.2:=hp.1
  have hF (side:Bool):∀t∈Icc (0:ℝ) θ,u side^(1+t)*log (u side)^2≤
      (if p.2∈Ioo (0:ℝ) 1 then 64*p.2^(-7/8:ℝ) else 3) := by
    intro t ht
    by_cases h:p.2<1
    · rw [if_pos ⟨hPos,h⟩]
      have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC side hPos h)
      rw [ENNReal.toReal_ofReal (by positivity)] at hB
      exact entropyTaylor_early_common hPos h.le (hu side) hB ht.1 (ht.2.trans hθ1)
    · rw [if_neg (fun hmem=>h hmem.2)]
      have hB := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)≠⊤)
        (actual_closed_output_late_cap p.1 side (le_of_not_gt h))
      norm_num at hB
      exact entropyTaylor_late (hu side) hB ht.1 (ht.2.trans hθ1)
  let B:ℝ := if p.2∈Ioo (0:ℝ) 1 then 64*p.2^(-7/8:ℝ) else 3
  have hB:0≤B:=by unfold B; split_ifs <;> positivity
  have h0 := actual_entropy_Taylor_of_bound (hu false) hθ0 hB (hF false)
  have h1 := actual_entropy_Taylor_of_bound (hu true) hθ0 hB (hF true)
  have hBpair : B+B≤pairCycleTaylorEnvelope p := by
    unfold B pairCycleTaylorEnvelope
    split_ifs <;> linarith
  unfold pairCyclePower pairEntropyOnCycle actualClosedPairEntropy scalarEntropy
  simp only [add_zero,Real.rpow_one]
  change u false^(1+θ)+u true^(1+θ)≤_
  nlinarith [mul_le_mul_of_nonneg_left hBpair (by positivity : 0≤θ^2/2)]

end Caloric.Actual
