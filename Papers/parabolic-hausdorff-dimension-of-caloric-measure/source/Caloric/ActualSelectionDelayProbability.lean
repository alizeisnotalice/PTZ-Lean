import Caloric.ActualSelectionClosePath
import Caloric.ActualSelectionInfiniteDelay
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Probability (rather than expected Laplace defect) of the true
physical residual waiting time beyond the source H² cutoff. This
compares the true time difference on the same path with its actual
Laplace defect; no artificial tail-law or independence is used. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real
set_option maxHeartbeats 1000000

lemma selection_delay_cutoff_markov {X:Type*}[MeasurableSpace X](P:Measure X)
    {D:X→ℝ}(hD:Measurable D){H:ℝ}(hH:0<H):
    P {v|H^2<D v}≤2*(∫⁻v,renewalHazardWeight (D v/H^2)∂P):=by
  let E:Set X:={v|H^2<D v}
  let f(v:X):ℝ≥0∞:=renewalHazardWeight (D v/H^2)
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hD
  have hf:Measurable f:=renewalHazardWeight_measurable.comp (hD.div_const _)
  have hOne:∀v∈E,(1:ℝ≥0∞)≤2*f v:=by
    intro v hv
    change H^2<D v at hv
    have hGt:1<D v/H^2:=(lt_div_iff₀ (sq_pos_of_pos hH)).2 (by simpa using hv)
    have hExp:exp (-(D v/H^2))≤exp (-1):=exp_le_exp.mpr (by linarith)
    have hHalf:exp (-1:ℝ)<1/2:=by
      rw [exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
    unfold f renewalHazardWeight
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _=∫⁻v,E.indicator (fun _=>1) v∂P:=by rw [lintegral_indicator_const hE,one_mul]
    _≤∫⁻v,2*f v∂P:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈E
      · rw [indicator_of_mem hv];exact hOne v hv
      · simp [indicator_of_notMem hv]
    _=2*(∫⁻v,f v∂P):=lintegral_const_mul _ hf

def selectionDelayH (ρ:ℝ)(j:ℕ):ℝ:=((j+1:ℕ):ℝ)^12*ρ^j/16

lemma selectionDelayH_pos {ρ:ℝ}(hρ:0<ρ)(j:ℕ):0<selectionDelayH ρ j:=by
  unfold selectionDelayH;positivity

lemma selectionDelayH_vs_R {ρ:ℝ}(hρ:0<ρ)(j:ℕ):8*selectionDelayH ρ j≤selectionRadius ρ j:=by
  have hj:1≤((j+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos j
  have hp:1≤((j+1:ℕ):ℝ)^4:=one_le_pow₀ hj
  unfold selectionDelayH selectionRadius
  rw [show 16=12+4 by norm_num,pow_add]
  calc
    _≤((j+1:ℕ):ℝ)^12*ρ^j:=by nlinarith [show 0≤((j+1:ℕ):ℝ)^12*ρ^j by positivity]
    _≤((j+1:ℕ):ℝ)^12*((j+1:ℕ):ℝ)^4*ρ^j:=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity)

theorem actual_selection_delay_probability {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)
    (j:ℕ)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (literalSourceStageKernel M (by omega:19≤M) η (j+1) g).fst≪(volume:Measure ℝ)):
    let ρ:=contractRho M
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor ρ
    let H:=selectionDelayH ρ j
    selectionFullLaw η {v|H^2<selectionElapsed B 1 C (j+1) v}≤
      ENNReal.ofReal (4096*√ρ*((j+1:ℕ):ℝ)^(-6:ℝ)):=by
  dsimp
  let ρ:=contractRho M
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor ρ
  let H:=selectionDelayH ρ j
  have hM:19≤M:=by omega
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hH:0<H:=selectionDelayH_pos hρ j
  apply (selection_delay_cutoff_markov (selectionFullLaw η)
      (selectionElapsed_measurable hB (by norm_num) hC (j+1)) hH).trans
  have hI:=actual_selection_infinite_defect hRow η w₀ j hAC hH
  change 2*(∫⁻v,selectionInfiniteDefect B 1 C (j+1) H v∂selectionFullLaw η)≤_
  apply (mul_le_mul_right hI 2).trans
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hj:0<((j+1:ℕ):ℝ):=by positivity
  have he:ρ^(j+1)/H=16*ρ/((j+1:ℕ):ℝ)^12:=by
    unfold H selectionDelayH
    rw [pow_succ]
    field_simp [hρ.ne',hj.ne']
  rw [he,sqrt_div (by positivity),sqrt_mul (by norm_num:0≤(16:ℝ)),show √(16:ℝ)=4 by norm_num,
    show ((j+1:ℕ):ℝ)^12=(((j+1:ℕ):ℝ)^6)^2 by ring,sqrt_sq (by positivity),
    show (-6:ℝ)= -(6:ℝ) by ring,rpow_neg hj.le]
  dsimp [ρ]
  ring_nf
  norm_num [Real.rpow_ofNat,inv_pow]

end Caloric.Actual
