import Caloric.ActualSelectionRetained
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Literal source selection scales, their bracketing of all sufficiently
small radii, and deterministic conversion of retained stage estimates
to the logarithmic parabolic Hausdorff gauge. The input is the actual
retained sample set from ActualSelectionRetained, not a guessed limit law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

def selectionRadius (ρ:ℝ)(j:ℕ):ℝ:=((j+1:ℕ):ℝ)^16*ρ^j

lemma selectionRadius_pos {ρ:ℝ}(hρ:0<ρ)(j:ℕ):0<selectionRadius ρ j:=by
  unfold selectionRadius;positivity

lemma selectionRadius_ratio {ρ:ℝ}(hρ:0<ρ)(j:ℕ):ρ*selectionRadius ρ j≤selectionRadius ρ (j+1):=by
  unfold selectionRadius
  rw [pow_succ]
  have hJ:((j+1:ℕ):ℝ)^16≤((j+1+1:ℕ):ℝ)^16:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (j+1)) _
  calc
    _=(((j+1:ℕ):ℝ)^16)*(ρ^j*ρ) := by ring
    _≤_ := mul_le_mul_of_nonneg_right hJ (by positivity)

lemma selectionRadius_exponential {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    let c:=-(log ρ)/2
    0<c ∧ ∀ᶠ j in atTop,selectionRadius ρ j≤exp (-c*((j+1:ℕ):ℝ)) := by
  dsimp
  let c:=-(log ρ)/2
  have hc:0<c:=by unfold c;exact div_pos (neg_pos.mpr (log_neg hρ hρ1)) (by norm_num)
  refine ⟨hc,?_⟩
  have hTnat:Tendsto (fun j:ℕ=>((j+1:ℕ):ℝ)) atTop atTop:=by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [(Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop)) a] with j hj
    push_cast
    linarith
  have hT:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (16:ℝ) c hc).comp hTnat
  have hT':Tendsto (fun j:ℕ=>((j+1:ℕ):ℝ)^16*exp (-c*((j+1:ℕ):ℝ))) atTop (𝓝 0) := by
    convert hT using 1
    funext j
    dsimp only [Function.comp_def]
    rw [show (16:ℝ)=((16:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hEv := hT'.eventually (Iio_mem_nhds (exp_pos (-2*c)))
  filter_upwards [hEv] with j hj
  have hLog:log ρ= -2*c := by unfold c;ring
  have hPow:ρ^j=exp ((j:ℝ)*(-2*c)):=by
    rw [←hLog,Real.exp_nat_mul,Real.exp_log hρ]
  have hEq:selectionRadius ρ j=((((j+1:ℕ):ℝ)^16)*exp (-c*((j+1:ℕ):ℝ)))*exp (2*c)*exp (-c*((j+1:ℕ):ℝ)):=by
    unfold selectionRadius
    rw [hPow,mul_assoc,mul_assoc,←exp_add,←exp_add]
    congr 2
    push_cast;ring
  rw [hEq]
  have hM:=mul_le_mul_of_nonneg_right (show (((j+1:ℕ):ℝ)^16)*exp (-c*((j+1:ℕ):ℝ))≤exp (-2*c) from hj.le) (exp_pos (2*c)).le
  have hOne:exp (-2*c)*exp (2*c)=1:=by rw [←exp_add,show -2*c+2*c=0 by ring,exp_zero]
  rw [hOne] at hM
  simpa using mul_le_mul_of_nonneg_right hM (exp_pos _).le

lemma selectionRadius_tendsto {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    Tendsto (selectionRadius ρ) atTop (𝓝 0) := by
  obtain ⟨hc,hE⟩:=selectionRadius_exponential hρ hρ1
  let c:=-(log ρ)/2
  have hTnat:Tendsto (fun j:ℕ=>((j+1:ℕ):ℝ)) atTop atTop:=by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [(Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop)) a] with j hj
    push_cast
    linarith
  have hTc:Tendsto (fun j:ℕ=>c*((j+1:ℕ):ℝ)) atTop atTop:=hTnat.const_mul_atTop hc
  have hT: Tendsto (fun j:ℕ=>exp (-c*((j+1:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hTc)
  exact squeeze_zero' (Eventually.of_forall fun j=>(selectionRadius_pos hρ j).le) hE hT

/-- Least crossing index works even without global monotonicity of the
polynomially distorted scale sequence. -/
theorem actual_selection_radius_bracket {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(N:ℕ){r:ℝ}(hr:0<r)
    (hrN:2*r≤selectionRadius ρ N):∃j≥N,selectionRadius ρ (j+1)<2*r∧2*r≤selectionRadius ρ j∧selectionRadius ρ j≤2*r/ρ := by
  obtain ⟨M,hM⟩:=eventually_atTop.mp ((selectionRadius_tendsto hρ hρ1).eventually (Iio_mem_nhds (by positivity :0<2*r)))
  have hex:∃k:ℕ,selectionRadius ρ (N+k+1)<2*r:=⟨M, hM _ (by omega)⟩
  let k:=Nat.find hex
  have hNext:=Nat.find_spec hex
  have hNow:2*r≤selectionRadius ρ (N+k):=by
    by_cases h:k=0
    · simpa [h] using hrN
    · by_contra! hBad
      have hk:0<k:=Nat.pos_of_ne_zero h
      have hPre:selectionRadius ρ (N+(k-1)+1)<2*r:=by
        rwa [show N+(k-1)+1=N+k by omega]
      have hMin:Nat.find hex≤k-1:=Nat.find_min' hex hPre
      change k≤k-1 at hMin
      omega
  have hUpper:selectionRadius ρ (N+k)≤2*r/ρ:=by
    apply (le_div_iff₀ hρ).2
    rw [mul_comm]
    exact (selectionRadius_ratio hρ _).trans hNext.le
  exact ⟨N+k,by omega,hNext,hNow,hUpper⟩

lemma actual_selection_gauge_scalar {ρ r s A c:ℝ}(hρ:0<ρ)(hr:0<r)(hr1:r≤1)
    (hs:0≤s)(hA:0≤A)(hc:0<c)(j:ℕ)
    (hR:2*r≤selectionRadius ρ j)(hRU:selectionRadius ρ j≤2*r/ρ)
    (hExp:selectionRadius ρ j≤exp (-c*((j+1:ℕ):ℝ))):
    ((j+1:ℕ):ℝ)^A*(selectionRadius ρ j)^s≤
      (c⁻¹)^A*(2/ρ)^s*(r^s*(log (exp 1/r))^A) := by
  have hLog:=log_le_log (by positivity :0<2*r) (hR.trans hExp)
  rw [log_exp,log_mul (by norm_num : (2:ℝ)≠0) hr.ne'] at hLog
  have hGaugeLog:log (exp 1/r)=1-log r := by rw [log_div (exp_pos _).ne' hr.ne',log_exp]
  have hJ:((j+1:ℕ):ℝ)≤c⁻¹*log (exp 1/r) := by
    rw [hGaugeLog,inv_mul_eq_div]
    apply (le_div_iff₀ hc).2
    linarith [log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hK:selectionRadius ρ j≤(2/ρ)*r:=hRU.trans_eq (by ring)
  have hM:=mul_le_mul (rpow_le_rpow (by positivity) hJ hA)
    (rpow_le_rpow (selectionRadius_pos hρ j).le hK hs) (rpow_nonneg (selectionRadius_pos hρ j).le _)
    (rpow_nonneg (le_trans (by positivity : 0≤((j+1:ℕ):ℝ)) hJ) _)
  apply hM.trans_eq
  rw [mul_rpow (by positivity) (show 0≤log (exp 1/r) from by rw [hGaugeLog];linarith [log_nonpos hr.le hr1]),
    mul_rpow (by positivity) hr.le]
  ring

/-- The precise logarithmic gauge of the selected pushforward sublaw,
for every center and all sufficiently small radii. The first-stage
ball control and closeness are part of the actual retained events. -/
theorem actual_selection_retained_gauge {X Y:Type*}[MeasurableSpace X][PseudoMetricSpace Y]
    [MeasurableSpace Y][BorelSpace Y][SecondCountableTopology Y](μ:Measure X)[IsFiniteMeasure μ]
    (Z:ℕ→X→Y)(Zlim:X→Y)(W:ℕ→Set X)(hZ:∀j,Measurable (Z j))(hZlim:Measurable Zlim)
    (hW:∀j,MeasurableSet (W j)){ρ s A:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(hs:0≤s)(hA:0≤A)(N:ℕ):
    let G(j:ℕ):Set X:=selectionStageGood μ (Z j) Zlim (W j) (selectionRadius ρ j)
      (ENNReal.ofReal (((j+1:ℕ):ℝ)^A*(selectionRadius ρ j)^s))
    let σ:=Measure.map Zlim (μ.restrict (selectionRetained G N))
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z:Y,∀ r : ℝ, 0 < r → r < δ → σ (ball z r)≤ENNReal.ofReal (C*(r^s*(log (exp 1/r))^A)) := by
  dsimp
  let G(j:ℕ):Set X:=selectionStageGood μ (Z j) Zlim (W j) (selectionRadius ρ j)
      (ENNReal.ofReal (((j+1:ℕ):ℝ)^A*(selectionRadius ρ j)^s))
  let σ:=Measure.map Zlim (μ.restrict (selectionRetained G N))
  let c:=-(log ρ)/2
  obtain ⟨hc,hE⟩:=selectionRadius_exponential hρ hρ1
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hE
  let M:=max N J
  let C:=(c⁻¹)^A*(2/ρ)^s
  let δ:=min 1 (selectionRadius ρ M/2)
  have hδ:0<δ := lt_min (by norm_num) (div_pos (selectionRadius_pos hρ _) (by norm_num))
  change ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z:Y,∀ r : ℝ, 0 < r → r < δ → σ (ball z r)≤_
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,δ,hδ,?_⟩
  intro z r hr hrδ
  have hr1:r≤1 := hrδ.le.trans (min_le_left _ _)
  have hrM:2*r≤selectionRadius ρ M:=by linarith [hrδ.le.trans (min_le_right (1:ℝ) (selectionRadius ρ M/2))]
  obtain ⟨j,hMj,_,hR,hRU⟩:=actual_selection_radius_bracket hρ hρ1 M hr hrM
  have hNj:N≤j:=(le_max_left N J).trans hMj
  have hJj:J≤j:=(le_max_right N J).trans hMj
  have hGood:selectionRetained G N⊆G j:=selectionRetained_subset hNj
  have hG:∀j,MeasurableSet (G j):=fun j=>selectionStageGood_measurable μ (hZ j) hZlim (hW j) _ _
  have hRet:=selectionRetained_measurable hG N
  apply (actual_retained_limit_ball_bound μ (hZ j) hZlim (hW j) hRet
    (selectionRadius_pos hρ j) hr hR hGood z).trans
  exact ENNReal.ofReal_le_ofReal (actual_selection_gauge_scalar hρ hr hr1 hs hA hc j hR hRU (hJ j hJj))

end Caloric.Actual
