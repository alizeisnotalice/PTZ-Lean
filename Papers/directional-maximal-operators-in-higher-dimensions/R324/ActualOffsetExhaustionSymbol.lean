import R324.ActualSummedOffsetJumpL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def centeredOffsets (n:ℕ):Finset ℤ:=
  (Finset.range (2*n+1)).image (fun k:ℕ=>(n:ℤ)-(k:ℤ))
lemma centeredOffsets_nonempty (n:ℕ):(centeredOffsets n).Nonempty:=by
  unfold centeredOffsets
  exact ⟨n,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩⟩
lemma heatDiff_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑k∈Finset.range n,heatPhiDiff (j+(k:ℤ)) ξ=heatPhi j ξ-heatPhi (j+(n:ℤ)) ξ:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,heatPhiDiff]
    push_cast
    ring_nf
lemma centeredOffsets_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,heatPhiDiff (j-h) ξ=heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  unfold centeredOffsets
  rw [Finset.sum_image (fun a _ b _ he=>by omega)]
  have he:∀k:ℕ,j-((n:ℤ)-(k:ℤ))=j-(n:ℤ)+(k:ℤ):=by intro k;ring
  simp_rw [he]
  rw [heatDiff_telescopes]
  push_cast
  congr 2
  ring
lemma centeredOffsets_prefactor_nonneg (j:ℤ)(n:ℕ)(ξ:Plane):
    0≤heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  rw [←centeredOffsets_telescopes]
  exact Finset.sum_nonneg (fun h _=>heatPhiDiff_nonneg _ _)
lemma centeredOffsets_prefactor_le_one (j:ℤ)(n:ℕ)(ξ:Plane):
    heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ≤1:=
  (sub_le_self _ (heatPhi_pos _ _).le).trans (heatPhi_le_one _ _)

lemma heatPhi_left_tendsto (j:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ) atTop (𝓝 1):=by
  have he:∀n:ℕ,frequencySize (j-(n:ℤ)) ξ=frequencySize j ξ*((2:ℝ)⁻¹)^n:=by
    intro n
    rw [frequencySize_from_center _ j ξ,show j-(n:ℤ)-j=-(n:ℤ) by ring,zpow_neg,zpow_natCast,inv_pow,mul_comm]
  have ht:Tendsto (fun n:ℕ=>frequencySize (j-(n:ℤ)) ξ) atTop (𝓝 0):=by
    simp_rw [he]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num: (2:ℝ)⁻¹<1)).const_mul (frequencySize j ξ)
  have h:Continuous (fun t:ℝ=>Real.exp (-t^2/2)):=by fun_prop
  simpa [heatPhi] using (h.continuousAt.tendsto.comp ht)

lemma heatPhi_right_tendsto (j:ℤ){ξ:Plane}(hξ:ξ≠0):
    Tendsto (fun n:ℕ=>heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 0):=by
  have hc:0<frequencySize (j+1) ξ:=by unfold frequencySize;exact mul_pos (zpow_pos (by norm_num) _) (mul_pos (by positivity) (norm_pos_iff.mpr hξ))
  have he:∀n:ℕ,frequencySize (j+(n:ℤ)+1) ξ=frequencySize (j+1) ξ*(2:ℝ)^n:=by
    intro n
    rw [frequencySize_from_center _ (j+1) ξ,show j+(n:ℤ)+1-(j+1)=(n:ℤ) by ring,zpow_natCast,mul_comm]
  have hB:∀n:ℕ,heatPhi (j+(n:ℤ)+1) ξ≤(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n):=by
    intro n
    refine (heatPhi_high _ (norm_pos_iff.mpr hξ)).trans_eq ?_
    rw [he,mul_pow,pow_mul,inv_pow,inv_pow]
    rw [←pow_mul,←pow_mul,mul_comm 2 n]
    field_simp <;> ring
  have ht:Tendsto (fun n:ℕ=>(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n)) atTop (𝓝 0):=by
    simp_rw [pow_mul,←pow_mul]
    have hh:Tendsto (fun n:ℕ=>(((2:ℝ)⁻¹)^2)^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_mul] using hh.const_mul (2/(frequencySize (j+1) ξ)^2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n=>(heatPhi_pos _ _).le) hB

lemma actual_summedOffset_symbol_eq (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ=
    ∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ*
      ((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℂ):=by
  unfold localizedTailSymbol localizedAnnularSymbol
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Complex.ofReal_sum,centeredOffsets_telescopes,Complex.ofReal_sub]

lemma actual_summedOffset_symbol_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ) atTop
      (𝓝 (∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)):=by
  simp_rw [actual_summedOffset_symbol_eq]
  apply tendsto_finset_sum
  intro j hj
  by_cases hξ:ξ=0
  · subst ξ
    have hz:=annularSymbol_at_zero hmK hK hZero ((2:ℝ)^j)
    simp [hz]
  · have ht: Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
      simpa using (heatPhi_left_tendsto j ξ).sub (heatPhi_right_tendsto j hξ)
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using hh.const_mul (actualAnnularSymbol K ((2:ℝ)^j) ξ)
end
end R324
