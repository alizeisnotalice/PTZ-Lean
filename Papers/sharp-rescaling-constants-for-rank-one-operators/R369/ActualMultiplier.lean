import R369.ActualSynthesis
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma series_factors_lt (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) {L:ℝ}
    (h:seriesCost m ψ φ<ENNReal.ofReal L):
    ∃ α β:ℕ→𝕜,(∀ i,α i*star (β i)=m i) ∧
      seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)≤ENNReal.ofReal L ∧
      seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)≤ENNReal.ofReal L:=by
  obtain ⟨z,⟨α,β,hfac,rfl⟩,hz⟩:=sInf_lt_iff.mp h
  exact ⟨α,β,hfac,(le_max_left _ _).trans hz.le,(le_max_right _ _).trans hz.le⟩

lemma finite_series_bound (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤):
    ∃ L:ℝ,0<L ∧ seriesCost m ψ φ<ENNReal.ofReal L:=by
  refine ⟨(seriesCost m ψ φ).toReal+1,by positivity,?_⟩
  nth_rw 1 [←ENNReal.ofReal_toReal h.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

theorem actual_multiplier_summability [CompleteSpace F]
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1) (x:E):
    Summable (fun i=>z i • rankOne (m i) (ψ i) (φ i) x):=by
  obtain ⟨L,hL,hC⟩:=finite_series_bound m ψ φ h
  obtain ⟨α,β,hfac,hA,hB⟩:=series_factors_lt m ψ φ hC
  exact factored_multiplier_summable m ψ φ α β hfac hL.le hA hB z hz x

theorem actual_multiplier_bound [CompleteSpace F]
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) {L:ℝ} (hL:0≤L)
    (h:seriesCost m ψ φ<ENNReal.ofReal L)
    (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1) (x:E):
    ‖∑' i,z i • rankOne (m i) (ψ i) (φ i) x‖≤L*‖x‖:=by
  obtain ⟨α,β,hfac,hA,hB⟩:=series_factors_lt m ψ φ h
  have H:=factor_multiplier_norm_bound m ψ φ α β hfac hL hA z hz x hB
  have hF:=bessel_square_tsum (𝕜:=𝕜) (fun i=>β i • ψ i) hL hB x
  apply H.trans
  calc
    _≤Real.sqrt L*Real.sqrt (L*‖x‖^2):=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _)
    _=L*‖x‖:=by rw [Real.sqrt_mul hL,Real.sqrt_sq (norm_nonneg _),←mul_assoc,Real.mul_self_sqrt hL]

/-- The actual rank-one countable operator on the original Hilbert spaces
for bounded coefficients; not a formalized abstract surrogate. -/
def actualMultiplier [CompleteSpace F] (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F)
    (h:seriesCost m ψ φ<⊤) (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1):E→L[𝕜]F:=by
  let T:E→ₗ[𝕜]F:=
    {toFun:=fun x=>∑' i,z i • rankOne (m i) (ψ i) (φ i) x
     map_add':=by
       intro x y
       simp only [map_add,smul_add]
       exact (actual_multiplier_summability m ψ φ h z hz x).tsum_add (actual_multiplier_summability m ψ φ h z hz y)
     map_smul':=by
       intro c x
       simp only [map_smul,smul_smul]
       have hEq (i:ℕ): (z i*c) • rankOne (m i) (ψ i) (φ i) x=
         c • (z i • rankOne (m i) (ψ i) (φ i) x):=by rw [smul_smul,mul_comm]
       simp_rw [hEq]
       exact ((actual_multiplier_summability m ψ φ h z hz x).hasSum.const_smul c).tsum_eq }
  let L:=(finite_series_bound m ψ φ h).choose
  have hL:0<L ∧ seriesCost m ψ φ<ENNReal.ofReal L:=(finite_series_bound m ψ φ h).choose_spec
  exact T.mkContinuous L (actual_multiplier_bound m ψ φ hL.1.le hL.2 z hz)

lemma actualMultiplier_apply [CompleteSpace F] (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F)
    (h:seriesCost m ψ φ<⊤) (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1) (x:E):
    actualMultiplier m ψ φ h z hz x=∑' i,z i • rankOne (m i) (ψ i) (φ i) x:=by
  rfl

lemma actualMultiplier_norm_le [CompleteSpace F] (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F)
    (h:seriesCost m ψ φ<⊤) (z:ℕ→𝕜) (hz:∀ i,‖z i‖≤1):
    ENNReal.ofReal ‖actualMultiplier m ψ φ h z hz‖≤seriesCost m ψ φ:=by
  let C:ℝ:=(seriesCost m ψ φ).toReal
  have hEq:ENNReal.ofReal C=seriesCost m ψ φ:=ENNReal.ofReal_toReal h.ne
  rw [←hEq]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro ε hε
  have hC:seriesCost m ψ φ<ENNReal.ofReal (C+ε):=by
    rw [←hEq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [actualMultiplier_apply]
  exact actual_multiplier_bound m ψ φ (by positivity) hC z hz x

end
end R369.Actual
