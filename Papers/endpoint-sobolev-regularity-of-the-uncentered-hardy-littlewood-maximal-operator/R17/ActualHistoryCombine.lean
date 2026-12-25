import R17.GridHistoryReceiver
import R17.ActualSpatialWeights

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma ofReal_integral_le_lintegral_nonneg {f:X d→ℝ} (hf:∀x,0≤f x):
    ENNReal.ofReal (∫x,f x ∂volume)≤∫⁻x,ENNReal.ofReal (f x) ∂volume:=by
  by_cases hI:Integrable f volume
  · rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hf)]
  · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le _

/-- Actual integrated baseline and signed-increment derivative costs
are bounded by the common genuine past-decay weight, using the
already proved actual R/T history bound. -/
theorem gridHistory_spatial_integrals_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0<s k)
    (hhalf:∀k,s (k+1)=s k/2) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a) (hu0:∀a,0<a.1.val→u a=0)
    (hum:∑a,u a=1) (H:ℕ→X d→ℝ) (v:ℕ→X d→ℝ) (hv:∀k x,0≤v k x)
    {R:ℝ} (hR:0≤R)
    (hbudget:(∑k∈range (N+1),∫⁻x,ENNReal.ofReal
      (gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u) k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∫x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
    (∑k∈range (N+1),∫x,v k x*runDerivativeRate N P u k x ∂volume)≤R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let A:=fun k (x:X d)=>runStartRate N P u k x*‖gradient (H k) x‖
  let B:=fun k (x:X d)=>v k x*runDerivativeRate N P u k x
  let W:=gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u)
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (hs k) τ z₀ lab _ _ _ i j
  have hstart:∀k x,0 ≤ runStartRate N P u k x:=fun k x=>sum_nonneg fun i _=>
    (spatialRunMass_bounds N P u hu hum hP k (timeTag N k) i x).1
  have hder:∀k x,0 ≤ runDerivativeRate N P u k x:=fun k x=>sum_nonneg fun i _=>sum_nonneg fun n _=>norm_nonneg _
  have hA:∀k x,0 ≤ A k x:=fun k x=>mul_nonneg (hstart k x) (norm_nonneg _)
  have hB:∀k x,0 ≤ B k x:=fun k x=>mul_nonneg (hv k x) (hder k x)
  have hmA:∀k,Measurable (A k):=by
    intro k
    unfold A runStartRate
    apply Measurable.mul
    · apply Finset.measurable_sum
      intro i _
      obtain ⟨K,hK⟩:=spatialRunMass_lipschitz N P u hu hum hP hPL k (timeTag N k) i
      exact hK.continuous.measurable
    · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  have hloc:∀k∈range (N+1),ENNReal.ofReal ((∫x,A k x ∂volume)+(∫x,B k x ∂volume))≤
      ∫⁻x,ENNReal.ofReal (W k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume:=by
    intro k hk
    rw [ENNReal.ofReal_add (integral_nonneg (hA k)) (integral_nonneg (hB k))]
    refine (add_le_add (ofReal_integral_le_lintegral_nonneg (hA k)) (ofReal_integral_le_lintegral_nonneg (hB k))).trans ?_
    rw [←lintegral_add_left (hmA k).ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [grid_history_rows_ae_diff s hs τ z₀ lab Θ ν] with x hx
    rw [←ENNReal.ofReal_add (hA k x) (hB k x)]
    apply ENNReal.ofReal_le_ofReal
    have Hrt:=grid_history_RT_bound N s hs hhalf hτ z₀ lab Θ ν hν u hu hu0 hum (k:=k)
      (by have H:=mem_range.mp hk;omega) x hx
    have hRT:runStartRate N P u k x+s k*runDerivativeRate N P u k x ≤ W k x:=Hrt
    have h1:runStartRate N P u k x ≤ W k x:= (le_add_of_nonneg_right (mul_nonneg (hs k).le (hder k x))).trans hRT
    have h2:s k*runDerivativeRate N P u k x ≤ W k x:=(le_add_of_nonneg_left (hstart k x)).trans hRT
    have h3:runDerivativeRate N P u k x ≤ W k x/s k:=by
      apply (le_div_iff₀ (hs k)).mpr
      rwa [mul_comm]
    unfold A B
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hh:=mul_le_mul_of_nonneg_left h3 (hv k x)
    exact hh.trans_eq (by ring)
  change (∑k∈range (N+1),∫x,A k x ∂volume)+(∑k∈range (N+1),∫x,B k x ∂volume)≤R
  rw [←sum_add_distrib]
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>add_nonneg (integral_nonneg (hA k)) (integral_nonneg (hB k)))]
  exact (sum_le_sum hloc).trans hbudget

/-- Actual cone-error integrals are paid by the exact label marginal
(the source's ζ); conversion to nonnegative Haar integrals is literal. -/
theorem gridHistory_bad_integrals_bound (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a)
    (hum:∑a,u a=1) (G:ℕ→X d→ℝ) (γ:ℝ) {R:ℝ} (hR:0≤R)
    (hbudget:(∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
      (gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x*
        reverseConeError (lab i) (gradient (G k) x) γ) ∂volume)≤ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∑i:I,∫x,runLabelRate N P u k i x*
      reverseConeError (lab i) (gradient (G k) x) γ ∂volume)≤R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let F:=fun k i x=>runLabelRate N P u k i x*reverseConeError (lab i) (gradient (G k) x) γ
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hF:∀k i x,0 ≤ F k i x:=fun k i x=>mul_nonneg
    (sum_nonneg fun j _=>(spatialRunMass_bounds N P u hu hum hP k j i x).1)
    (reverseConeError_nonneg _ _ _)
  change (∑k∈range (N+1),∑i:I,∫x,F k i x ∂volume)≤R
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun i _=>integral_nonneg (hF k i))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg (hF _ i))]
  refine (sum_le_sum fun k _=>sum_le_sum fun i _=>ofReal_integral_le_lintegral_nonneg (hF k i)).trans ?_
  have he:∀k i x,runLabelRate N P u k i x=gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x:=
    fun k i x=>grid_history_label_eq_marginal N s τ z₀ lab Θ ν u k i x
  unfold F
  simp_rw [he]
  exact hbudget

end
end R17
