import R411.SmoothChartReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem actualCountableFamily_bound_from_finite {n : ℕ} {Q : Type*} [Countable Q]
    (F : Q→ActualL2 n) (K : ℝ≥0∞)
    (h : ∀ S : Finset Q,actualOutputLp 2 (actualFamilyMax (fun a : {a : Q //a∈S}=>F a.val))≤K) :
    actualOutputLp 2 (actualFamilyMax F)≤K := by
  let g (S : Finset Q) := actualFamilyMax (fun a : {a : Q //a∈S}=>F a.val)
  let G (S : Finset Q) (x : DVec n) := (g S x)^2
  have hdir : Directed (·≤·) G := by
    intro S T
    refine ⟨S∪T,?_,?_⟩
    · intro x
      apply pow_le_pow_left'
      unfold g actualFamilyMax
      apply iSup_le
      intro a
      exact le_iSup (fun a : {a : Q //a∈S∪T}=>‖F a.val x‖ₑ) ⟨a.val,Finset.mem_union_left _ a.property⟩
    · intro x
      apply pow_le_pow_left'
      unfold g actualFamilyMax
      apply iSup_le
      intro a
      exact le_iSup (fun a : {a : Q //a∈S∪T}=>‖F a.val x‖ₑ) ⟨a.val,Finset.mem_union_right _ a.property⟩
  have hSup0 (x : DVec n) : actualFamilyMax F x=⨆ S : Finset Q,g S x := by
    unfold g actualFamilyMax
    apply le_antisymm
    · apply iSup_le
      intro a
      apply le_iSup_of_le ({a}:Finset Q)
      exact le_iSup (fun b : {b : Q //b∈({a}:Finset Q)}=>‖F b.val x‖ₑ) ⟨a,Finset.mem_singleton_self a⟩
    · apply iSup_le
      intro S
      apply iSup_le
      intro a
      exact le_iSup (fun a : Q=>‖F a x‖ₑ) a.val
  have hSup (x : DVec n) : (actualFamilyMax F x)^2=⨆ S : Finset Q,G S x := by
    rw [hSup0,ENNReal.iSup_pow]
  have HS : (∫⁻ x,(actualFamilyMax F x)^2)≤K^2 := by
    simp_rw [hSup]
    rw [lintegral_iSup_directed_of_measurable (fun S=>(actualFamilyMax_measurable _).pow_const 2) hdir]
    apply iSup_le
    intro S
    have H := pow_le_pow_left' (h S) 2
    rw [actualOutputLp_two_square] at H
    exact H
  have H := ENNReal.rpow_le_rpow HS (show 0≤(1/2:ℝ) by norm_num)
  rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at H
  norm_num at H
  simpa [actualOutputLp,ENNReal.rpow_ofNat] using H

/-- Countable actual L² maximal bounds survive componentwise strong
operator limits. Proof: finite family continuity, directed monotone
convergence of true squared maxima over all finite subsets. -/
theorem actualCountableFamily_bound_closed {n : ℕ} {Q : Type*} [Countable Q]
    (F : ℕ→Q→ActualL2 n) (F₀ : Q→ActualL2 n)
    (hF : ∀ a,Tendsto (fun j=>F j a) atTop (nhds (F₀ a))) (K : ℝ≥0∞)
    (hK : ∀ j,actualOutputLp 2 (actualFamilyMax (F j))≤K) :
    actualOutputLp 2 (actualFamilyMax F₀)≤K := by
  apply actualCountableFamily_bound_from_finite
  intro S
  apply actualFamily_bound_closed (fun j (a : {a : Q //a∈S})=>F j a.val)
    (fun a=>F₀ a.val) (fun a=>hF a.val)
  intro j
  refine (actualOutputLp_two_mono (fun x=>?_)).trans (hK j)
  unfold actualFamilyMax
  apply iSup_le
  intro a
  exact le_iSup (fun a : Q=>‖F j a x‖ₑ) a.val

/-- Continuous parameter-direction limit for the actual smooth and
smooth-Hilbert family. The true Fourier-null hyperplane is discharged
for the sign. Both parameter and direction may move. -/
theorem actualSmoothKind_tendsto {n : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel)
    (v : ℕ→DVec n) (v₀ : DVec n) (hv₀ : v₀≠0) (hv : Tendsto v atTop (nhds v₀))
    (r : ℕ→ℝ) (r₀ : ℝ) (hr : Tendsto r atTop (nhds r₀)) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualSmoothKindSymbol h P (v j) (r j)) u) atTop
      (nhds (actualFourierMultiplier (actualSmoothKindSymbol h P v₀ r₀) u)) := by
  let A := (actualSmoothSymbol P v₀ r₀).C
  have hA : 0≤A := (actualSmoothSymbol P v₀ r₀).C_nonneg
  have hAeq (v : DVec n) (r : ℝ) : (actualSmoothKindSymbol h P v r).C=A := by
    cases h <;> simp [actualSmoothKindSymbol,actualSmoothHilbertSymbol,actualSymbolProduct,actualSmoothSymbol,actualHilbertSymbol,A]
  apply actualMultiplier_tendsto_of_symbols _ _ A hA (fun j=>(hAeq (v j) (r j)).le) (hAeq v₀ r₀).le _ u
  filter_upwards [actual_inner_ne_zero_ae hv₀] with ξ hξ
  have hi : Tendsto (fun j=>inner ℝ ξ (v j)) atTop (nhds (inner ℝ ξ v₀)) :=
    ((continuous_const.inner continuous_id).tendsto v₀).comp hv
  have hPhi : Tendsto (fun j=>(actualSmoothSymbol P (v j) (r j)).m ξ) atTop
      (nhds ((actualSmoothSymbol P v₀ r₀).m ξ)) :=
    ((actualSmoothPhi P).continuous.tendsto _).comp (hr.mul hi)
  cases h
  · exact hPhi
  have hSign : Tendsto (fun j=>(actualHilbertSymbol (v j)).m ξ) atTop (nhds ((actualHilbertSymbol v₀).m ξ)) := by
    rcases lt_or_gt_of_ne hξ with hneg|hpos
    · apply tendsto_const_nhds.congr'
      filter_upwards [hi.eventually (Iio_mem_nhds hneg)] with j hj
      change actualSign1D (inner ℝ ξ v₀)=actualSign1D (inner ℝ ξ (v j))
      rw [actualSign1D_neg hneg,actualSign1D_neg hj]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hi.eventually (Ioi_mem_nhds hpos)] with j hj
      change actualSign1D (inner ℝ ξ v₀)=actualSign1D (inner ℝ ξ (v j))
      rw [actualSign1D_pos hpos,actualSign1D_pos hj]
  exact hPhi.mul hSign

end
end R411
