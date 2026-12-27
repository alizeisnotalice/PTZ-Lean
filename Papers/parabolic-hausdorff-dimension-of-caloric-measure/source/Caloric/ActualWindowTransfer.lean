import Caloric.ActualPairOpenGate

/-! Countable Tonelli receiver for actual release-window transports:
both residual times are integrated against Lebesgue, both window
indices summed without any cancellation, and only earlier window
indices survive the zero nonpositive-duration kernels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Function

abbrev WindowIndex := ℤ×Bool

def unitResidualVolume : Measure ℝ := volume.restrict (Ioo 0 1)

instance unitResidualVolume_finite : IsFiniteMeasure unitResidualVolume := ⟨by
  unfold unitResidualVolume
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num⟩

theorem earlierWindow_tsum (j:ℤ) {f:ℤ→ℝ≥0∞} (h0:∀ i, j ≤ i → f i=0) :
    (∑'i:ℤ,f i)=∑'k:ℕ,f (j-((k+1:ℕ):ℤ)) := by
  let e : ℕ≃{i:ℤ//i<j} := {
    toFun k:=⟨j-((k+1:ℕ):ℤ),by omega⟩
    invFun i:=(j-i.val-1).toNat
    left_inv k:=by
      have h : j-(j-((k+1:ℕ):ℤ))-1=(k:ℤ) := by push_cast;ring
      change (j-(j-((k+1:ℕ):ℤ))-1).toNat=k
      rw [h,Int.toNat_natCast]
    right_inv i:=by
      apply Subtype.ext
      have hi:0≤j-i.val-1:=by omega
      simp only [Int.natCast_succ,Int.toNat_of_nonneg hi]
      omega }
  have hSupp:Function.support f⊆{i:ℤ|i<j} := by
    intro i hi
    exact lt_of_not_ge (fun h=>hi (h0 _ h))
  calc
    _=∑'i:{i:ℤ//i<j},f i := (tsum_subtype_eq_of_support_subset hSupp).symm
    _=_ := (e.tsum_eq (fun i=>f i.val)).symm

/-- General countable positive transfer identity. No finite row
or column estimates are needed for this rearrangement. -/
theorem actual_window_Tonelli {I J:Type*} [Countable I] [Countable J]
    (A:I→ℝ→ℝ≥0∞) (K:I→J→ℝ→ℝ→ℝ≥0∞) (G:J→ℝ→ℝ≥0∞)
    (hA:∀i,Measurable (A i)) (hK:∀i j,Measurable (uncurry (K i j)))
    (hG:∀j,Measurable (G j)) :
    (∑'i,∫⁻h,A i h*(∑'j,∫⁻t,K i j h t*G j t∂unitResidualVolume)∂unitResidualVolume)=
      ∑'j,∫⁻t,G j t*(∑'i,∫⁻h,K i j h t*A i h∂unitResidualVolume)∂unitResidualVolume := by
  let E (i:I) (j:J) (h t:ℝ) := A i h*K i j h t*G j t
  have hE (i:I) (j:J):Measurable (uncurry (E i j)) :=
    (((hA i).comp measurable_fst).mul (hK i j)).mul ((hG j).comp measurable_snd)
  have h1 (i:I) : (∫⁻h,A i h*(∑'j,∫⁻t,K i j h t*G j t∂unitResidualVolume)∂unitResidualVolume)=
      ∑'j,∫⁻h,∫⁻t,E i j h t∂unitResidualVolume∂unitResidualVolume := by
    simp_rw [←ENNReal.tsum_mul_left]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro j
      apply lintegral_congr
      intro h
      have hM:Measurable (fun t=>K i j h t*G j t) :=
        ((hK i j).comp (measurable_const.prodMk measurable_id)).mul (hG j)
      rw [←lintegral_const_mul _ hM]
      apply lintegral_congr
      intro t
      unfold E
      ring
    · intro j
      have hM:Measurable (fun h=>∫⁻t,K i j h t*G j t∂unitResidualVolume) :=
        ((hK i j).mul ((hG j).comp measurable_snd)).lintegral_prod_right'
      exact ((hA i).mul hM).aemeasurable
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  have h2 (i:I) : (∫⁻ h,∫⁻t,E i j h t∂unitResidualVolume∂unitResidualVolume)=
      ∫⁻t,G j t*(∫⁻h,K i j h t*A i h∂unitResidualVolume)∂unitResidualVolume := by
    rw [lintegral_lintegral_swap (hE i j).aemeasurable]
    apply lintegral_congr
    intro t
    have hM:Measurable (fun h=>K i j h t*A i h) :=
      ((hK i j).comp (measurable_id.prodMk measurable_const)).mul (hA i)
    rw [←lintegral_const_mul _ hM]
    apply lintegral_congr
    intro h
    unfold E
    ring
  simp_rw [h2,←ENNReal.tsum_mul_left]
  rw [lintegral_tsum]
  intro i
  have hM : Measurable (fun t=>∫⁻h,K i j h t*A i h∂unitResidualVolume) :=
    (((hK i j).comp measurable_swap).mul ((hA i).comp measurable_snd)).lintegral_prod_right'
  exact ((hG j).mul hM).aemeasurable

theorem actual_window_Tonelli_variable_target {I J:Type*} [Countable I] [Countable J]
    (V:J→Measure ℝ) [∀j,SFinite (V j)]
    (A:I→ℝ→ℝ≥0∞) (K:I→J→ℝ→ℝ→ℝ≥0∞) (G:J→ℝ→ℝ≥0∞)
    (hA:∀i,Measurable (A i)) (hK:∀i j,Measurable (uncurry (K i j)))
    (hG:∀j,Measurable (G j)) :
    (∑'i,∫⁻h,A i h*(∑'j,∫⁻t,K i j h t*G j t∂V j)∂unitResidualVolume)=
      ∑'j,∫⁻t,G j t*(∑'i,∫⁻h,K i j h t*A i h∂unitResidualVolume)∂V j := by
  let E (i:I) (j:J) (h t:ℝ) := A i h*K i j h t*G j t
  have hE (i:I) (j:J):Measurable (uncurry (E i j)) :=
    (((hA i).comp measurable_fst).mul (hK i j)).mul ((hG j).comp measurable_snd)
  have h1 (i:I) : (∫⁻h,A i h*(∑'j,∫⁻t,K i j h t*G j t∂V j)∂unitResidualVolume)=
      ∑'j,∫⁻h,∫⁻t,E i j h t∂V j∂unitResidualVolume := by
    simp_rw [←ENNReal.tsum_mul_left]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro j
      apply lintegral_congr
      intro h
      have hM:Measurable (fun t=>K i j h t*G j t) :=
        ((hK i j).comp (measurable_const.prodMk measurable_id)).mul (hG j)
      rw [←lintegral_const_mul _ hM]
      apply lintegral_congr
      intro t
      unfold E
      ring
    · intro j
      have hM:Measurable (fun h=>∫⁻t,K i j h t*G j t∂V j) :=
        ((hK i j).mul ((hG j).comp measurable_snd)).lintegral_prod_right'
      exact ((hA i).mul hM).aemeasurable
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  have h2 (i:I) : (∫⁻ h,∫⁻t,E i j h t∂V j∂unitResidualVolume)=
      ∫⁻t,G j t*(∫⁻h,K i j h t*A i h∂unitResidualVolume)∂V j := by
    rw [lintegral_lintegral_swap (hE i j).aemeasurable]
    apply lintegral_congr
    intro t
    have hM:Measurable (fun h=>K i j h t*A i h) :=
      ((hK i j).comp (measurable_id.prodMk measurable_const)).mul (hA i)
    rw [←lintegral_const_mul _ hM]
    apply lintegral_congr
    intro h
    unfold E
    ring
  simp_rw [h2,←ENNReal.tsum_mul_left]
  rw [lintegral_tsum]
  intro i
  have hM : Measurable (fun t=>∫⁻h,K i j h t*A i h∂unitResidualVolume) :=
    (((hK i j).comp measurable_swap).mul ((hA i).comp measurable_snd)).lintegral_prod_right'
  exact ((hG j).mul hM).aemeasurable


def pairReleaseWeightMeasure (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞) : Measure RenewalReleaseState :=
  Measure.sum (fun i:WindowIndex=>Measure.map (pairOpenState w i.1 i.2)
    (unitResidualVolume.withDensity (A i.2 i.1)))

theorem pairReleaseWeightMeasure_integral (w:RenewalPhase) (A:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairReleaseWeightMeasure w A)=
      ∑'i:WindowIndex,∫⁻h,A i.2 i.1 h*g (pairOpenState w i.1 i.2 h)∂unitResidualVolume := by
  unfold pairReleaseWeightMeasure
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_map hg (pairOpenState_measurable w i.1 i.2)]
  let H:=g∘pairOpenState w i.1 i.2
  have hH:Measurable H:=hg.comp (pairOpenState_measurable w i.1 i.2)
  change (∫⁻h,H h∂unitResidualVolume.withDensity (A i.2 i.1))=∫⁻h,A i.2 i.1 h*H h∂unitResidualVolume
  exact lintegral_withDensity_eq_lintegral_mul _ (hA i.2 i.1) hH

def pairWindowKernel (w:RenewalPhase) (i j:WindowIndex) (h t:ℝ) : ℝ≥0∞ :=
  pairLabelAttempt j.2 i.2 h (palmOnset w.1 j.1-palmOnset w.1 i.1-t)

lemma pairWindowKernel_measurable (w:RenewalPhase) (i j:WindowIndex) :
    Measurable (uncurry (pairWindowKernel w i j)) := by
  let G := fun p:ℝ×ℝ=>pairLabelAttempt j.2 i.2 p.1 p.2
  have hG:Measurable G:=pairLabelAttempt_measurable j.2 i.2
  let U(p:ℝ×ℝ):ℝ:=palmOnset w.1 j.1-palmOnset w.1 i.1-p.2
  have hU:Measurable U:=(measurable_const : Measurable (fun _:ℝ×ℝ=>palmOnset w.1 j.1-palmOnset w.1 i.1)).sub measurable_snd
  let T(p:ℝ×ℝ):ℝ×ℝ:=(p.1,U p)
  have hT:Measurable T:=measurable_fst.prodMk hU
  change Measurable (G∘T)
  exact hG.comp hT

lemma pairWindowKernel_old_zero (w:RenewalPhase) (i j:WindowIndex) (hij : j.1 ≤ i.1)
    (h:ℝ) {t:ℝ} (ht:0<t) : pairWindowKernel w i j h t=0 := by
  unfold pairWindowKernel
  apply pairLabelAttempt_nonpos
  have h:= (palmOnset_strictMono w.1).monotone hij
  linarith

end Caloric.Actual
