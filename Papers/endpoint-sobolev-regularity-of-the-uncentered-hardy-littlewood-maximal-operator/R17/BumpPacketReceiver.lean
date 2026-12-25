import R17.ActualBumpGradient
import R17.DirectionalPacketCost

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Real scalar kernel pairing is measurable, by the actual product
integral of the measurable two-variable kernel and signed density. -/
lemma bumpKernelPair_measurable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβ:Measurable β) (s:ℝ):
    Measurable (fun x=>∫y,dilatedKernel ψ s x y*β y ∂volume):=
  (((dilatedKernel_measurable hψ s).mul (hβ.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable

/-- Uniform receiver for an actual DensityError at a physical scale s.
Large errors use only kernel L1 mass; smaller actual zero-mass errors
gain a factor at least sqrt(relativeScale). -/
theorem bumpPacket_L1 {ψ β:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hψS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hm:Measurable β) {s:ℝ} (hs:0<s) (D:ℝ) (hD:0≤D)
    (E:DensityError β (s*D)):
    let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
    (∫⁻x,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*β y ∂volume| ∂volume)≤
      ENNReal.ofReal (C*errorCost E):=by
  let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
  have hI:Integrable ψ volume:=hψ.continuous.integrable_of_hasCompactSupport hψS
  have hM:0≤(∫y,|β y| ∂volume):=integral_nonneg (fun _=>abs_nonneg _)
  have hC:0≤C:=(integral_nonneg (fun x=>abs_nonneg (ψ x))).trans (le_max_left _ _)
  have hT:0≤translationConstant ψ K R:=
    (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  by_cases he:E.scale<1
  · have hb:Function.support β⊆closedBall E.anchor (s*D*E.scale):=
      fun x hx=>mem_closedBall.mpr (E.support_diameter x hx)
    have H:=dilatedKernel_cancelled_density_L1 hψ hψS R hR hm E.integrable (E.zero_mass he)
      hs E.anchor (mul_nonneg (mul_nonneg hs.le hD) E.scale_pos.le) hb
    refine H.trans ?_
    rw [←ENNReal.ofReal_mul (mul_nonneg hT (le_min (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg hs.le hD) E.scale_pos.le) hs.le)))]
    apply ENNReal.ofReal_le_ofReal
    unfold errorCost
    have H0:(s*D*E.scale)/s=D*E.scale:=by field_simp [hs.ne'];ring
    rw [H0]
    have Hsqrt:E.scale≤Real.sqrt E.scale:=by
      have Hs:=Real.sq_sqrt E.scale_pos.le
      have Hs1:Real.sqrt E.scale≤1:=by simpa using Real.sqrt_le_sqrt E.scale_le
      nlinarith [Real.sqrt_nonneg E.scale]
    have H1:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (D*E.scale)) hT
    have H2:=mul_le_mul_of_nonneg_left Hsqrt (mul_nonneg hT hD)
    have H3:=mul_le_mul_of_nonneg_right (le_max_right (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)) (Real.sqrt_nonneg E.scale)
    have HH:translationConstant ψ K R*min 1 (D*E.scale)≤C*Real.sqrt E.scale:=by
      nlinarith only [H1,H2,H3]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right HH hM
  · have h1:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt he)
    have H:=signed_density_L1 volume volume (dilatedKernel_measurable hψ.continuous.measurable s) hm E.integrable
      MeasurableSet.univ (subset_univ _) (fun y _=>le_of_eq (dilatedKernel_L1_mass hI hs y))
    refine H.trans ?_
    rw [←ENNReal.ofReal_mul (integral_nonneg (fun x=>abs_nonneg (ψ x)))]
    apply ENNReal.ofReal_le_ofReal
    unfold errorCost
    rw [h1,Real.sqrt_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM

/-- Finite actual signed packet receiver on an arbitrary local set:
where the physical kernel is supported inside the exact local
decomposition, this bounds the local derivative pairing. -/
theorem bumpPacket_assembly {ψ f:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hψS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hf:Measurable f) (hI:Integrable f volume)
    {s:ℝ} (hs:0<s) (D:ℝ) (hD:0≤D)
    {J:Type*} [Fintype J] (β:J→X d→ℝ) (hm:∀j,Measurable (β j))
    (E:∀j,DensityError (β j) (s*D))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hdec:∀y∈U,f y=∑j,β j y)
    (hkernel:∀x∈Q,∀y∉U,dilatedKernel ψ s x y=0):
    let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
    (∫⁻x in Q,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*f y ∂volume| ∂volume)≤
      ∑j,ENNReal.ofReal (C*errorCost (E j)):=by
  let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
  let S:=fun j:J=>fun x:X d=>∫y,dilatedKernel ψ s x y*β j y ∂volume
  have hSm:∀j,Measurable (S j):=fun j=>bumpKernelPair_measurable hψ.continuous.measurable (hm j) s
  have He:∀x∈Q,(∫y,dilatedKernel ψ s x y*f y ∂volume)=∑j,S j x:=by
    intro x hx
    have hp:∀y,dilatedKernel ψ s x y*f y=∑j,dilatedKernel ψ s x y*β j y:=by
      intro y
      by_cases hy:y∈U
      · rw [hdec y hy,mul_sum]
      · simp [hkernel x hx y hy]
    simp_rw [hp]
    exact integral_finset_sum _ (fun j _=>dilatedKernel_row_density_integrable hψ.continuous hψS (hm j) (E j).integrable s x)
  change _≤∑j,ENNReal.ofReal (C*errorCost (E j))
  refine (lintegral_mono_ae (g:=fun x=>∑j,ENNReal.ofReal |S j x|) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hQ] with x hx
    rw [He x hx]
    refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans_eq ?_
    exact ENNReal.ofReal_sum_of_nonneg (fun j _=>abs_nonneg (S j x))
  · rw [lintegral_finset_sum _ (fun j _=>(hSm j).abs.ennreal_ofReal)]
    apply sum_le_sum
    intro j _
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (bumpPacket_L1 hψ hψS R hR (hm j) hs D hD (E j))

end
end R17
