import R466.ActualSynthesis
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem holder_dual_gt2 (p:ℝ) (hp:2<p):
    p.HolderConjugate (p/(p-1)) ∧ 1<p/(p-1) ∧ p/(p-1)<2:=by
  have hp0:0<p:=by linarith
  have hd:0<p-1:=by linarith
  refine ⟨?_,(lt_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith)⟩
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith,?_⟩
  field_simp [hp0.ne',hd.ne']

/-- Genuine SI⇒finite receiver packing for every finite subset of the same
original node family. No assumed trace boundedness or receiver packing. -/
theorem hardySI_receiver_packing {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  obtain ⟨C,hC,hDual⟩:=simple_interpolation_synthesis_lower hpq z hz hSI
  have hc:0<C^(-q):=Real.rpow_pos_of_pos hC _
  obtain ⟨N,P,hP,hPack⟩:=hardy_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j) (fun i=>θ i.val) (fun i j=>hθ i.val j)
      (hardy_signed_lower_from_dual hpq z hz C hC hDual J)
    change ENNReal.ofReal (∑ i:↥J,hardyWeight (z i.val))≤ENNReal.ofReal P*
      torusMeasure d (⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val)) at H
    have Hsum:(∑ i:↥J,hardyWeight (z i.val))=(∑ i∈J,hardyWeight (z i)):=by
      change (∑ i∈J.attach,hardyWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>hardyWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val))=
        ⋃ i∈J,receiverRectangle N (z i) (θ i):=by ext x;simp
    rw [He] at H
    exact H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- The geometric assertion (1.1) of Theorem 1.1, on the actual normalized
torus, for every open U. The left side is the literal atomic tent mass. -/
theorem hardySI_open_set_carleson {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)):
    ∃ K:ℝ≥0∞,K≠∞ ∧ ∀ U:Set (Fin d→Torus1),IsOpen U→
      (∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (hardyWeight (z i)) else 0)≤K*torusMeasure d U:=by
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let K:ℝ≥0∞:=ENNReal.ofReal P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d
  have hK:K≠∞:=by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))))))
      (ENNReal.pow_ne_top (by norm_num))
  refine ⟨K,hK,?_⟩
  intro U hU
  exact all_open_tent_mass N z (fun i j=>hz i j) θ (ENNReal.ofReal P) hPack U hU.measurableSet
end
end R466
