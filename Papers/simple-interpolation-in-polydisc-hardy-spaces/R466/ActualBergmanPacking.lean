import R466.ActualBergmanSynthesis
import R466.ActualPackingTransfer
namespace R466
open MeasureTheory Set Metric Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def bergmanReceiver {d:ℕ} (N:ℕ) (z:Fin d→ℂ):Set (Fin d→ℂ):=
  univ.pi (fun j=>closedBall (z j) ((2:ℝ)^N*(1-‖z j‖)))

/-- Actual lower synthesis and genuine product area packing for every finite
subfamily of a single original simply interpolating sequence. -/
theorem bergmanSI_receiver_packing {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,bergmanWeight (z i))≤ENNReal.ofReal P*
        bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  obtain ⟨C,hC,hcost⟩:=bergman_simple_interpolation_uniform_cost z hz hSI
  have hDual:=bergman_uniform_cost_synthesis_lower hpq z hz C hC hcost
  have hc:0<C^(-q):=Real.rpow_pos_of_pos hC _
  obtain ⟨N,P,hP,hPack⟩:=bergman_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j)
      (bergman_signed_lower_from_dual hpq z hz C hC hDual J)
    change ENNReal.ofReal (∑ i:↥J,bergmanWeight (z i.val))≤ENNReal.ofReal P*
      bergmanMeasure d (⋃ i:↥J,bergmanReceiver N (z i.val)) at H
    have Hsum:(∑ i:↥J,bergmanWeight (z i.val))=(∑ i∈J,bergmanWeight (z i)):=by
      change (∑ i∈J.attach,bergmanWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>bergmanWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,bergmanReceiver N (z i.val))=
        ⋃ i∈J,bergmanReceiver N (z i):=by ext x;simp
    rw [He] at H
    exact H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

end
end R466
