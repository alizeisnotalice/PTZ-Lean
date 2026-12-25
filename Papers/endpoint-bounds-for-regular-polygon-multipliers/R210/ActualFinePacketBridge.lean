import R210.ActualFinePacketFrequency
import R210.ActualDependentInterpolation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2600000

lemma packetConv_spectrum (s f:Spectrum) (x:Plane):
    packetConv s f.inverse x=(f.apply s.symbol).inverse x:=by
  have hLp:f.inverse_mem2.toLp f.inverse=f.l2:=by
    apply Lp.ext
    exact f.inverse_mem2.coeFn_toLp.trans f.inverse_ae
  have H:=actual_L2_convolution_rep s f.inverse_mem2 x
  rw [hLp] at H
  change pointwiseT s.symbol f.l2 x=packetConv s f.inverse x at H
  rw [←H]
  unfold pointwiseT Spectrum.inverse
  rw [show F f.l2=f.mem2.toLp f.fn from F.apply_symm_apply _]
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards [f.mem2.coeFn_toLp] with ξ hξ
  rw [hξ]
  rfl

lemma finePacket_cut_identity (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    (((s.apply (finePacket Q hQ m k i).symbol).apply (gridSymbol (fineH m) (fineIndex m i))).inverse)=
      if blockIndex m i=k then (fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse else 0:=by
  by_cases hK:blockIndex m i=k
  · rw [if_pos hK]
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    by_cases hi:fineValid m i
    · rw [fineSpectrum,if_pos hi]
      change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=
        gridSymbol (fineH m) (fineIndex m i) ξ*((↑(bandFn j ξ*Q ξ):ℂ)*s ξ)
      rw [grid_symbol_value]
      by_cases hG:ξ 0∈gridCell (fineH m) (fineIndex m i)
      · rw [if_pos hG,one_mul,one_mul,←hK]
        by_cases hB:bandFn j ξ=0
        · rw [finePacket_fn]
          split_ifs <;> simp [hB]
        by_cases hP:Q ξ=0
        · rw [finePacket_fn]
          split_ifs <;> simp [hP]
        · rw [finePacket_equals_band_on_cell Q hQ hQsup hj m i hi ξ hB hP hG]
      · rw [if_neg hG,zero_mul,zero_mul]
    · rw [fineSpectrum,if_neg hi]
      change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=0
      rw [finePacket_fn,if_neg (show i∉groupActive m k from fun h=>hi h.1.1),zero_mul,mul_zero]
  · rw [if_neg hK,←zeroSpectrum_inverse]
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    change gridSymbol (fineH m) (fineIndex m i) ξ*(finePacket Q hQ m k i ξ*s ξ)=0
    rw [finePacket_fn,if_neg (show i∉groupActive m k from fun h=>hK h.2),zero_mul,mul_zero]

/-- The true sharp fine block (from the concrete dyadic partition) is
obtained by actual interval projection of the smooth group packets.
Consequently its fourth power is controlled by the smooth group. -/
theorem actual_fine_block_fourth (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1)
    {j:ℕ} (hj:7 ≤ j) (m:ScaleLabel j) (k:CoarseLabel j):
    (∫ x,(blockMass (blockIndex m) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j) m i).inverse x‖^2) k)^2)≤
      256*(∫ x,(packetSq (finePacket Q hQ m k) s.inverse x)^4):=by
  let X:FineLabel j→Spectrum:=fun i=>s.apply (finePacket Q hQ m k i).symbol
  let Y:FineLabel j→Spectrum:=fun i=>(X i).apply (gridSymbol (fineH m) (fineIndex m i))
  let V:=bandSpectrum s Q hQ.continuous hQb j
  have H:=actual_interval_square X (fun i=>gridLeft (fineH m) (fineIndex m i)) (fun i=>gridRight (fineH m) (fineIndex m i))
    (fun i=>by change gridLeft (fineH m) (fineIndex m i)≤gridRight (fineH m) (fineIndex m i);unfold gridLeft gridRight;nlinarith [fineH_pos m])
  change squareEnergy (fun i=>(Y i).inverse)≤16*squareEnergy (fun i=>(X i).inverse) at H
  have Hprof:∀ x,squareProfile (fun i=>(Y i).inverse) x=blockMass (blockIndex m) (fun i=>‖(fineSpectrum V m i).inverse x‖^2) k:=by
    intro x
    unfold squareProfile blockMass
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    change ‖(Y i).inverse x‖^2=(if blockIndex m i=k then ‖(fineSpectrum V m i).inverse x‖^2 else 0)
    rw [show (Y i).inverse = if blockIndex m i=k then (fineSpectrum V m i).inverse else 0 from finePacket_cut_identity s Q hQ hQb hQsup hj m k i]
    split_ifs <;> simp
  have HX:∀ x,packetSq (finePacket Q hQ m k) s.inverse x^2=squareProfile (fun i=>(X i).inverse) x:=by
    intro x
    rw [packetSq_sq]
    unfold squareProfile X
    simp_rw [packetConv_spectrum]
  have HH:=pow_le_pow_left₀ (show 0≤squareEnergy (fun i=>(Y i).inverse) from Real.sqrt_nonneg _) H 2
  rw [mul_pow,squareEnergy_sq,squareEnergy_sq] at HH
  simp_rw [Hprof,←HX,←pow_mul] at HH
  refine HH.trans_eq ?_
  norm_num

lemma fine_group_packet_fourth_integrable (s:Spectrum) (Q:Plane→ℝ)
    (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):
    Integrable (fun x=>(packetSq (finePacket Q hQ m k) s.inverse x)^4):=by
  have H:∀ x,packetSq (finePacket Q hQ m k) s.inverse x^4=
      (squareProfile (fun i=>(s.apply (finePacket Q hQ m k i).symbol).inverse) x)^2:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    unfold squareProfile
    simp_rw [packetConv_spectrum]
  simp_rw [H]
  exact squareEnergy_integrable (fun i=>(s.apply (finePacket Q hQ m k i).symbol).inverse_mem4)

end
end R210.Actual
