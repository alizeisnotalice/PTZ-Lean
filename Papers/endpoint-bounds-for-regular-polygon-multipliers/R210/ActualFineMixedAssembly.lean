import R210.ActualFinePacketBridge
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2700000

lemma lintegral_eq_ofReal_integral_nonneg {f:Plane→ℝ} (hI:Integrable f) (h0:∀ x,0≤f x):
    (∫⁻ x,ENNReal.ofReal (f x))=ENNReal.ofReal (∫ x,f x):=by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hI.aestronglyMeasurable,ENNReal.ofReal_toReal]
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mp hI.2).ne

/-- Actual mixed fourth-power bound for all annular depths at one refinement
level (indeed any chosen valid refinement per depth). The bound combines
concrete Fourier packets, normalization, and true sharp intervals. -/
theorem actual_fine_mixed_bound (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ D:ℝ,0≤D∧∀ (J:Finset ℕ) (hJ:∀ j∈J,7 ≤ j)
      (m:(j:{j//j∈J})→ScaleLabel j.val) (s:Spectrum),
      (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,
        ∫ x,(blockMass (blockIndex (m j)) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j.val) (m j) i).inverse x‖^2) k)^2)
      ≤D*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨C,hC,HC⟩:=actual_fine_group_kernel Q hQ
  let D:=256*(32*5^2*C^2)
  refine ⟨D,by unfold D;positivity,?_⟩
  intro J hJ m s
  let G:=Σ j:{j//j∈J}, CoarseLabel j.val
  letI : MeasurableSpace G:=⊤
  haveI : MeasurableSingletonClass G:=⟨fun g=>trivial⟩
  let P:(g:G)→FineLabel g.1.val→Spectrum:=fun g=>finePacket Q hQ (m g.1) g.2
  have hSpec:∀ ξ,∑ g:G,∑ i:FineLabel g.1.val,‖P g i ξ‖^2≤(5:ℝ)^2:=by
    intro ξ
    unfold G P
    rw [Fintype.sum_sigma]
    norm_num only [show (5:ℝ)^2=25 by norm_num]
    exact actual_fine_frequency_all Q hQ hQb J m ξ
  have hK:∀ g:G,∀ c:FineLabel g.1.val→ℂ,(∑ i,‖c i‖^2)≤1→Integrable (fun z=>∑ i,c i*(P g i).inverse z)∧(∫ z,‖∑ i,c i*(P g i).inverse z‖)≤C:=
    fun g c hc=>HC g.1.val (m g.1) g.2 c hc
  have H:=actual_mixed_packet_fourth_dep P (A:=5) (B:=C) (by norm_num) hC hSpec hK
    s.inverse s.inverse_continuous.measurable s.inverse_mem2
  have hEq (g:G): (∫⁻ x,ENNReal.ofReal (packetSq (P g) s.inverse x^4))=
      ENNReal.ofReal (∫ x,packetSq (P g) s.inverse x^4):=
    lintegral_eq_ofReal_integral_nonneg (fine_group_packet_fourth_integrable s Q hQ (m g.1) g.2) (fun _=>pow_nonneg (Real.sqrt_nonneg _) _)
  simp_rw [hEq] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (f:=fun g:G=>∫ x,packetSq (P g) s.inverse x^4) (fun g _=>integral_nonneg fun x=>pow_nonneg (Real.sqrt_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*5^2*C^2)] at H
  have H1: (∑ g:G,∫ x,packetSq (P g) s.inverse x^4)≤32*5^2*C^2*(∫ x,‖s.inverse x‖^4):=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity:0≤32*5^2*C^2) (integral_nonneg fun x=>pow_nonneg (norm_nonneg _) _))).mp H
  unfold G P at H1
  rw [Fintype.sum_sigma] at H1
  have H2: (∑ j:{j//j∈J},∑ k:CoarseLabel j.val,
      ∫ x,(blockMass (blockIndex (m j)) (fun i=>‖(fineSpectrum (bandSpectrum s Q hQ.continuous hQb j.val) (m j) i).inverse x‖^2) k)^2)≤
      256*(∑ g:G,∫ x,packetSq (P g) s.inverse x^4):=by
    unfold G P
    rw [Fintype.sum_sigma,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_sum]
    exact sum_le_sum (fun k _=>actual_fine_block_fourth s Q hQ hQb hQsup (hJ j.val j.prop) (m j) k)
  unfold G P at H2
  rw [Fintype.sum_sigma] at H2
  exact H2.trans ((mul_le_mul_of_nonneg_left H1 (by norm_num)).trans_eq (by unfold D;ring))

end
end R210.Actual
