import R210.ActualMixedSquareInterpolation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2300000
theorem actual_mixed_packet_fourth_dep {I:Type*} {ι:I→Type*} [Fintype I] [∀ i,Fintype (ι i)] [MeasurableSpace I] [MeasurableSingletonClass I]
    (s:(i:I)→ι i→Spectrum) {A B:ℝ} (hA:0≤A) (hB:0<B)
    (hSpec:∀ ξ,∑ i,∑ j,‖s i j ξ‖^2≤A^2)
    (hK:∀ i,∀ c:ι i→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s i j).inverse z)∧(∫ z,‖∑ j,c j*(s i j).inverse z‖)≤B)
    (f:Plane→ℂ) (hf:Measurable f) (hf2:MemLp f 2 volume):
    (∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^4))≤
      ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^4)):=by
  let ν:Measure (Plane×I):=volume.prod Measure.count
  let S: (Plane→ℂ)→Plane×I→ℝ:=fun f z=>packetSq (s z.2) f z.1
  have hM:∀ f,Measurable f→MemLp f 2 volume→Measurable (S f):=by
    intro f hf h2
    exact measurable_from_prod_countable (fun i=>(packetSq_continuous (s i) h2).measurable)
  have hProd (f:Plane→ℂ) (hf:Measurable f) (h2:MemLp f 2 volume) (k:ℕ):
      (∫⁻ y,ENNReal.ofReal (S f y^k) ∂ν)=∑ i,∫⁻ x,ENNReal.ofReal (packetSq (s i) f x^k):=by
    unfold ν
    rw [lintegral_prod_symm _ ((hM f hf h2).pow_const k).ennreal_ofReal.aemeasurable,
      lintegral_count,tsum_fintype]
  have h2:∀ f,Measurable f→MemLp f 2 volume→(∫⁻ y,ENNReal.ofReal (S f y^2) ∂ν)≤
      ENNReal.ofReal (A^2)*(∫⁻ x,ENNReal.ofReal (‖f x‖^2)):=by
    intro f hf hf2
    rw [hProd f hf hf2 2]
    simp_rw [packetSq_lintegral _ hf2]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>sum_nonneg fun j _=>sq_nonneg _),ofReal_integral_sq _ hf2]
    rw [←ENNReal.ofReal_mul (sq_nonneg A)]
    have he:‖hf2.toLp f‖^2=∫ x,‖f x‖^2:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx;rw [hx]
    rw [←he]
    apply ENNReal.ofReal_le_ofReal
    have H:=frequency_energy_bound (fun ij:Σ i:I,ι i=>(s ij.1 ij.2).symbol) (A:=A^2) (fun ξ=>by
      rw [Fintype.sum_sigma];exact hSpec ξ) (hf2.toLp f)
    rw [Fintype.sum_sigma] at H
    exact H
  have H:=fourth_power_sublinear volume ν S hA hB hM
    (fun f hf h y=>Real.sqrt_nonneg _) (fun f g hf hg hfg hgg y=>packetSq_add (s y.2) hfg hgg y.1)
    h2 (fun f hf h2 a ha y=>packetSq_top (s y.2) hB.le (hK y.2) h2 a ha y.1) f hf hf2
  rwa [hProd f hf hf2 4] at H

end
end R210.Actual
