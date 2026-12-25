import R210.ActualKernelSquare
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma ofReal_integral_sq (g:Plane→ℂ) (hg:MemLp g 2 volume):
    (∫⁻ x,ENNReal.ofReal (‖g x‖^2))=ENNReal.ofReal (∫ x,‖g x‖^2):=by
  have hI:Integrable (fun x=>‖g x‖^2):=(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>sq_nonneg _) hI.aestronglyMeasurable,
    ENNReal.ofReal_toReal]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>sq_nonneg _)).mp hI.2 |>.ne

lemma packetConv_l2norm (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    (∫⁻ x,ENNReal.ofReal (‖packetConv s f x‖^2))=ENNReal.ofReal (‖T s.symbol (hf.toLp f)‖^2):=by
  have Ha:=packetConv_ae s hf
  have H:=lintegral_congr_ae (Ha.mono fun x hx=>show ENNReal.ofReal (‖packetConv s f x‖^2)=ENNReal.ofReal (‖T s.symbol (hf.toLp f) x‖^2) by rw [hx])
  rw [H,ofReal_integral_sq _ (Lp.memLp _),←l2_energy]

lemma packetSq_lintegral {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    (∫⁻ x,ENNReal.ofReal (packetSq s f x^2))=
      ENNReal.ofReal (∑ j,‖T (s j).symbol (hf.toLp f)‖^2):=by
  simp_rw [packetSq_sq,ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg ‖packetConv (s j) f _‖)]
  rw [lintegral_finset_sum _ (fun j _=>(packetConv_continuous (s j) hf).norm.measurable.pow_const 2 |>.ennreal_ofReal)]
  simp_rw [packetConv_l2norm _ hf]
  exact (ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg ‖T (s j).symbol (hf.toLp f)‖)).symm

/-- Actual fourth-power estimate for a finite collection of packet groups.
The squared frequency norm bound is summed over *all* the groups, whereas
the L¹ combination bound is uniform on each group separately. -/
theorem actual_mixed_packet_fourth {I ι:Type*} [Fintype I] [Fintype ι] [MeasurableSpace I] [MeasurableSingletonClass I]
    (s:I→ι→Spectrum) {A B:ℝ} (hA:0≤A) (hB:0<B)
    (hSpec:∀ ξ,∑ i,∑ j,‖s i j ξ‖^2≤A^2)
    (hK:∀ i,∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s i j).inverse z)∧(∫ z,‖∑ j,c j*(s i j).inverse z‖)≤B)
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
    have H:=frequency_energy_bound (fun ij:I×ι=>(s ij.1 ij.2).symbol) (A:=A^2) (fun ξ=>by
      rw [Fintype.sum_prod_type];exact hSpec ξ) (hf2.toLp f)
    rw [Fintype.sum_prod_type] at H
    exact H
  have H:=fourth_power_sublinear volume ν S hA hB hM
    (fun f hf h y=>Real.sqrt_nonneg _) (fun f g hf hg hfg hgg y=>packetSq_add (s y.2) hfg hgg y.1)
    h2 (fun f hf h2 a ha y=>packetSq_top (s y.2) hB.le (hK y.2) h2 a ha y.1) f hf hf2
  rwa [hProd f hf hf2 4] at H

end
end R210.Actual
