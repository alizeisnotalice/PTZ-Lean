import R210.ActualArcCount
import R210.ActualBand
import R210.ActualLpTools
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2200000

def sumSpectrum {ι:Type*} [Fintype ι] (s:ι→Spectrum):Spectrum:=⟨fun ξ=>∑ i,s i ξ,
  Finset.measurable_sum _ (fun i _=>(s i).meas),
  integrable_finset_sum _ (fun i _=>(s i).int),
  by
    classical
    let C:ι→ℝ:=fun i=>(s i).bound.choose
    exact ⟨∑ i,C i,fun ξ=>(norm_sum_le _ _).trans (sum_le_sum fun i _=>(s i).bound.choose_spec ξ)⟩⟩

lemma sumSpectrum_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (x:Plane):
    (sumSpectrum s).inverse x=∑ i,(s i).inverse x:=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierIntegralInv_eq']
  have he:(fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • sumSpectrum s ξ)=
      (fun ξ:Plane=>∑ i,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s i ξ):=by
    funext ξ;change _ • (∑ i,s i ξ)=_;rw [Finset.smul_sum]
  rw [he,integral_finset_sum]
  intro i hi
  apply (s i).int.norm.mono' (((show Continuous (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)) from by fun_prop).measurable.smul (s i).meas).aestronglyMeasurable)
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]

lemma Spectrum.energy (s:Spectrum):
    (∫ x,‖s.inverse x‖^2)=∫ ξ,‖s ξ‖^2:=by
  calc
    _=‖s.l2‖^2:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [s.inverse_ae] with x hx;rw [hx]
    _=‖s.mem2.toLp s.fn‖^2:=by unfold Spectrum.l2;rw [F.symm.norm_map]
    _=_:=by
      rw [l2_energy];apply integral_congr_ae
      filter_upwards [s.mem2.coeFn_toLp] with x hx;rw [hx]

lemma finite_spectral_sum_cs {ι:Type*} [Fintype ι] (s:ι→Spectrum) (C:ℝ)
    (H:∀ ξ,((univ.filter fun i=>s i ξ≠0).card:ℝ)≤C):
    (∫ x,‖(sumSpectrum s).inverse x‖^2)≤C*∑ i,∫ x,‖(s i).inverse x‖^2:=by
  rw [Spectrum.energy]
  simp_rw [Spectrum.energy]
  rw [←integral_finset_sum,←integral_const_mul]
  · apply integral_mono
    · exact (memLp_two_iff_integrable_sq_norm (sumSpectrum s).meas.aestronglyMeasurable).mp (sumSpectrum s).mem2
    · exact (integrable_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (s i).meas.aestronglyMeasurable).mp (s i).mem2)).const_mul C
    intro ξ
    let U:=univ.filter (fun i=>s i ξ≠0)
    have hS:(sumSpectrum s ξ)=∑ i∈U,s i ξ:=by
      change ∑ i,s i ξ=_
      symm;apply sum_subset (filter_subset _ _)
      intro i h hi
      simpa [U] using hi
    change ‖sumSpectrum s ξ‖^2≤C*∑ i,‖s i ξ‖^2
    rw [hS]
    have H1:‖∑ i∈U,s i ξ‖≤∑ i∈U,‖s i ξ‖:=norm_sum_le _ _
    have H2:(∑ i∈U,‖s i ξ‖)^2≤(U.card:ℝ)*∑ i∈U,‖s i ξ‖^2:=by
      simpa using (sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i=>‖s i ξ‖))
    have he:∑ i∈U,‖s i ξ‖^2=∑ i,‖s i ξ‖^2:=by
      apply sum_subset (filter_subset _ _)
      intro i h hi
      have hh:s i ξ=0:=by simpa [U] using hi
      rw [hh,norm_zero,zero_pow (by norm_num)]
    exact (pow_le_pow_left₀ (norm_nonneg _) H1 2).trans (H2.trans (by rw [he]; exact mul_le_mul_of_nonneg_right (H ξ) (sum_nonneg fun i _=>sq_nonneg _)))
  · intro i hi
    exact (memLp_two_iff_integrable_sq_norm (s i).meas.aestronglyMeasurable).mp (s i).mem2

/-- Actual product-frequency overlap implies fourth moment summation. All
products and their inverses are genuine Fourier convolutions. -/
theorem actual_pair_overlap {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0 <δ) (hb:0 < b) (hB:0≤B) (hC:0≤C) (s:Fin M→Spectrum)
    (hs:∀ i ξ,ξ∉E.cell i→s i ξ=0):
    (∫ x,‖∑ i,(s i).inverse x‖^4)≤
      (2*(1+2*(B+Real.sqrt (4*C))/b)^2)*squareEnergy (fun i=>(s i).inverse)^2:=by
  let S:Fin M×Fin M→Spectrum:=fun ij=>(s ij.1).product (s ij.2)
  have HO:∀ ξ,((univ.filter fun ij=>S ij ξ≠0).card:ℝ)≤2*(1+2*(B+Real.sqrt (4*C))/b)^2:=by
    intro ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (E.pair_count hδ hb hB hC ξ)
    intro ij hij
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra H
    exact (mem_filter.mp hij).2 (Spectrum.product_support (hs ij.1) (hs ij.2) ξ H)
  have HA:=finite_spectral_sum_cs S _ HO
  have he:∀ x,(sumSpectrum S).inverse x=(∑ i,(s i).inverse x)^2:=by
    intro x
    rw [sumSpectrum_inverse,pow_two,Fintype.sum_prod_type,sum_mul]
    simp_rw [mul_sum,S,Spectrum.inverse_product]
  simp_rw [he,norm_pow,←pow_mul] at HA
  norm_num only [Nat.reduceMul] at HA
  have hr:∑ ij,∫ x,‖(S ij).inverse x‖^2=∫ x,(squareProfile (fun i=>(s i).inverse) x)^2:=by
    rw [←integral_finset_sum]
    · apply integral_congr_ae
      filter_upwards with x
      rw [Fintype.sum_prod_type,squareProfile,pow_two,sum_mul]
      simp_rw [mul_sum,S,Spectrum.inverse_product,norm_mul,mul_pow]
    · intro ij hij
      exact (memLp_two_iff_integrable_sq_norm (S ij).inverse_mem2.aestronglyMeasurable).mp (S ij).inverse_mem2
  rwa [hr,←squareEnergy_sq] at HA
end
end R210.Actual
