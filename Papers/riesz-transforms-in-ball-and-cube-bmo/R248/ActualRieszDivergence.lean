import R248.ActualRieszCore

/-! Actual vector L² energy and Riesz divergence. The contraction constant
is exactly one, with no dimension factor from summing coordinates. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem finite_lp_sum_ae {d:ℕ} {ι:Type*} (s:Finset ι) (f:ι→L2Space d):
    (∑ i∈s,f i: L2Space d)=ᵐ[volume] fun x=>∑ i∈s,f i x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d)))
  | insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x hx hx'
    rw [hx,Pi.add_apply,hx']

def rieszDivergence {d:ℕ} (A:Fin d→L2Space d):L2Space d:=
  ∑ j:Fin d,riesz j (A j)

theorem riesz_divergence_fourier_ae {d:ℕ} (A:Fin d→L2Space d):
    R493.actualFourierL2 d (rieszDivergence A)=ᵐ[volume]
      fun ξ=>∑ j:Fin d,multiplier j ξ*(R493.actualFourierL2 d (A j)) ξ:=by
  classical
  unfold rieszDivergence
  rw [map_sum]
  have H:∀ᵐ ξ ∂(volume:Measure (Space d)),∀ j,
      (R493.actualFourierL2 d (riesz j (A j))) ξ=multiplier j ξ*(R493.actualFourierL2 d (A j)) ξ:=by
    rw [ae_all_iff]
    intro j
    rw [riesz_fourier]
    exact frequencyMultiply_ae _ _ _ _
  filter_upwards [finite_lp_sum_ae Finset.univ (fun j=>R493.actualFourierL2 d (riesz j (A j))),H] with ξ h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun j _=>h2 j)

theorem riesz_divergence_pointwise_sq {d:ℕ} (ξ:Space d) (a:Fin d→ℂ):
    ‖∑ j:Fin d,multiplier j ξ*a j‖^2≤∑ j:Fin d,‖a j‖^2:=by
  calc
    _≤(∑ j:Fin d,‖multiplier j ξ*a j‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _=(∑ j:Fin d,‖multiplier j ξ‖*‖a j‖)^2:=by simp only [norm_mul]
    _≤(∑ j:Fin d,‖multiplier j ξ‖^2)*(∑ j:Fin d,‖a j‖^2):=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _≤_:=mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (multiplier_vector_sq_le ξ)

theorem riesz_divergence_energy_le {d:ℕ} (A:Fin d→L2Space d):
    ‖rieszDivergence A‖^2≤∑ j:Fin d,‖A j‖^2:=by
  let F:=R493.actualFourierL2 d (rieszDivergence A)
  let G:Fin d→L2Space d:=fun j=>R493.actualFourierL2 d (A j)
  rw [←(R493.actualFourierL2 d).norm_map (rieszDivergence A)]
  change ‖F‖^2≤_
  have hG:∀ j,‖A j‖=‖G j‖:=fun j=>(R493.actualFourierL2 d).norm_map (A j) |>.symm
  simp only [hG]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_mono_ae (l2_norm_sq_integrable F) (integrable_finset_sum _ (fun _ _=>l2_norm_sq_integrable _))
  filter_upwards [riesz_divergence_fourier_ae A] with ξ hξ
  change ‖F ξ‖^2≤∑ j:Fin d,‖G j ξ‖^2
  rw [show F ξ=∑ j:Fin d,multiplier j ξ*G j ξ from hξ]
  exact riesz_divergence_pointwise_sq ξ _

theorem riesz_divergence_pairing {d:ℕ} (A:Fin d→L2Space d) (f:L2Space d):
    inner ℂ (rieszDivergence A) f= -∑ j:Fin d,inner ℂ (A j) (riesz j f):=by
  unfold rieszDivergence
  rw [sum_inner,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _=>riesz_skew_adjoint j _ _)

end
end R248.Actual
