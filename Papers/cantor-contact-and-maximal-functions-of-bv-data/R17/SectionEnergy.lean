import R17.OrientedFubini
import R17.BandLineEnergy

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

variable {n:ℕ}

/-- Actual line-section estimate lifted to the entire Euclidean integral
with a finite transverse volume. Every component is a real Lebesgue
integral and the measure-preserving affine chart is proved separately. -/
theorem oriented_section_energy (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {H:X (n+1)→ℝ} (hH:Integrable H volume)
    (hHm:Measurable H) (hHn:∀x,0≤H x)
    {R M:ℝ} (hR:0≤R) (hM:0≤M)
    (hS:Function.support H⊆closedBall a R)
    (hline:∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume)≤M):
    (∫x,H x ∂volume)≤(volume (closedBall (0:Fin n→ℝ) R)).toReal*M := by
  let F: (Fin n→ℝ)→ℝ:=fun z=>∫ t:ℝ,H (affineLineChart e i a (t,z)) ∂volume
  let Z:=closedBall (0:Fin n→ℝ) R
  have hFn : ∀z,0≤F z:=fun z=>integral_nonneg (fun t=>hHn _)
  have hFmeas:Measurable F := by
    have Hm : Measurable (fun p:(Fin n→ℝ)×ℝ=>H (affineLineChart e i a (p.2,p.1))) :=
      hHm.comp ((affineLineChart_preserving e i a).measurable.comp measurable_swap)
    exact Hm.stronglyMeasurable.integral_prod_right'.measurable
  have hzero:∀z∉Z,F z=0:=by
    intro z hz
    unfold F
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro t
    change H (affineLineChart e i a (t,z))=0
    by_contra hnon
    have Hx:=hS hnon
    have Hcoord:∀j,|z j|≤R:=(affineLineChart_ball_coords e i a Hx).2
    have hn:‖z‖≤R:=(pi_norm_le_iff_of_nonneg hR).mpr (fun j=>by simpa [Real.norm_eq_abs] using Hcoord j)
    exact hz (by simpa [Z,mem_closedBall,dist_zero_right] using hn)
  have hDom:∀z,F z≤Z.indicator (fun _=>M) z := by
    intro z
    by_cases hz:z∈Z
    · rw [indicator_of_mem hz]
      have heq : F z=∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        change H (a+lineChart e i (t,z))=_
        rw [lineChart_affine]
        congr 1;abel
      rw [heq]
      exact hline z hz
    · rw [indicator_of_notMem hz,hzero z hz]
  have hIind:Integrable (Z.indicator (fun _=>M)) volume:=by
    rw [integrable_indicator_iff (show MeasurableSet Z from measurableSet_closedBall)]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hI:Integrable F volume:=hIind.mono' hFmeas.aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hFn z)];exact hDom z)
  have hbound:=integral_mono hI hIind hDom
  rw [integral_indicator (show MeasurableSet Z from measurableSet_closedBall),
    setIntegral_const,Measure.real_def,smul_eq_mul] at hbound
  rw [integral_affine_line_sections e i a hH]
  have heq : (fun z:Fin n→ℝ=>∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume)=F:=by
    funext z
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change _=H (a+lineChart e i (t,z))
    rw [lineChart_affine e i t z]
    congr 1;abel
  rw [heq]
  exact hbound

/-- Disjoint consecutive real intervals have exactly additive real
integrals, even for merely integrable densities. -/
theorem partition_interval_integral {F:ℝ→ℝ} (hF:Integrable F volume)
    (a δ:ℝ) (hδ:0≤δ) (N:ℕ):
    (∫ x in Set.Ioc a (a+(N:ℝ)*δ),F x ∂volume)=
      ∑ k∈range N,∫ x in Set.Ioc (a+(k:ℝ)*δ) (a+((k+1:ℕ):ℝ)*δ),F x ∂volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h0:a≤a+(N:ℝ)*δ:=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)
    have h1:a+(N:ℝ)*δ≤a+((N+1:ℕ):ℝ)*δ:=by
      push_cast
      linarith
    have h2:a≤a+((N+1:ℕ):ℝ)*δ:=h0.trans h1
    have H:=intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (a:=a) (b:=a+(N:ℝ)*δ))
      (hF.intervalIntegrable (a:=a+(N:ℝ)*δ) (b:=a+((N+1:ℕ):ℝ)*δ))
    rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le h1,
      intervalIntegral.integral_of_le h2] at H
    rw [sum_range_succ,←ih]
    exact H.symm

/-- Finite-section total bound from the actual consecutive short interval
estimates and genuine support inclusion. -/
theorem finite_interval_energy {F:ℝ→ℝ} (hF:Integrable F volume)
    (a δ:ℝ) (hδ:0≤δ) (N:ℕ) {M:ℝ}
    (hS:Function.support F⊆Set.Ioc a (a+(N:ℝ)*δ))
    (hbound:∀ k<N,(∫ x in Set.Ioc (a+(k:ℝ)*δ) (a+((k+1:ℕ):ℝ)*δ),F x ∂volume)≤M):
    (∫x,F x ∂volume)≤(N:ℝ)*M := by
  have heq : (∫x,F x ∂volume)=∫ x in Set.Ioc a (a+(N:ℝ)*δ),F x ∂volume:=by
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈Set.Ioc a (a+(N:ℝ)*δ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact not_not.mp (fun hn=>hx (hS hn))
  rw [heq,partition_interval_integral hF a δ hδ N]
  exact (sum_le_sum fun k hk=>hbound k (mem_range.mp hk)).trans_eq
    (by simp [nsmul_eq_mul])

end
end R17
