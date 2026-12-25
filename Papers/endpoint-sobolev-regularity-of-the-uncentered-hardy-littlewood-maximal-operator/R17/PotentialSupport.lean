import R17.PotentialRepresentation
import R17.PotentialNorm

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The source bump's convex support enclosure is respected by the
actual kernel, exactly (not merely an enlarged radial bound). -/
theorem potentialKernel_support {ψ:X d→ℝ} {U:Set (X d)} (hU:Convex ℝ U)
    (hS:Function.support ψ⊆U) {x y:X d} (hx:x∈U) (hy:y∉U) :
    potentialKernel ψ x y=0 := by
  have hzero:∀t∈Ioc (0:ℝ) 1,ψ (x+t⁻¹ • (y-x))=0 := by
    intro t ht
    by_contra hne
    let z:=x+t⁻¹ • (y-x)
    have hz:z∈U:=hS hne
    have hcomb := hU hx hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have he:(1-t) • x+t • z=y := by
      unfold z
      rw [sub_smul,smul_add,smul_smul,mul_inv_cancel₀ ht.1.ne',one_smul,one_smul]
      abel
    exact hy (he ▸ hcomb)
  have H:(∫ t in Ioc (0:ℝ) 1,t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume)=0:=by
    calc
      _= ∫ _t:ℝ in Ioc (0:ℝ) 1,(0:ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [hzero t ht,mul_zero]
      _=0:=integral_zero _ _
  simp [potentialKernel,potentialIntegral,H]

/-- Scoped support form of the fixed-bump representation. It is valid
on a closed convex geometric receiver U containing the bump. -/
theorem potential_representation_on {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ)
    (hnorm:∫ z,ψ z ∂volume=1) {U:Set (X d)} (hU:Convex ℝ U)
    (hUm:MeasurableSet U) (hS:Function.support ψ⊆U) {x:X d} (hx:x∈U):
    g x-(∫ z,ψ z*g z ∂volume)=
      ∫ y in U,fderiv ℝ g y (potentialKernel ψ x y) ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm,
    ←integral_indicator hUm]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:y∈U
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    change fderiv ℝ g y (potentialKernel ψ x y)=0
    rw [potentialKernel_support hU hS hx hy,map_zero]

/-- Integrability in the source variable, with the actual singularity
r^{1-d}, whenever the receiver and support lie in the same fixed ball. -/
theorem potentialKernel_integrable_source {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤B)
    {x:X d} (hx:‖x‖≤R) :
    IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume := by
  let q:=1-(d:ℝ)
  have hI:(∫⁻ y,nearRadial x (3*R) q y ∂volume)<⊤ := by
    rw [nearRadial_integral _ (by positivity:0<3*R) (by dsimp [q];linarith:0<q+(d:ℝ))]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top
  have H : ∀y∈closedBall (0:X d) R, ‖potentialKernel ψ x y‖ₑ≤
      ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y := by
    intro y hy
    have hyn:‖y‖≤R:=by simpa using hy
    have H := potentialKernel_size_moment_point hψ hB hR hS hbound (p:=1) zero_lt_one hx
      (y:=y) (T:=3*R) (by have H:=norm_sub_le x y;linarith)
    rw [Real.rpow_one,Real.rpow_one,mul_one,ofReal_norm_eq_enorm] at H
    -- radial symmetry: the preceding bound used x as receiver and y as source.
    unfold nearRadial at H ⊢
    by_cases hxy:x=y
    · subst y
      simp [potentialKernel_self]
    · have hp:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hT:‖x-y‖<3*R:=by have H:=norm_sub_le x y;linarith
      rw [indicator_of_mem (show y∈{z:X d|0<‖z-x‖∧‖z-x‖<3*R} from
        by change 0<‖y-x‖∧‖y-x‖<3*R;rw [norm_sub_rev y x];exact ⟨hp,hT⟩),norm_sub_rev y x]
      rw [indicator_of_mem (show x∈{z:X d|0<‖z-y‖∧‖z-y‖<3*R} from ⟨hp,hT⟩)] at H
      exact H
  refine ⟨((potentialKernel_measurable hψ).comp (measurable_const.prod_mk measurable_id)).aestronglyMeasurable,?_⟩
  apply hasFiniteIntegral_iff_enorm.2
  have H' := lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall H)):∀ᵐ y∂(volume:Measure (X d)).restrict (closedBall 0 R), ‖potentialKernel ψ x y‖ₑ≤ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y)
  refine (H'.trans (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))).trans_lt ?_
  rw [lintegral_const_mul _ (nearRadial_measurable _ _ _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI

end
end R17
