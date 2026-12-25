import R136.ActualBV
namespace R136
open MeasureTheory Set Metric Filter Real Function
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 600000

/-- Restrict the actual distributional gradient to an open subregion. The
support condition is applied to the actual test function, not an abstract
variation operator. -/
def restrictPolar {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ} (G:PolarGradient D u)
    (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D):PolarGradient A u where
  mass:=G.mass.restrict A
  finite:=(Measure.restrict_le_self (s:=A) (μ:=G.mass) univ).trans_lt G.finite
  supported:=by rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=ae_restrict_of_ae G.polar_unit
  ibp:=by
    intro φ hφ hK hsupp v
    rw [G.ibp φ hφ hK (hsupp.trans hAD) v,←integral_indicator hA]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hφ0:φ x=0:=by
        by_contra h
        exact hx (hsupp (subset_closure (mem_support.mpr h)))
      change φ x*@inner ℝ _ _ (G.polar x) v=0
      rw [hφ0,zero_mul]

lemma restrictPolar_mass_eq {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D) (B:Set (BVSpace d))
    (hB:MeasurableSet B):
    (restrictPolar G A hA hAD).mass B=G.mass (B∩A) :=
  Measure.restrict_apply hB

lemma actualBVOn_of_actualBV {d:ℕ} {u:BVSpace d→ℝ} (h:ActualBV u)
    (D:Set (BVSpace d)) (hD:MeasurableSet D):ActualBVOn D u := by
  obtain ⟨hu,⟨G⟩⟩:=h
  exact ⟨hu.locallyIntegrable.locallyIntegrableOn D,⟨restrictPolar G D hD (subset_univ _)⟩⟩

/-- For concrete polar gradients the size of a directional test action is
bounded by the actual mass times the supremum of the test and direction norm. -/
lemma distribution_test_mass_bound {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hS:tsupport φ⊆D) {B:ℝ} (hB:0≤B) (hb:∀ x,‖φ x‖≤B)
    (v:BVSpace d):
    |∫ x,u x*fderiv ℝ φ x v ∂volume|≤B*‖v‖*(G.mass univ).toReal := by
  have h:=G.ibp φ hφ hK hS v
  rw [← abs_neg, h,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have he:(∫ _x:BVSpace d,B*‖v‖ ∂G.mass)=B*‖v‖*(G.mass univ).toReal:=by rw [integral_const,smul_eq_mul,Measure.real_def,mul_comm]
  rw [← he]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (integrable_const _)
  filter_upwards [G.polar_unit] with x hx
  rw [norm_mul]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul,←Real.norm_eq_abs] at H
  exact mul_le_mul (hb x) H (norm_nonneg _) hB

end
end R136
