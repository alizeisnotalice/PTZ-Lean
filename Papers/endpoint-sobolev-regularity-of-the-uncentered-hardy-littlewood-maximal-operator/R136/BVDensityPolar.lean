import R136.ActualBV
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def vectorDensity {d:ℕ} (μ:Measure (BVSpace d)) (F:BVSpace d→BVSpace d):Measure (BVSpace d):=
  μ.withDensity (fun x=>ENNReal.ofReal ‖F x‖)

def unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):BVSpace d:=
  ‖F x‖⁻¹ • F x

lemma vectorDensity_finite {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Integrable F μ):vectorDensity μ F univ < ⊤:=by
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have H:=hF.2
  exact (hasFiniteIntegral_iff_norm F).mp H

lemma unitVectorOf_measurable {d:ℕ} {F:BVSpace d→BVSpace d} (hF:Measurable F):Measurable (unitVectorOf F):=
  hF.norm.inv.smul hF

lemma unitVectorOf_unit {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d} (hF:Measurable F):
    ∀ᵐ x ∂vectorDensity μ F,‖unitVectorOf F x‖=1:=by
  unfold vectorDensity
  rw [ae_withDensity_iff hF.norm.ennreal_ofReal]
  apply Eventually.of_forall
  intro x hx
  have hn:‖F x‖≠0:=by intro h;apply hx;simp [h]
  rw [unitVectorOf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]

lemma norm_smul_unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):
    ‖F x‖ • unitVectorOf F x=F x:=by
  by_cases hx:F x=0
  · simp [unitVectorOf,hx]
  · rw [unitVectorOf,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma vectorDensity_test {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (unitVectorOf F x) v ∂vectorDensity μ F) =
      ∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ:=by
  unfold vectorDensity
  rw [integral_withDensity_eq_integral_toReal_smul hF.norm.ennreal_ofReal (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (ENNReal.ofReal ‖F x‖).toReal • (φ x*@inner ℝ _ _ (unitVectorOf F x) v)=φ x*@inner ℝ _ _ (F x) v
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,mul_left_comm,
    ←real_inner_smul_left,norm_smul_unitVectorOf]

/-- Convert an actual finite reference-measure vector density satisfying
the distributional test identity to the canonical unit polar certificate. -/
def densityPolar {d:ℕ} {u:BVSpace d→ℝ} (μ:Measure (BVSpace d))
    (F:BVSpace d→BVSpace d) (hF:Measurable F) (hI:Integrable F μ)
    (hIBP:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v ∂volume)=∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ):
    PolarGradient univ u where
  mass:=vectorDensity μ F
  finite:=vectorDensity_finite hI
  supported:=by simp
  polar:=unitVectorOf F
  polar_measurable:=unitVectorOf_measurable hF
  polar_unit:=unitVectorOf_unit hF
  ibp:=by intro φ hφ hK hs v;rw [vectorDensity_test hF];exact hIBP φ hφ hK v

lemma vectorDensity_zero_ae {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (h0:vectorDensity μ F A=0):∀ᵐ x ∂μ.restrict A,F x=0:=by
  rw [vectorDensity,withDensity_apply _ hA,lintegral_eq_zero_iff hF.norm.ennreal_ofReal] at h0
  filter_upwards [h0] with x hx
  have H:‖F x‖ ≤ 0:=ENNReal.ofReal_eq_zero.mp hx
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

end
end R136
