import R136.BlowupNormalize
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def negativePolar {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u):PolarGradient univ (fun x=> -u x):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=fun x=> -G.polar x
           polar_measurable:=G.polar_measurable.neg
           polar_unit:=by filter_upwards [G.polar_unit] with x hx;simpa using hx
           ibp:=?_ }
  intro φ hφ hK hs v
  simp only [neg_mul,integral_neg,neg_neg,inner_neg_left,mul_neg]
  have H:=G.ibp φ hφ hK hs v
  linarith

lemma strongApproxValue_neg {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun x=> -u x) x (-L):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [neg_sub_neg,abs_sub_comm]

lemma integral_hardMin_neg_split {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min (-u x) 0*fderiv ℝ φ x v):=by
  change (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min ((-u) x) 0*fderiv ℝ φ x v)
  rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change u x*fderiv ℝ φ x v=min (u x) 0*fderiv ℝ φ x v-min (-u x) 0*fderiv ℝ φ x v
  rcases le_total (u x) 0 with h|h
  · rw [min_eq_left h,min_eq_right (by linarith:0 ≤  -u x)];ring
  · rw [min_eq_right h,min_eq_left (by linarith: -u x ≤ 0)];ring

/-- Local test action vanishing bound on any set of true zero approximate
value. No distribution derivative chain rule or coarea assumption. -/
theorem level_zero_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A D:Set (BVSpace d)}
    (hA:MeasurableSet A) (hD:MeasurableSet D) (ha:∀ x∈A,strongApproxValue u x 0)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,|φ x| ≤ 1) (v:BVSpace d):
    |∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 2*‖v‖*(G.mass (D\A)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H1:=hardMin_action_bound hu G hD hA (l:=0) (fun x hx=>⟨0,le_rfl,ha x hx⟩) φ hφ hK hs hb v
  have H2:=hardMin_action_bound hu.neg (negativePolar G) hD hA (l:=0) (fun x hx=>⟨0,le_rfl,by simpa using strongApproxValue_neg (ha x hx)⟩) φ hφ hK hs hb v
  change ENNReal.ofReal |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ENNReal.ofReal ‖v‖*(ENNReal.ofReal 1*G.mass (D\A)) at H2
  simp only [ENNReal.ofReal_one,one_mul] at H1 H2
  have H1':|∫ x,min (u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H1
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  have H2':|∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H2
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  rw [←G.ibp φ hφ hK (subset_univ _) v,abs_neg,integral_hardMin_neg_split hu φ hφ hK v]
  let a : ℝ := ∫ x,min (u x) 0*fderiv ℝ φ x v
  let b : ℝ := ∫ x,min (-u x) 0*fderiv ℝ φ x v
  change |a-b| ≤ 2*‖v‖*(G.mass (D\A)).toReal
  have H : |a-b| ≤ |a|+|b| := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le a (-b)
  have h1 : |a| ≤ ‖v‖ * (G.mass (D\A)).toReal := H1'
  have h2 : |b| ≤ ‖v‖ * (G.mass (D\A)).toReal := H2'
  exact H.trans (by linarith only [h1,h2])


end
end R136
