import R136.SmoothAnnularCutoff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Local signed distribution product bound for actual tests; the cutoff
support, not a global variation norm, determines the first term. -/
theorem actualBV_cutoff_mass_bound {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) {K:Set (BVSpace d)} (hKm:MeasurableSet K) (hKS:tsupport φ⊆K)
    (A:ℝ) (hA0:0≤A) (hA:∀ x,‖φ x‖≤A) :
    ∃ H:PolarGradient univ (fun x=>φ x*u x),
      H.mass univ≤∑ i:Fin d,ENNReal.ofReal (3*(A*(G.mass K).toReal+
        ∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|)):=by
  let w:=fun x=>φ x*u x
  have hw:Integrable w volume:=compact_cutoff_integrable hu hφ.continuous hK
  let D (i:Fin d):ℝ:=∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|
  let C (i:Fin d):ℝ:=A*(G.mass K).toReal+D i
  have hD (i:Fin d):0≤D i:=integral_nonneg fun _=>abs_nonneg _
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions w hw.locallyIntegrable C
    (fun i=>add_nonneg (mul_nonneg hA0 ENNReal.toReal_nonneg) (hD i)) (by
      intro i ψ B hB hBound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      let h:=fun x:BVSpace d=>φ x*ψ.1 x
      have hh:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) h:=hφ.mul ψ.2.1
      have hhK:HasCompactSupport h:=hK.mul_right
      have hprod:∀ x,fderiv ℝ h x v=φ x*fderiv ℝ ψ.1 x v+ψ.1 x*fderiv ℝ φ x v:=by
        intro x
        unfold h
        rw [fderiv_mul (hφ.differentiable (by norm_num) x) (ψ.2.1.differentiable (by norm_num) x)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      have hI:Integrable (fun x=>w x*fderiv ℝ ψ.1 x v) volume:=
        local_test_product_integrable hw.locallyIntegrable ψ.1 (ψ.2.1.of_le (by norm_num)) ψ.2.2 v
      have hJ:Integrable (fun x=>u x*fderiv ℝ φ x v) volume:=
        local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v
      have hJ':Integrable (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v)) volume:=
        hJ.bdd_mul ψ.2.1.continuous.aestronglyMeasurable ⟨B,fun x=>by simpa [Real.norm_eq_abs] using hBound x⟩
      have hE: (∫ x,u x*fderiv ℝ h x v)=(∫ x,w x*fderiv ℝ ψ.1 x v)+(∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)):=by
        rw [←integral_add hI hJ']
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change u x*fderiv ℝ h x v=w x*fderiv ℝ ψ.1 x v+ψ.1 x*(u x*fderiv ℝ φ x v)
        rw [hprod]
        unfold w
        ring
      have hS:tsupport h⊆K:=by
        apply (tsupport_mul_subset_left (f:=φ) (g:=ψ.1)).trans hKS
      have hT:=distribution_test_mass_bound (restrictPolar G K hKm (subset_univ _)) h hh hhK hS (B:=A*B) (mul_nonneg hA0 hB)
        (fun x=>by rw [show h x=φ x*ψ.1 x by rfl,norm_mul];exact mul_le_mul (hA x) (by simpa only [Real.norm_eq_abs] using hBound x) (norm_nonneg _) hA0) v
      change |∫ x,u x*fderiv ℝ h x v|≤A*B*‖v‖*((G.mass.restrict K) univ).toReal at hT
      rw [hv,mul_one,Measure.restrict_apply_univ,hE] at hT
      have hJbound:|∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)|≤B*D i:=by
        calc
          _≤∫ x,‖ψ.1 x*(u x*fderiv ℝ φ x v)‖:=by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v))
          _≤∫ x,B*|u x*fderiv ℝ φ x v|:=by
            apply integral_mono hJ'.norm (hJ.abs.const_mul B)
            intro x
            change ‖ψ.1 x*(u x*fderiv ℝ φ x v)‖≤B*|u x*fderiv ℝ φ x v|
            rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)
          _=B*D i:=integral_const_mul _ _
      change |-(∫ x,w x*fderiv ℝ ψ.1 x v)|≤C i*B
      rw [abs_neg]
      let X:ℝ:=∫ x,w x*fderiv ℝ ψ.1 x v
      let Y:ℝ:=∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)
      change |X|≤C i*B
      have hXY:|X|≤|X+Y|+|Y|:=by
        calc
          _=|(X+Y)-Y|:=by rw [add_sub_cancel_right]
          _≤|X+Y|+|Y|:=abs_sub _ _
      unfold C
      nlinarith [hT,hJbound])
  exact ⟨H,hH⟩


end
end R136
