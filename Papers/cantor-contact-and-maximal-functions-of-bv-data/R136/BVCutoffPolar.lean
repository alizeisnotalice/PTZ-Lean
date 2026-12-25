import R136.ActualR136TheoremOne
import R136.BVGradientFromSup
import R136.BVRestriction
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma compact_cutoff_integrable {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hφ:Continuous φ) (hK:HasCompactSupport φ):Integrable (fun x=>φ x*u x) volume:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport φ) ?_).mp
  · exact (hu.integrableOn_isCompact hK).bdd_mul hφ.aestronglyMeasurable.restrict ⟨B,hB⟩
  · intro x hx
    exact subset_tsupport _ (show φ x≠0 by
      intro hz
      exact hx (by simp [hz]))

/-- True global finite variation for a compact smooth cutoff of any locally
integrable function with an actual finite distributional gradient. -/
theorem actualBV_compact_cutoff {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ):∃ H:PolarGradient univ (fun x=>φ x*u x),True:=by
  let w:=fun x=>φ x*u x
  have hw:Integrable w volume:=compact_cutoff_integrable hu hφ.continuous hK
  obtain ⟨A,hA⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hA0:0≤A:=(norm_nonneg (φ 0)).trans (hA 0)
  let D (i:Fin d):ℝ:=∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|
  let C (i:Fin d):ℝ:=A*(G.mass univ).toReal+D i
  have hD (i:Fin d):0≤D i:=integral_nonneg fun _=>abs_nonneg _
  obtain ⟨H,_⟩:=actualGradient_of_sup_actions w hw.locallyIntegrable C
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
      have hT:=distribution_test_mass_bound G h hh hhK (subset_univ _) (B:=A*B) (mul_nonneg hA0 hB)
        (fun x=>by rw [show h x=φ x*ψ.1 x by rfl,norm_mul];exact mul_le_mul (hA x) (by simpa only [Real.norm_eq_abs] using hBound x) (norm_nonneg _) hA0) v
      rw [hv,mul_one,hE] at hT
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
  exact ⟨H,trivial⟩

lemma strongApproxValue_of_eventuallyEq {d:ℕ} {u w:BVSpace d→ℝ}
    {x:BVSpace d} {L:ℝ} (he:u=ᶠ[𝓝 x]w)
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp he
  unfold strongApproxValue at *
  apply hL.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  congr 1
  apply setLIntegral_congr_fun measurableSet_ball
  exact Eventually.of_forall (fun y hy=>by rw [hE (ball_subset_ball hr.2.le hy)])

theorem actualBV_diffuse_local_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  have HA(k:ℕ):∀ᵐ x ∂ν,x∈ball (0:BVSpace (n+1)) (k+1:ℝ)→∃ L:ℝ,strongApproxValue u x L:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:BVSpace (n+1)) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨H,_⟩:=actualBV_compact_cutoff hu G hφ hK
    have hI:=compact_cutoff_integrable hu hφ.continuous hK
    filter_upwards [actualBV_diffuse_strongApprox_ae hI H ν hH] with x hx hxB
    obtain ⟨L,hL⟩:=hx
    refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
    filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
    change φ y*u y=u y
    rw [hOne y (ball_subset_closedBall hy),one_mul]
  have H:=ae_all_iff.mpr HA
  filter_upwards [H] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖ 
  exact hx k (by simp only [mem_ball,dist_zero_right];linarith)

end
end R136
