import R263.ActualNorm
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma radius_neg {d:ℕ} (x:Space d):radius (-x)=radius x := by
  unfold radius radiusSq
  simp [Pi.neg_apply,neg_sq]
lemma radius_sub_comm {d:ℕ} (x y:Space d):radius (x-y)=radius (y-x):=by
  rw [← radius_neg (y-x),neg_sub]
lemma radius_triangle {d:ℕ} (x y:Space d):radius (x+y)≤radius x+radius y := by
  let e:=EuclideanSpace.measurableEquiv (Fin d)
  have h1:radius x=‖e.symm x‖ := by rw [← radius_eq_euclidean,e.apply_symm_apply]
  have h2:radius y=‖e.symm y‖ := by rw [← radius_eq_euclidean,e.apply_symm_apply]
  have h3:radius (x+y)=‖e.symm x+e.symm y‖ := by
    rw [← radius_eq_euclidean]
    rfl
  rw [h1,h2,h3]
  exact norm_add_le _ _

lemma cone_density_compare {d:ℕ} {t α:ℝ} (ht:0<t) (hα:0≤α) (x y z:Space d)
    (hxy:radius (y-x)≤α*t):
    poissonDensity t y z ≤ ENNReal.ofReal ((2+2*α^2)^(((d:ℝ)+1)/2))*poissonDensity t x z := by
  have htri:radius (x-z)≤radius (y-x)+radius (y-z) := by
    rw [radius_sub_comm y x,show x-z=(x-y)+(y-z) by abel]
    exact radius_triangle _ _
  unfold poissonDensity
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let m:ℝ:=((d:ℝ)+1)/2
  have hm:0 < m:=by dsimp[m];positivity
  have hA:0<t^2+radiusSq (x-z):=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (radiusSq_nonneg _)
  have hB:0<t^2+radiusSq (y-z):=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (radiusSq_nonneg _)
  have hF:0<2+2*α^2:=by positivity
  have hc':t^2+radiusSq (x-z)≤(2+2*α^2)*(t^2+radiusSq (y-z)):=by
    simpa only [radius_sq] using cone_comparison_sq ht.le hα (radius_nonneg _) hxy
      (radius_nonneg _) htri (radius_nonneg _)
  have hPow:=Real.rpow_le_rpow hA.le hc' hm.le
  rw [Real.mul_rpow hF.le hB.le] at hPow
  unfold poissonKernel
  change Gamma m/Real.pi^m*t/(t^2+radiusSq (y-z))^m ≤
    (2+2*α^2)^m*(Gamma m/Real.pi^m*t/(t^2+radiusSq (x-z))^m)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hA _)).mpr
  have hconst:0≤Gamma m/Real.pi^m*t:=mul_nonneg (div_nonneg (Gamma_pos_of_pos hm).le (Real.rpow_nonneg Real.pi_pos.le _)) ht.le
  have H:=mul_le_mul_of_nonneg_left hPow hconst
  nlinarith

lemma conePos_compare {d:ℕ} {t α:ℝ} (ht:0<t) (hα:0≤α) (x y:Space d)
    (hxy:radius (y-x)≤α*t) {g:Space d→ℝ≥0∞} (hg:Measurable g):
    poissonPos t g y≤ENNReal.ofReal ((2+2*α^2)^(((d:ℝ)+1)/2))*poissonPos t g x := by
  unfold poissonPos
  have hM:Measurable (fun z:Space d=>poissonDensity t x z*g z) :=
    (poissonDensity_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hg
  rw [← lintegral_const_mul _ hM]
  apply lintegral_mono
  intro z
  change poissonDensity t y z*g z≤ENNReal.ofReal ((2+2*α^2)^(((d:ℝ)+1)/2))*(poissonDensity t x z*g z)
  rw [← mul_assoc]
  exact mul_le_mul_right' (cone_density_compare ht hα x y z hxy) _

theorem finite_dim_bound_actual (d:ℕ) {p α:ℝ} (hp:1<p) (hα:0≤α):
    poissonNorm d p α≠⊤ := by
  have hp0:0<p:=by linarith
  let C:ℝ≥0∞:=ENNReal.ofReal ((2+2*α^2)^(((d:ℝ)+1)/2))*96
  let Q:=C^p*ENNReal.ofReal (hopfConstant p)
  have hQ:Q≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top (b:=Q^(1/p)) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ)
  apply sInf_le
  intro f hf
  obtain ⟨g,hg,he⟩:=measurable_norm_rep hf
  have hpt(x:Space d):coneMax α f x≤C*heatContinuousMax g x := by
    apply coneMax_le
    intro t ht y hxy
    calc
      _ ≤ poissonPos t (fun z=>‖f z‖ₑ) y:=poissonP_norm_le ht f y
      _ = poissonPos t g y:=(poissonPos_ae_congr _ _ he).symm
      _ ≤ _ := (conePos_compare ht hα x y hxy hg).trans
        (by change _≤C*heatContinuousMax g x
            unfold C
            rw [mul_assoc]
            exact mul_le_mul_left' (poisson_vertical_pointwise ht hg x) _)
  have hQp:(Q^(1/p))^p=Q:=by rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one]
  rw [hQp]
  unfold coneEnergy inputEnergy
  have hin:(∫⁻ x,g x^p)=∫⁻ x,‖f x‖ₑ^p:=by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  calc
    _ ≤ ∫⁻ x,C^p*heatContinuousMax g x^p := by
      apply lintegral_mono
      intro x
      change coneMax α f x^p≤C^p*heatContinuousMax g x^p
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      exact ENNReal.rpow_le_rpow (hpt x) hp0.le
    _ = C^p*(∫⁻ x,heatContinuousMax g x^p) := by
      rw [lintegral_const_mul _ ((heatContinuousMax_measurable hg).pow_const _)]
    _ ≤ C^p*(ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p)) :=
      mul_le_mul_left' (heatContinuousMax_energy hg hp) _
    _ = _ := by unfold Q;rw [hin,mul_assoc]

lemma actualNorm_lower_of_test {d:ℕ} {p α:ℝ} (hp:0<p) (f:Space d→ℂ)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hE0:inputEnergy p f≠0)
    (hEfin:inputEnergy p f≠⊤) (C:ℝ≥0∞) (hbound:C^p*inputEnergy p f≤coneEnergy p α f):
    C≤poissonNorm d p α := by
  apply le_sInf
  intro B hB
  have hi: C^p*inputEnergy p f≤B^p*inputEnergy p f:=hbound.trans (hB _ hf)
  have hpw:C^p≤B^p:=(ENNReal.mul_le_mul_right hE0 hEfin).mp hi
  exact (ENNReal.strictMono_rpow_of_pos hp).le_iff_le.mp hpw

end
end R263
