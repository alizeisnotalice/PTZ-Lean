import R366.ThetaZeros
namespace R366
open Set Filter Complex
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

def thetaSlope (τ w₀ w:ℂ):ℂ :=
  if w=w₀ then deriv (theta τ) w₀ else theta τ w/(w-w₀)

theorem thetaSlope_continuous {τ w₀:ℂ} (hτ:0<τ.im) (h0:theta τ w₀=0):
    Continuous (thetaSlope τ w₀) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw:w=w₀
  · subst w
    obtain ⟨g,hg,hE⟩:=analytic_factor_linear ((theta_entire τ hτ).analyticAt w₀) h0
    have hEq:thetaSlope τ w₀=ᶠ[𝓝 w₀] g:=by
      filter_upwards [hE] with z hz
      by_cases h:z=w₀
      · subst z
        simp [thetaSlope,analytic_factor_deriv hg hE]
      · rw [thetaSlope,if_neg h,hz]
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)
    exact hg.continuousAt.congr hEq.symm
  · have he:(fun z=>theta τ z/(z-w₀))=ᶠ[𝓝 w] thetaSlope τ w₀:=by
      filter_upwards [continuousAt_id.eventually_ne hw] with z hz
      exact (if_neg hz).symm
    exact ((theta_entire τ hτ w).continuousAt.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hw)).congr he

lemma thetaSlope_factor {τ w₀:ℂ} (h0:theta τ w₀=0) (w:ℂ):
    theta τ w=(w-w₀)*thetaSlope τ w₀ w := by
  by_cases h:w=w₀
  · subst w
    simp [h0]
  · rw [thetaSlope,if_neg h]
    field_simp [sub_ne_zero.mpr h]

lemma zakW_sub (τ z w:ℂ):zakW τ z-zakW τ w=zakW τ (z-w) := by
  simp only [zakW,sub_im,sub_re,Complex.ofReal_sub]
  ring

lemma zakW_norm_upper (τ z:ℂ):‖zakW τ z‖≤(1+‖τ‖)*‖z‖ := by
  calc
    ‖zakW τ z‖≤‖(z.im:ℂ)‖+‖τ*(z.re:ℂ)‖:=norm_sub_le _ _
    _=|z.im|+‖τ‖*|z.re|:=by simp [norm_mul]
    _≤(1+‖τ‖)*‖z‖:=by nlinarith [abs_im_le_norm z,abs_re_le_norm z,norm_nonneg τ,
      mul_le_mul_of_nonneg_left (abs_re_le_norm z) (norm_nonneg τ)]

/-- Inverse real-linear bound in actual Euclidean norm. -/
lemma zakW_norm_lower {τ:ℂ} (hτ:0<τ.im) (z:ℂ):
    ‖z‖≤(1+(1+|τ.re|)/τ.im)*‖zakW τ z‖ := by
  let v:=zakW τ z
  have hi:v.im= -τ.im*z.re:=by simp [v,zakW,sub_im,mul_im]
  have hr:v.re=z.im-τ.re*z.re:=by simp [v,zakW,sub_re,mul_re]
  have h1:|z.re|≤‖v‖/τ.im:=by
    apply (le_div_iff₀ hτ).mpr
    have H:=abs_im_le_norm v
    rw [hi,abs_mul,abs_neg,abs_of_pos hτ] at H
    linarith
  have h2:|z.im|≤‖v‖+|τ.re| * (‖v‖/τ.im):=by
    have hEq:z.im=v.re+τ.re*z.re:=by linarith
    rw [hEq]
    calc
      |v.re+τ.re*z.re|≤|v.re|+|τ.re * z.re|:=abs_add_le _ _
      _=|v.re|+|τ.re| * |z.re|:=by rw [abs_mul]
      _≤‖v‖+|τ.re| * (‖v‖/τ.im):=add_le_add (abs_re_le_norm v) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have hZ:‖z‖≤|z.re|+|z.im|:=Complex.norm_le_abs_re_add_abs_im z
  calc
    ‖z‖≤|z.re|+|z.im|:=hZ
    _≤‖v‖/τ.im+(‖v‖+|τ.re| * (‖v‖/τ.im)):=add_le_add h1 h2
    _=(1+(1+|τ.re|)/τ.im)*‖v‖:=by ring

theorem theta_zak_comparable {τ:ℂ} (hτ:0<τ.im):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ z∈zakSquare,
       a*‖z-zakStar‖≤‖theta τ (zakW τ z)‖ ∧ ‖theta τ (zakW τ z)‖≤b*‖z-zakStar‖ := by
  let w₀:=zakW τ zakStar
  let F(z:ℂ):ℂ:=thetaSlope τ w₀ (zakW τ z)
  have hF:Continuous F:=(thetaSlope_continuous hτ (theta_zakStar_zero τ)).comp (zakW_continuous τ)
  have hF0:∀ z∈zakSquare,F z≠0:=by
    intro z hz
    by_cases H:zakW τ z=w₀
    · unfold F thetaSlope
      rw [if_pos H]
      exact theta_simple_zero hτ (theta_zakStar_zero τ)
    · unfold F thetaSlope
      rw [if_neg H]
      apply div_ne_zero _ (sub_ne_zero.mpr H)
      intro h
      have hz':= (theta_zak_zero_iff hτ hz).mp h
      exact H (by rw [hz'])
  obtain ⟨B,hB⟩:=zakSquare_compact.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨A,hA⟩:=zakSquare_compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun z=>(F z)⁻¹) zakSquare from hF.continuousOn.inv₀ hF0)
  let D:=1+(1+|τ.re|)/τ.im
  have hD:0<D:=by dsimp[D];positivity
  refine ⟨1/((1+max A 0)*D),(1+max B 0)*(1+‖τ‖),by positivity,by positivity,?_⟩
  intro z hz
  have hFact:theta τ (zakW τ z)=zakW τ (z-zakStar)*F z:=by
    calc
      theta τ (zakW τ z)=(zakW τ z-zakW τ zakStar)*F z:=thetaSlope_factor (theta_zakStar_zero τ) _
      _=_:=by rw [zakW_sub]
  have hInv:‖(F z)⁻¹‖≤1+max A 0:=(hA z hz).trans (by linarith [le_max_left A 0])
  rw [norm_inv] at hInv
  have hFn:0<‖F z‖:=norm_pos_iff.mpr (hF0 z hz)
  have h1:1≤(1+max A 0)*‖F z‖:=by
    have H:=mul_le_mul_of_nonneg_right hInv hFn.le
    rw [inv_mul_cancel₀ (ne_of_gt hFn)] at H
    exact H
  have h2:=zakW_norm_lower hτ (z-zakStar)
  change ‖z-zakStar‖≤D*‖zakW τ (z-zakStar)‖ at h2
  have h3:=zakW_norm_upper τ (z-zakStar)
  rw [hFact,norm_mul]
  constructor
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity : 0<(1+max A 0)*D)).mpr
    calc
      ‖z-zakStar‖≤D*‖zakW τ (z-zakStar)‖:=by simpa using h2
      _≤D*‖zakW τ (z-zakStar)‖*((1+max A 0)*‖F z‖):=le_mul_of_one_le_right (by positivity) h1
      _=‖zakW τ (z-zakStar)‖*‖F z‖*((1+max A 0)*D):=by ring
  · calc
      _≤((1+‖τ‖)*‖z-zakStar‖)*(1+max B 0):=
        mul_le_mul h3 ((hB z hz).trans (by linarith [le_max_left B 0])) (norm_nonneg _) (by positivity)
      _= _:=by ring

end
end R366
