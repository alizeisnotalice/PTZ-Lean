import R17.PotentialMoment

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialMomentConstant (d:ℕ) (B L R:ℝ) : ℝ≥0∞ :=
  let p:=potentialExponent d
  ((ENNReal.ofReal (2^p))*ENNReal.ofReal ((potentialSizeConstant d B R)^p) *2*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1))*ENNReal.ofReal (4^(p/2)/(p/2)))+
  ENNReal.ofReal ((potentialDiffConstant d B L R)^p)*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1))*ENNReal.ofReal (2^(-p/2)/(p/2))

lemma potentialMomentConstant_finite (d:ℕ) [Nonempty (Fin d)] (B L R:ℝ):
    potentialMomentConstant d B L R<⊤ := by
  unfold potentialMomentConstant
  dsimp only
  exact ENNReal.add_lt_top.mpr ⟨
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (by norm_num))
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)) ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)) ENNReal.ofReal_lt_top⟩

lemma potential_near_diff_bound {ψ:X d→ℝ} {B R:ℝ} (hψ:Measurable ψ)
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {p:ℝ} (hp:0<p) {x y y':X d}
    (hx:‖x‖≤R) (hh:0<‖y-y'‖) (hnear:‖x-y‖≤2*‖y-y'‖) :
    ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤
      (ENNReal.ofReal (2^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p))*
      nearRadial y (4*‖y-y'‖) ((1-(d:ℝ))*p) x+
      (ENNReal.ofReal (2^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p))*
      nearRadial y' (4*‖y-y'‖) ((1-(d:ℝ))*p) x := by
  have htri:‖x-y'‖≤‖x-y‖+‖y-y'‖:=by
    have H:=norm_add_le (x-y) (y-y')
    rwa [show x-y+(y-y')=x-y' by abel] at H
  have h1:=potentialKernel_size_moment_point hψ hB hR hS hbound hp hx (y:=y)
    (T:=4*‖y-y'‖) (by linarith)
  have h2:=potentialKernel_size_moment_point hψ hB hR hS hbound hp hx (y:=y')
    (T:=4*‖y-y'‖) (by linarith)
  have H:=power_norm_sub_le (a:=potentialKernel ψ x y) (b:=potentialKernel ψ x y') hp
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    Real.mul_rpow (by norm_num:0≤(2:ℝ)) (norm_nonneg _),
    Real.mul_rpow (by norm_num:0≤(2:ℝ)) (norm_nonneg _),
    ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^p),ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^p)]
  simpa only [mul_assoc] using add_le_add (mul_le_mul_left' h1 (ENNReal.ofReal (2^p)))
    (mul_le_mul_left' h2 (ENNReal.ofReal (2^p)))

lemma potential_far_diff_bound {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {p:ℝ} (hp:0<p) {x y y':X d}
    (hx:‖x‖≤R) (hfar:2*‖y-y'‖<‖x-y‖) :
    ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤
      (ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (‖y-y'‖^p))*
      farRadial y (2*‖y-y'‖) (-(d:ℝ)*p) x := by
  unfold farRadial
  rw [indicator_of_mem (show x∈{x:X d|2*‖y-y'‖<‖x-y‖} from hfar)]
  have H:=Real.rpow_le_rpow (norm_nonneg _)
    (potentialKernel_difference hψ hB hR hS hbound hx hfar) hp.le
  have hC:=potential_diff_nonneg d hB L.coe_nonneg hR
  rw [Real.mul_rpow (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hC (norm_nonneg _),←Real.rpow_mul (norm_nonneg _)] at H
  refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]

/-- Actual source kernel Hölder-1/2 modulus in L^{p*}, expressed
as the p*-th moment, valid for every pair of source points.
Both near singularities and the entire exterior tail are included. -/
theorem potentialKernel_difference_moment {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) (hd:1≤d) (y y':X d) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p) ∂volume)
      ≤potentialMomentConstant d B (L:ℝ) R*ENNReal.ofReal (‖y-y'‖^(p/2)) := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p) ∂volume)≤_
  have hp:0<p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  by_cases he:y=y'
  · subst y'
    simp [Real.zero_rpow hp.ne']
  have hh:0<‖y-y'‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let h:=‖y-y'‖
  let P:=ENNReal.ofReal ((2:ℝ)^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p)
  let D:=ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (h^p)
  let N:=fun x:X d=>P*nearRadial y (4*h) ((1-(d:ℝ))*p) x
  let N':=fun x:X d=>P*nearRadial y' (4*h) ((1-(d:ℝ))*p) x
  let F:=fun x:X d=>D*farRadial y (2*h) (-(d:ℝ)*p) x
  have hN:Measurable N:=measurable_const.mul (nearRadial_measurable _ _ _)
  have hN':Measurable N':=measurable_const.mul (nearRadial_measurable _ _ _)
  have hF:Measurable F:=measurable_const.mul (farRadial_measurable _ _ _)
  have hpoint:∀x∈closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)
      ≤N x+N' x+F x := by
    intro x hx
    have hnorm:‖x‖≤R:=by simpa using hx
    by_cases hnear:‖x-y‖≤2*h
    · exact (potential_near_diff_bound hψ.continuous.measurable hB hR hS hbound hp hnorm hh hnear).trans
        (le_add_of_nonneg_right (zero_le _))
    · exact (potential_far_diff_bound hψ hB hR hS hbound hp hnorm (lt_of_not_ge hnear)).trans
        (le_add_of_nonneg_left (zero_le _))
  have H:=lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr
    (Eventually.of_forall hpoint)):∀ᵐ x ∂(volume:Measure (X d)).restrict (closedBall 0 R),
      ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤N x+N' x+F x)
  refine H.trans ((lintegral_mono' Measure.restrict_le_self
    (fun _=>le_rfl)).trans ?_)
  rw [lintegral_add_left (hN.add hN'),lintegral_add_left hN]
  unfold N N' F
  rw [lintegral_const_mul _ (nearRadial_measurable _ _ _),lintegral_const_mul _ (nearRadial_measurable _ _ _),
    lintegral_const_mul _ (farRadial_measurable _ _ _)]
  have hq : (1-(d:ℝ))*p+(d:ℝ)=p/2:=(potentialExponent_identities hd).1
  have hq' : -(d:ℝ)*p+(d:ℝ)= -p/2:=(potentialExponent_identities hd).2
  rw [nearRadial_integral _ (by dsimp [h];positivity:0<4*h) (by rw [hq];positivity),
    nearRadial_integral _ (by dsimp [h];positivity:0<4*h) (by rw [hq];positivity),
    farRadial_integral _ (by dsimp [h];positivity:0<2*h) (by rw [hq'];linarith),hq,hq']
  have hh0:0<h:=hh
  have HH1 : ENNReal.ofReal ((4*h)^(p/2)/(p/2))=
      ENNReal.ofReal (4^(p/2)/(p/2))*ENNReal.ofReal (h^(p/2)) := by
    rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) hh0.le,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have HH2 : ENNReal.ofReal (h^p)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2))=
      ENNReal.ofReal (2^(-p/2)/(p/2))*ENNReal.ofReal (h^(p/2)) := by
    rw [show -p/2= -(p/2) by ring,neg_div_neg_eq,Real.mul_rpow (by norm_num:0≤(2:ℝ)) hh0.le,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    have he : h^p*h^(-(p/2))=h^(p/2) := by
      rw [←Real.rpow_add hh0]
      congr 1
      ring
    rw [show h^p*(2^(-(p/2))*h^(-(p/2))/(p/2))=
      2^(-(p/2))/(p/2)*(h^p*h^(-(p/2))) by ring,he]
  rw [HH1]
  unfold D
  rw [show ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (h^p)*
      ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2)))=
    ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*((d:ℝ≥0∞)*volume (ball (0:X d) 1))*
      (ENNReal.ofReal (h^p)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2))) by ac_rfl,HH2]
  unfold potentialMomentConstant P
  change _≤_ *ENNReal.ofReal (h^(p/2))
  exact le_of_eq (by ring)

end
end R17
