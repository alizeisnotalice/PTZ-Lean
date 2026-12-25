import R17.RadialPower
import R17.KernelExplicit

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual segment representation kernel of source §5.3. This definition
uses a fixed spatial bump, not the more convenient translation-invariant
approximation; its singularity on the diagonal is harmless. -/
def potentialIntegral (ψ:X d→ℝ) (x y:X d):ℝ :=
    ∫ t in Ioc (0:ℝ) 1, t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume

def potentialKernel (ψ:X d→ℝ) (x y:X d):X d :=
    potentialIntegral ψ x y • (x-y)

lemma potentialIntegral_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialIntegral ψ p.1 p.2) := by
  have H:Measurable (fun p:(X d×X d)×ℝ=>p.2^(-(d:ℝ)-1)*
      ψ (p.1.1+p.2⁻¹ • (p.1.2-p.1.1))) :=
    (measurable_snd.pow_const _).mul (hψ.comp (measurable_fst.fst.add
      (measurable_snd.inv.smul (measurable_fst.snd.sub measurable_fst.fst))))
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 1))).measurable

lemma potentialKernel_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialKernel ψ p.1 p.2) :=
  (potentialIntegral_measurable hψ).smul (measurable_fst.sub measurable_snd)

/-- A genuinely integrable improper kernel integral controlled from a
strict cutoff. This avoids invoking an integrable representation
before the singularity has been dealt with. -/
lemma cutoff_integral_bound {F:ℝ→ℝ} (hF:Measurable F) {a q B:ℝ}
    (ha:0<a) (hq:q< -1) (hB:0≤B)
    (hz:∀t∈Ioc (0:ℝ) 1,t≤a→F t=0)
    (hb:∀t∈Ioc (0:ℝ) 1,a<t→|F t|≤B*t^q) :
    IntegrableOn F (Ioc (0:ℝ) 1) volume ∧
    |∫ t in Ioc (0:ℝ) 1,F t ∂volume|≤B*(-a^(q+1)/(q+1)) := by
  let G:ℝ→ℝ:=(Ioi a).indicator (fun t=>B*t^q)
  have hGi:Integrable G volume:=by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt hq ha).const_mul B
  have hGn:∀t,0≤G t:=fun t=>indicator_nonneg (fun v hv=>mul_nonneg hB (Real.rpow_nonneg (ha.trans (show a<v from hv)).le _)) t
  have hdom : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),‖F t‖≤G t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    by_cases h:a<t
    · rw [show G t=B*t^q from indicator_of_mem h _]
      exact hb t ht h
    · rw [hz t ht (le_of_not_gt h),abs_zero]
      exact hGn t
  have hFi:IntegrableOn F (Ioc (0:ℝ) 1) volume:=hGi.integrableOn.mono' hF.aestronglyMeasurable hdom
  refine ⟨hFi,?_⟩
  have H := (norm_integral_le_integral_norm F).trans (integral_mono_ae hFi.norm hGi.integrableOn hdom)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  calc
    (∫ t in Ioc (0:ℝ) 1,G t ∂volume)≤∫ t,G t ∂volume :=
      setIntegral_le_integral hGi (Eventually.of_forall hGn)
    _ = B*(-a^(q+1)/(q+1)) := by
      unfold G
      rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_Ioi_rpow_of_lt hq ha]

lemma potential_bump_zero {ψ:X d→ℝ} {R:ℝ}
    (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R) {x y:X d}
    (hx:‖x‖≤R) {t a:ℝ} (ht:0<t) (hta:t≤a)
    (hcut:2*R*a<‖x-y‖) : ψ (x+t⁻¹ • (y-x))=0 := by
  by_contra hne
  have hs:=hS (subset_tsupport ψ hne)
  have hnorm : ‖x+t⁻¹ • (y-x)‖≤R := by simpa using hs
  have H := norm_sub_le (x+t⁻¹ • (y-x)) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),norm_sub_rev] at H
  have H' : t⁻¹*‖x-y‖≤2*R := by linarith
  rw [inv_mul_eq_div,div_le_iff₀ ht] at H'
  exact (not_lt_of_ge (H'.trans (mul_le_mul_of_nonneg_left hta (by positivity)))) hcut

/-- Scalar coefficient has the exact r^{-d} bound from the actual
fixed bump and nonzero-distance lower time cutoff. -/
lemma potentialIntegral_estimate {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {x y:X d} (hx:‖x‖≤R) (hxy:x≠y) :
    IntegrableOn (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) (Ioc 0 1) volume ∧
    |potentialIntegral ψ x y|≤B*((‖x-y‖/(4*R))^(-(d:ℝ)))/(d:ℝ) := by
  have hd:0<(d:ℝ) := by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let a:=‖x-y‖/(4*R)
  have hr:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha:0<a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖:=by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hF : Measurable (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) :=
    (measurable_id.pow_const _).mul (hψ.comp (measurable_const.add (measurable_id.inv.smul measurable_const)))
  have hB' : ∀ t∈Ioc (0:ℝ) 1,a<t→
      |t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))|≤B*t^(-(d:ℝ)-1) := by
    intro t ht _
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.rpow_nonneg ht.1.le _)
  have H:=cutoff_integral_bound hF ha (show -(d:ℝ)-1< -1 by linarith) hB
    (fun t ht hta=>by rw [potential_bump_zero hR hS hx ht.1 hta hcut,mul_zero]) hB'
  refine ⟨H.1,?_⟩
  unfold potentialIntegral
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-1+1= -(d:ℝ) by ring,neg_div_neg_eq]
  ring

end
end R17
