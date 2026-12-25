import Gilbert.JointUpperInequality
import Gilbert.EqualReduction
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal NNReal Topology
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000

lemma capMass_lower {t:ℝ} (ht:0 ≤ t) : gaussianPDFReal 0 1 (t+1) ≤ capMass t := by
  have hs : Icc t (t+1) ⊆ Ici t := fun x hx=>hx.1
  have hm : γ.real (Icc t (t+1)) ≤ capMass t :=
    measureReal_mono hs (measure_ne_top _ _)
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal)≠0),
    ENNReal.toReal_ofReal (integral_nonneg fun x=>gaussianPDFReal_nonneg _ _ _)] at hm
  have hl (x:ℝ) (hx:x∈Icc t (t+1)) :
      gaussianPDFReal 0 1 (t+1) ≤ gaussianPDFReal 0 1 x := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1,hx.2,mul_nonneg (show 0 ≤ x by linarith [hx.1]) (show 0 ≤ t+1-x by linarith [hx.2])]
  have h := setIntegral_ge_of_const_le measurableSet_Icc (by simp : volume (Icc t (t+1))≠∞) hl
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Icc,show t+1-t=1 by ring,max_eq_left (by norm_num : (0:ℝ) ≤ 1),mul_one] at h
  exact h.trans hm

def logTail (t:ℝ) := -2*Real.log (capMass t)
lemma logTail_nonneg (t:ℝ) : 0 ≤ logTail t := by
  unfold logTail
  nlinarith [Real.log_nonpos (capMass_pos t).le (capMass_le_one t)]
lemma logTail_bound {t:ℝ} (ht:0 ≤ t) :
    logTail t ≤ (t+1)^2+Real.log (2*Real.pi) := by
  have hl := Real.log_le_log (gaussianPDFReal_pos 0 1 (t+1) (by norm_num)) (capMass_lower ht)
  unfold gaussianPDFReal at hl
  simp only [NNReal.coe_one,mul_one,sub_zero] at hl
  rw [Real.log_mul (by positivity : (Real.sqrt (2*Real.pi))⁻¹≠0) (Real.exp_ne_zero _),
    Real.log_inv,Real.log_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.log_exp] at hl
  unfold logTail
  linarith

lemma logTail_ratio {ε:ℝ} (hε:0<ε) :
    ∃ t:ℝ, 1 ≤ t ∧ logTail t/t^2 < 1+ε := by
  let C := 3+|Real.log (2*Real.pi)|
  let t := 1+C/ε
  have hC : 0<C := by dsimp[C]; positivity
  have ht : 1 ≤ t := by dsimp[t]; linarith [div_pos hC hε]
  refine ⟨t,ht,?_⟩
  have ht0 : 0<t := by linarith
  apply (div_lt_iff₀ (sq_pos_of_pos ht0)).mpr
  have H : C<ε*t := by dsimp[t]; field_simp [hε.ne']; nlinarith
  have h := logTail_bound ht0.le
  have hL := le_abs_self (Real.log (2*Real.pi))
  have hh : 2*t+1+Real.log (2*Real.pi) ≤ C*t := by
    dsimp[C]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ |Real.log (2*Real.pi)| by positivity)]
  have hm := mul_lt_mul_of_pos_right H ht0
  nlinarith

lemma exp_sub_one_le_mul {x:ℝ} (_hx:0 ≤ x) : Real.exp x-1 ≤ x*Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have H := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [add_mul,←Real.exp_add] at H
  simp at H
  nlinarith

lemma cap_power_bound (t:ℝ) {a:ℝ} (ha:0<a) :
    ((capMass t)^(-2*a)-1)/a ≤ logTail t * Real.exp (a*logTail t) := by
  have h : 0 ≤ a*logTail t := mul_nonneg ha.le (logTail_nonneg t)
  have hp := exp_sub_one_le_mul h
  rw [Real.rpow_def_of_pos (capMass_pos t),show Real.log (capMass t)*(-2*a)=a*logTail t by unfold logTail;ring]
  apply (div_le_iff₀ ha).mpr
  nlinarith only [hp]

namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
theorem finite_bound (hd:0<d) {t:ℝ} (ht:0<t) :
    F.U/(F.a*(d:ℝ)) ≤ 2/(d:ℝ) +
      (((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ) *
        (logTail t/t^2) * Real.exp (F.a*logTail t) := by
  have hD : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hU : 0<F.U+2*F.a := by linarith [F.U_nonneg,F.a_pos]
  have H := F.cap_bound hd ht
  have hshift : F.U ≤ F.U^2/(F.U+2*F.a)+2*F.a := by
    apply (mul_le_mul_right hU).mp
    -- Put the second term over the common denominator.
    rw [add_mul,div_mul_cancel₀ _ hU.ne']
    nlinarith [sq_nonneg F.a]
  have h := hshift.trans (add_le_add_right H _)
  have hC : 0 ≤ ((d:ℝ)-1)+capSecond t/capMass t :=
    add_nonneg (sub_nonneg.mpr hd1) (div_nonneg (capSecond_nonneg _) (capMass_pos _).le)
  have hp := cap_power_bound t F.a_pos
  have h0 := div_le_div_of_nonneg_right h (mul_nonneg F.a_pos.le hD.le)
  apply h0.trans
  calc
    _ = 2/(d:ℝ) + ((((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)/t^2) *
      (((capMass t)^(-2*F.a)-1)/F.a) := by field_simp [F.a_pos.ne',hD.ne',ht.ne'];ring
    _ ≤ 2/(d:ℝ) + ((((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)/t^2) *
      (logTail t * Real.exp (F.a*logTail t)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hp (div_nonneg (div_nonneg hC hD.le) (sq_nonneg _))) _
    _ = _ := by ring
end Family

theorem actual_finite_bound {d n:ℕ} {p:ℝ} (hd:0<d) (hp:1/2<p) (hp':p<1)
    (hn:n∈equalMassCounts d p) {t:ℝ} (ht:0<t) :
    ((n:ℝ)^(2*(1-p))-1)/((1-p)*(d:ℝ)) ≤ 2/(d:ℝ) +
      (((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ) *
        (logTail t/t^2) * Real.exp ((1-p)*logTail t) := by
  obtain ⟨hn2,q,s,e,u,scard,units,unit,bal,tests⟩ := equal_mass_reduction (by linarith : 0<p) hn
  let F : Family d (Fin q) := ⟨s,e,u,p,hp,hp',by omega,unit,units,by rw [scard]; exact bal,tests⟩
  have H := F.finite_bound hd ht
  simpa [Family.U,Family.N,Family.a,F,scard] using H

end GS.JointUpper

namespace GS.JointUpper
/-- Sharp upper half of the joint dimension/exponent limit, for every
actual attainable equal-mass Gilbert–Steiner star, with no cap estimate
as an axiom or hypothesis. -/
theorem actual_joint_upper (d n:ℕ→ℕ) (p:ℕ→ℝ)
    (hd:Tendsto d atTop atTop)
    (hp:∀ j, p j∈Ioo (1/2:ℝ) 1)
    (hp1:Tendsto p atTop (𝓝 1))
    (hn:∀ j,n j∈equalMassCounts (d j) (p j)) :
    ∀ ε:ℝ, 0<ε → ∀ᶠ j in atTop,
      ((n j:ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ)) ≤ 1+ε := by
  intro ε hε
  obtain ⟨t,ht,htail⟩ := logTail_ratio hε
  have ht0 : 0<t := by linarith
  have hD : Tendsto (fun j=>(d j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hi : Tendsto (fun j=>(d j:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  let C := capSecond t/capMass t-1
  let B := logTail t/t^2
  have hA : Tendsto (fun j=>1-p j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=1)).sub hp1
  have he : Tendsto (fun j=>Real.exp ((1-p j)*logTail t)) atTop (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).comp (by simpa using hA.mul_const (logTail t))
  have H : Tendsto (fun j=>2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t)) atTop (𝓝 B) := by
    simpa using (hi.const_mul 2).add (((tendsto_const_nhds (x:=1)).add (hi.const_mul C)).mul_const B |>.mul he)
  have hlt : ∀ᶠ j in atTop, 2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t)<1+ε :=
    (tendsto_order.mp H).2 (1+ε) htail
  have hd' : ∀ᶠ j in atTop, 1 ≤ d j := hd.eventually (eventually_ge_atTop 1)
  filter_upwards [hlt,hd'] with j hj hdj
  have h := actual_finite_bound (by omega : 0<d j) (hp j).1 (hp j).2 (hn j) ht0
  have hh : (2/(d j:ℝ) + (((d j:ℝ)-1)+capSecond t/capMass t)/(d j:ℝ) *
        (logTail t/t^2) * Real.exp ((1-p j)*logTail t)) =
      2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t) := by
    dsimp [C,B]
    have hdn : (d j:ℝ)≠0 := by exact_mod_cast (show d j≠0 by omega)
    field_simp [hdn,ht0.ne',(capMass_pos t).ne'] <;> try ring <;> simp
  rw [hh] at h
  exact h.trans hj.le
#print axioms actual_joint_upper
end GS.JointUpper
