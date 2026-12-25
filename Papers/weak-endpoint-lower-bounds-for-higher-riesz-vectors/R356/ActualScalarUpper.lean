import R356.ActualSphereNet
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def sphereSup {d:ℕ} (P:Space d→ℝ):ℝ:=
  sSup (range (fun u:UnitSphere d=>|P u.1|))

lemma sphereSup_spec {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P):
    (∀ u:UnitSphere d,|P u.1|≤sphereSup P)∧∃ u:UnitSphere d,|P u.1|=sphereSup P:=by
  letI:CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v:UnitSphere d:=⟨sphereAxis ⟨0,hd⟩,mem_sphere_zero_iff_norm.mpr (sphereAxis_norm _)⟩
  have hC:Continuous (fun u:UnitSphere d=>|P u.1|):=(hP.comp continuous_subtype_val).abs
  obtain ⟨u,hu,hMax⟩:=(isCompact_univ : IsCompact (univ:Set (UnitSphere d))).exists_isMaxOn ⟨v,mem_univ _⟩ hC.continuousOn
  have hBound:∀ t:UnitSphere d,|P t.1|≤|P u.1|:=fun t=>hMax (mem_univ t)
  have hE:sphereSup P=|P u.1|:=by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,rfl⟩,?_⟩
    intro z hz
    obtain ⟨t,ht⟩:=hz
    rw [←ht]
    exact hBound t
  exact ⟨fun t=>hE ▸ hBound t,⟨u,hE.symm⟩⟩

lemma sphereSup_nonneg {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P):
    0≤sphereSup P:=by
  obtain ⟨u,hu⟩:=(sphereSup_spec hd hP).2
  rw [←hu]
  positivity

lemma sphereSup_scale {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P) (a:ℝ):
    sphereSup (fun x=>a*P x)=|a| * sphereSup P:=by
  obtain ⟨u,hu⟩:=(sphereSup_spec hd hP).2
  have hMul:Continuous (fun x=>a*P x):=continuous_const.mul hP
  have H:=sphereSup_spec hd hMul
  apply le_antisymm
  · obtain ⟨v,hv⟩:=H.2
    rw [←hv,abs_mul]
    exact mul_le_mul_of_nonneg_left ((sphereSup_spec hd hP).1 v) (abs_nonneg _)
  · rw [←hu,←abs_mul]
    exact H.1 u

lemma probability_sphere_integrable {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereProb d):=sphereProb_integrable_cont hd hf

lemma sphere_l1_sq_le_l2 {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    (∫ u,|f u| ∂sphereProb d)^2≤∫ u,(f u)^2 ∂sphereProb d:=by
  letI:=sphereProb_probability hd
  let m:=∫ u,|f u| ∂sphereProb d
  have hI:=probability_sphere_integrable hd hf.abs
  have hI2:=probability_sphere_integrable hd (hf.pow 2)
  have h:=integral_nonneg (μ:=sphereProb d) (fun u:UnitSphere d=>sq_nonneg (|f u|-m))
  have hE:(fun u:UnitSphere d=>(|f u|-m)^2)=fun u=>f u^2-2*m*|f u|+m^2:=by
    funext u
    nlinarith [sq_abs (f u)]
  rw [hE] at h
  let f2:=fun u:UnitSphere d=>f u^2
  let f1:=fun u:UnitSphere d=>2*m*|f u|
  change 0≤∫ u,(f2-f1) u+m^2 ∂sphereProb d at h
  rw [integral_add (hI2.sub (hI.const_mul (2*m))) (integrable_const _)] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub hI2 (hI.const_mul (2*m)),integral_const_mul,integral_const,
    Measure.real,sphereProb_univ hd,ENNReal.toReal_one,one_smul] at h
  change m^2≤_
  linarith

theorem scalar_class_l1_upper {d k:ℕ} (hd:2≤d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P):
    ∫ u:UnitSphere d,|P u.1| ∂sphereProb d≤
      (Real.sqrt 2*polynomialGradConst k)*sphereSup P/Real.sqrt (d:ℝ):=by
  have hd0:0<d:=by omega
  let A:=sphereSup P
  have hA:0≤A:=sphereSup_nonneg hd0 hP.1.smooth.continuous
  have hB:= (sphereSup_spec hd0 hP.1.smooth.continuous).1
  have hG (u:UnitSphere d):‖sphereTangentGradient P u‖^2≤(polynomialGradConst k*A)^2:=by
    rw [←real_inner_self_eq_norm_sq,sphereTangentGradient_pair hP hP,real_inner_self_eq_norm_sq]
    have h:=harmonic_gradient_bound hk hP.1 hA hB (x:=u.1) (by rw [sphere_unit_norm])
    have hSq:=pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (P u.1))]
  have hEnergy:=sphereHarmonic_tangent_energy hd hP hP
  simp only [real_inner_self_eq_norm_sq,←pow_two] at hEnergy
  rw [sphereSurface_integral_eq hd0,sphereSurface_integral_eq hd0] at hEnergy
  have hArea:0<R248.Actual.sphereArea d:=R248.Actual.sphereArea_pos hd0
  have hEg:(∫ u:UnitSphere d,‖sphereTangentGradient P u‖^2 ∂sphereProb d)=
      (k:ℝ)*((k:ℝ)+(d:ℝ)-2)*(∫ u:UnitSphere d,(P u.1)^2 ∂sphereProb d):=by
    apply (mul_left_cancel₀ hArea.ne')
    calc _=_:=hEnergy
      _=_:=by ring
  have hCont:Continuous (fun u:UnitSphere d=>‖sphereTangentGradient P u‖^2):=by
    unfold sphereTangentGradient
    have hG:Continuous (fun u:UnitSphere d=>sphereGradient P u.1):= (sphereHarmonic_gradient_cont hP).comp continuous_subtype_val
    exact ((hG.sub ((hG.inner continuous_subtype_val).smul continuous_subtype_val)).norm.pow 2)
  letI:=sphereProb_probability hd0
  have hI:=probability_sphere_integrable hd0 hCont
  have hInt:(∫ u:UnitSphere d,‖sphereTangentGradient P u‖^2 ∂sphereProb d)≤(polynomialGradConst k*A)^2:=by
    have H:=integral_mono hI (integrable_const _) hG
    simpa [Measure.real,sphereProb_univ hd0] using H
  rw [hEg] at hInt
  let L:=∫ u:UnitSphere d,|P u.1| ∂sphereProb d
  have hLSq:L^2≤∫ u:UnitSphere d,(P u.1)^2 ∂sphereProb d:=
    sphere_l1_sq_le_l2 hd0 (hP.1.smooth.continuous.comp continuous_subtype_val)
  have hkR:1≤(k:ℝ):=by exact_mod_cast hk
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hK: (d:ℝ)/2≤(k:ℝ)*((k:ℝ)+(d:ℝ)-2):=by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0≤ (k:ℝ)+(d:ℝ)-2 by linarith)]
  have hL:(d:ℝ)/2*L^2≤(polynomialGradConst k*A)^2:=calc
    _≤(k:ℝ)*((k:ℝ)+(d:ℝ)-2)*L^2:=mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    _≤_ :=(mul_le_mul_of_nonneg_left hLSq (by linarith)).trans hInt
  have hR:0<Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have h0:0≤L:=integral_nonneg fun _=>abs_nonneg _
  apply (le_div_iff₀ hR).mpr
  apply (sq_le_sq₀ (mul_nonneg h0 hR.le) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (polynomialGradConst_pos k).le) hA)).mp
  rw [mul_pow,Real.sq_sqrt (show 0≤(d:ℝ) by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  nlinarith

end
end R356.Actual
