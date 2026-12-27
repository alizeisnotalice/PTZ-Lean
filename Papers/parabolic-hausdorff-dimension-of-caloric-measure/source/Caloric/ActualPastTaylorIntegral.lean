import Caloric.ActualPastKernel

/-! Actual integrated one-sided parabolic Taylor estimate. The
subtracted near contribution at the displaced point is nonnegative,
so no unproved local integrability of its gradient is used. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Metric Real MeasureTheory

def pastTaylorError {n : ℕ} (z y : SpaceTime n) (h : Spatial n) (b : ℝ) : ℝ :=
  pastHeat (paraShift z h b) y-pastHeat z y-⟪pastGradient z y,h⟫_ℝ

theorem pastTaylorError_measurable {n : ℕ} (z : SpaceTime n) (h : Spatial n) (b : ℝ) :
    Measurable (fun y=>pastTaylorError z y h b) := by
  exact ((pastHeat_measurable (paraShift z h b)).sub (pastHeat_measurable z)).sub
    (by simpa only [Function.comp_def,innerSL_apply_apply,real_inner_comm] using
      ((innerSL ℝ h).continuous.measurable.comp (pastGradient_measurable z)))

theorem centeredOuterCoef_scale (k : ℕ) (s C D a : ℝ) (ha : 0≤a) :
    centeredOuterCoef k s C (a*D)=ENNReal.ofReal a*centeredOuterCoef k s C D := by
  unfold centeredOuterCoef
  rw [ENNReal.ofReal_mul ha]
  ac_rfl

theorem centeredOuterCoef_scale_real (k : ℕ) (s C D a : ℝ) (ha : 0≤a) :
    (centeredOuterCoef k s C (a*D)).toReal=a*(centeredOuterCoef k s C D).toReal := by
  rw [centeredOuterCoef_scale _ _ _ _ _ ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]

theorem actual_power_balance (r : ℝ) (hr : 0<r) (s : ℝ) (j : ℕ) :
    r^j*(2*r)^(s-(j:ℝ))=(2:ℝ)^(s-(j:ℝ))*r^s := by
  rw [Real.mul_rpow (by norm_num) hr.le,←Real.rpow_natCast r j]
  calc
    _ = (2:ℝ)^(s-(j:ℝ))*(r^(j:ℝ)*r^(s-(j:ℝ))) := by ring
    _ = _ := by rw [←Real.rpow_add hr];congr 2;ring

def pastTaylorConstant (n : ℕ) (s C : ℝ) : ℝ :=
  (centeredLocalCoef n s C (heatDecayConstant n)).toReal*(2:ℝ)^(s-(n:ℝ))+
    (centeredLocalCoef (n+1) s C (gradientDecayConstant n)).toReal*(2:ℝ)^(s-((n+1:ℕ):ℝ))+
    (centeredOuterCoef (n+2) s C (remainderDecayConstant n)).toReal*(2:ℝ)^(s-((n+2:ℕ):ℝ))

theorem pastTaylorConstant_nonneg (n : ℕ) (s C : ℝ) :
    0≤pastTaylorConstant n s C := by unfold pastTaylorConstant;positivity

theorem actual_inner_integral_right {n : ℕ} (μ : Measure (SpaceTime n))
    (f : SpaceTime n→Spatial n) (hf : Integrable f μ) (h : Spatial n) :
    (∫ y,⟪f y,h⟫_ℝ ∂μ)=⟪∫ y,f y ∂μ,h⟫_ℝ := by
  have H := (innerSL ℝ h).integral_comp_comm hf
  simpa only [innerSL_apply_apply,real_inner_comm] using H

theorem actual_past_far_remainder_integral {n : ℕ} (μ : Measure (SpaceTime n))
    (z : SpaceTime n) {s C : ℝ} (hs : s<((n+2:ℕ):ℝ))
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball z ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (h : Spatial n) (b : ℝ) {r : ℝ} (hr : 0<r) (hh : ‖h‖≤r) (hb : |b|≤r^2) :
    IntegrableOn (fun y=>pastTaylorError z y h b) (ball z (2*r))ᶜ μ ∧
      (∫ y in (ball z (2*r))ᶜ,|pastTaylorError z y h b| ∂μ)≤
        ((centeredOuterCoef (n+2) s C (remainderDecayConstant n)).toReal*
          (2:ℝ)^(s-((n+2:ℕ):ℝ)))*r^(s-(n:ℝ)) := by
  let A := (ball z (2*r))ᶜ
  let f (y : SpaceTime n) := pastTaylorError z y h b
  let g := A.indicator f
  have hg : Measurable g := (pastTaylorError_measurable z h b).indicator measurableSet_ball.compl
  have hF : ∀ y≠z,‖g y‖≤(r^2*remainderDecayConstant n)/(dist y z)^(n+2) := by
    intro y hy
    by_cases hyA:y∈A
    · rw [show g y=f y from indicator_of_mem hyA _,Real.norm_eq_abs]
      exact pastHeat_remainder z y h b hr hh hb (le_of_not_gt hyA)
    · rw [show g y=0 from indicator_of_notMem hyA _,norm_zero]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (remainderDecayConstant_pos _).le) (by positivity)
  have H := actual_centered_outer_integral μ z g hg.aestronglyMeasurable (n+2) hs
    (mul_nonneg (sq_nonneg r) (remainderDecayConstant_pos _).le) hMass hF (r:=2*r) (by positivity)
  have he : g=ᵐ[μ.restrict A] f := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl : MeasurableSet A)] with y hy
    exact indicator_of_mem hy _
  refine ⟨H.1.congr he,?_⟩
  have hI : (∫ y in A,|f y| ∂μ)=(∫ y in A,‖g y‖ ∂μ) := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy,Real.norm_eq_abs]
  rw [hI]
  refine H.2.trans_eq ?_
  rw [centeredOuterCoef_scale_real _ _ _ _ _ (sq_nonneg r),Real.mul_rpow (by norm_num) hr.le]
  have he' : (r^2:ℝ)*r^(s-((n+2:ℕ):ℝ))=r^(s-(n:ℝ)) := by
    rw [←Real.rpow_natCast r 2,←Real.rpow_add hr]
    congr 1
    push_cast
    ring
  calc
    _ = (centeredOuterCoef (n+2) s C (remainderDecayConstant n)).toReal*
      (2:ℝ)^(s-((n+2:ℕ):ℝ))*(r^2*r^(s-((n+2:ℕ):ℝ))) := by ring
    _ = _ := by rw [he']

/-- Exact integrated lower bound on the true past potential at the
displaced point, requiring actual integrability there (proved from
the stopped heat density for caloric exit measure). -/
theorem actual_past_integrated_taylor {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    (z : SpaceTime n) {s C : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball z ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (h : Spatial n) (b : ℝ) {r : ℝ} (hr : 0<r) (hh : ‖h‖≤r) (hb : |b|≤r^2)
    (hfW : Integrable (pastHeat (paraShift z h b)) μ) :
    (∫ y,pastHeat (paraShift z h b) y ∂μ) ≥
      (∫ y,pastHeat z y ∂μ)+⟪∫ y,pastGradient z y ∂μ,h⟫_ℝ-
        pastTaylorConstant n s C*r^(s-(n:ℝ)) := by
  let A := ball z (2*r)
  let f := pastHeat z
  let w := pastHeat (paraShift z h b)
  let g := pastGradient z
  let L (y : SpaceTime n) := ⟪g y,h⟫_ℝ
  let R := pastTaylorConstant n s C*r^(s-(n:ℝ))
  let k0 := (centeredLocalCoef n s C (heatDecayConstant n)).toReal
  let k1 := (centeredLocalCoef (n+1) s C (gradientDecayConstant n)).toReal
  let k2 := (centeredOuterCoef (n+2) s C (remainderDecayConstant n)).toReal
  have hs₀ : (n:ℝ)<s := by push_cast at hs₁;linarith
  have hiF : Integrable f μ :=
    actual_centered_integrable μ z f (pastHeat_measurable z).aestronglyMeasurable
      (pastHeat_self z) n hs₀ (heatDecayConstant_pos _).le hMass (pastHeat_norm_decay z)
  have hiG : Integrable g μ := pastGradient_integrable μ z hs₁ hMass
  have hiL : Integrable L μ := by
    have hI := (innerSL ℝ h).integrable_comp hiG
    simpa only [innerSL_apply_apply,real_inner_comm,L] using hI
  have hA : MeasurableSet A := measurableSet_ball
  have hFnear := (actual_centered_local_integral μ z f (pastHeat_measurable z).aestronglyMeasurable
    (pastHeat_self z) n hs₀ (heatDecayConstant_pos _).le hMass (pastHeat_norm_decay z)
    (r:=2*r) (by positivity)).2
  have hF0 : (∫ y in A,f y ∂μ)≤k0*(2*r)^(s-(n:ℝ)) := by
    simpa only [f,k0,A,Real.norm_of_nonneg (pastHeat_nonneg z _)] using hFnear
  have hGnear := (actual_centered_local_integral μ z g (pastGradient_measurable z).aestronglyMeasurable
    (pastGradient_self z) (n+1) hs₁ (gradientDecayConstant_pos _).le hMass
    (fun y _=>pastGradient_norm_decay z y) (r:=2*r) (by positivity)).2
  have hL0 : (∫ y in A,L y ∂μ)≤r*k1*(2*r)^(s-((n+1:ℕ):ℝ)) := by
    have hBound : ∀ y : SpaceTime n,L y≤r*‖g y‖ := by
      intro y
      calc
        _≤|L y| := le_abs_self _
        _≤‖g y‖*‖h‖ := abs_real_inner_le_norm _ _
        _≤‖g y‖*r := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _=_ := by ring
    calc
      _≤∫ y in A,r*‖g y‖ ∂μ := integral_mono hiL.integrableOn
        (hiG.norm.const_mul r).integrableOn hBound
      _=r*(∫ y in A,‖g y‖ ∂μ) := integral_const_mul _ _
      _≤r*(k1*(2*r)^(s-((n+1:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_left hGnear hr.le
      _=_ := by ring
  have hFar := (actual_past_far_remainder_integral μ z hs₂ hMass h b hr hh hb).2
  have hiE : IntegrableOn (fun y=>pastTaylorError z y h b) Aᶜ μ :=
    (actual_past_far_remainder_integral μ z hs₂ hMass h b hr hh hb).1
  have he : (∫ y in Aᶜ,pastTaylorError z y h b ∂μ)=
    (∫ y in Aᶜ,w y ∂μ)-(∫ y in Aᶜ,f y ∂μ)-(∫ y in Aᶜ,L y ∂μ) := by
    change (∫ y in Aᶜ,w y-f y-L y ∂μ)=_
    have hWi : Integrable w (μ.restrict Aᶜ) := hfW.integrableOn
    have hFi : Integrable f (μ.restrict Aᶜ) := hiF.integrableOn
    have hLi : Integrable L (μ.restrict Aᶜ) := hiL.integrableOn
    calc
      _=(∫ y in Aᶜ,(w-f) y ∂μ)-(∫ y in Aᶜ,L y ∂μ) := by
        simpa only [Pi.sub_def] using integral_sub (hWi.sub hFi) hLi
      _=_ := by rw [integral_sub' hWi hFi]
  have hFarLower : -(k2*(2:ℝ)^(s-((n+2:ℕ):ℝ)))*r^(s-(n:ℝ)) ≤
      (∫ y in Aᶜ,w y ∂μ)-(∫ y in Aᶜ,f y ∂μ)-(∫ y in Aᶜ,L y ∂μ) := by
    rw [←he]
    have hneg := integral_mono hiE.abs.neg hiE (fun y=>neg_abs_le _)
    change (∫ y in Aᶜ,-|pastTaylorError z y h b| ∂μ)≤_ at hneg
    rw [integral_neg] at hneg
    linarith [show (∫ y in Aᶜ,|pastTaylorError z y h b| ∂μ)≤
      (k2*(2:ℝ)^(s-((n+2:ℕ):ℝ)))*r^(s-(n:ℝ)) from hFar]
  have hw0 : 0≤∫ y in A,w y ∂μ := integral_nonneg (pastHeat_nonneg _)
  have hw := integral_add_compl hA hfW
  have hFsplit := integral_add_compl hA hiF
  have hLsplit := integral_add_compl hA hiL
  have hInner := actual_inner_integral_right μ g hiG h
  have hScale₀ : (2*r)^(s-(n:ℝ))=(2:ℝ)^(s-(n:ℝ))*r^(s-(n:ℝ)) :=
    Real.mul_rpow (by norm_num) hr.le
  have hScale₁ : r*(2*r)^(s-((n+1:ℕ):ℝ))=
      (2:ℝ)^(s-((n+1:ℕ):ℝ))*r^(s-(n:ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    have he : r*r^(s-((n+1:ℕ):ℝ))=r^(s-(n:ℝ)) := by
      nth_rw 1 [←Real.rpow_one r]
      rw [←Real.rpow_add hr]
      congr 1;push_cast;ring
    calc
      _=(2:ℝ)^(s-((n+1:ℕ):ℝ))*(r*r^(s-((n+1:ℕ):ℝ))) := by ring
      _=_ := by rw [he]
  have hF' : (∫ y in A,f y ∂μ)≤(k0*(2:ℝ)^(s-(n:ℝ)))*r^(s-(n:ℝ)) := by
    simpa only [hScale₀,mul_assoc] using hF0
  have hL' : (∫ y in A,L y ∂μ)≤(k1*(2:ℝ)^(s-((n+1:ℕ):ℝ)))*r^(s-(n:ℝ)) := by
    refine hL0.trans_eq ?_
    calc
      _=k1*(r*(2*r)^(s-((n+1:ℕ):ℝ))) := by ring
      _=_ := by rw [hScale₁];ring
  have hR : R=(k0*(2:ℝ)^(s-(n:ℝ)))*r^(s-(n:ℝ))+
    (k1*(2:ℝ)^(s-((n+1:ℕ):ℝ)))*r^(s-(n:ℝ))+
    (k2*(2:ℝ)^(s-((n+2:ℕ):ℝ)))*r^(s-(n:ℝ)) := by
    unfold R pastTaylorConstant k0 k1 k2;ring
  change (∫ y,w y ∂μ)≥(∫ y,f y ∂μ)+⟪∫ y,g y ∂μ,h⟫_ℝ-R
  change (∫ y,L y ∂μ)=⟪∫ y,g y ∂μ,h⟫_ℝ at hInner
  rw [←hInner,hR]
  linarith

end Caloric.Actual
