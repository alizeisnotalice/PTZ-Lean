import Caloric.ActualPastTaylorIntegral
import Caloric.ActualAmbientDimension

/-! Third conclusion of the genuine contact lemma via integrated
one-sided Taylor expansion and nonnegativity of the true stopped
heat density. No spatial differentiability of G is assumed. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Metric Real Filter MeasureTheory

def actualG {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n) :=
  survivingHeatReal μ (timeValue z.2) z.1

def contactGradient {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n) : Spatial n :=
  heatSpatialGradient z.1 (timeValue z.2)-(∫ y,pastGradient z y ∂μ)

def contactGrowthConst (n : ℕ) (s C T : ℝ) :=
  remainderDecayConstant n/(√T)^(n+2)+pastTaylorConstant n s C

theorem contactGrowthConst_nonneg (n : ℕ) (s C : ℝ) {T : ℝ} :
    0≤contactGrowthConst n s C T :=
  add_nonneg (div_nonneg (remainderDecayConstant_pos _).le (by positivity))
    (pastTaylorConstant_nonneg _ _ _)

theorem actual_G_taylor_upper {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz0 : originST n∈Ω)
    (z : SpaceTime n) {s C T : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hT : 0<T) (hTz : T≤timeValue z.2)
    (hMass : ∀ ρ : ℝ,0<ρ → elapsedExitMeasure P .forward Ω (originST n) (ball z ρ)≤
      ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (hZero : actualG (elapsedExitMeasure P .forward Ω (originST n)) z=0)
    (h : Spatial n) (b : ℝ) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (hrT : r≤√T/2)
    (hh : ‖h‖≤r) (hb : |b|≤r^2) :
    0≤actualG (elapsedExitMeasure P .forward Ω (originST n)) (paraShift z h b) ∧
      actualG (elapsedExitMeasure P .forward Ω (originST n)) (paraShift z h b)≤
      ⟪contactGradient (elapsedExitMeasure P .forward Ω (originST n)) z,h⟫_ℝ+
        contactGrowthConst n s C T*r^(s-(n:ℝ)) := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let w := paraShift z h b
  have ht : 0<timeValue z.2 := hT.trans_le hTz
  have htW : 0<timeValue w.2 := by
    rw [show w=paraShift z h b from rfl,paraShift_time]
    have hrSq : r^2≤T/4 := by
      nlinarith [sq_sqrt hT.le,sqrt_nonneg T]
    have hb' := neg_abs_le b
    linarith
  let tz : ℝ≥0 := ⟨timeValue z.2,ht.le⟩
  let tw : ℝ≥0 := ⟨timeValue w.2,htW.le⟩
  have htz : 0<tz := ht
  have htw : 0<tw := htW
  have hCz : exitConvolution μ (timeValue z.2) z.1≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exitConvolution_le_heatWeight hP
      (c:=.forward) hΩ hΩC hz0 htz z.1)
  have hCw : exitConvolution μ (timeValue w.2) w.1≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exitConvolution_le_heatWeight hP
      (c:=.forward) hΩ hΩC hz0 htw w.1)
  have hW := pastHeat_integrable_from_convolution μ w hCw
  have hTaylorPotential := actual_past_integrated_taylor μ z hs₁ hs₂ hMass h b hr hh hb hW
  rw [pastHeat_integral_eq_convolution μ w hCw,
    pastHeat_integral_eq_convolution μ z hCz] at hTaylorPotential
  have hDist : √T≤parabolicRadius z.1 (timeValue z.2) := by
    exact (sqrt_le_sqrt hTz).trans (by
      rw [parabolicRadius,abs_of_pos ht];exact le_max_right _ _)
  have hFar : 2*r≤parabolicRadius z.1 (timeValue z.2) := by linarith
  have hPole := heatKernel_parabolic_remainder z.1 h (timeValue z.2) b hr hh hb hFar
  have hPole' : heatKernel w.1 (timeValue w.2)-heatKernel z.1 (timeValue z.2)-
      ⟪heatSpatialGradient z.1 (timeValue z.2),h⟫_ℝ ≤
      remainderDecayConstant n/(√T)^(n+2)*r^(s-(n:ℝ)) := by
    have h₁ := (le_abs_self _).trans hPole
    have hR : 0<√T := sqrt_pos.mpr hT
    have h₂ : (r^2*remainderDecayConstant n)/(parabolicRadius z.1 (timeValue z.2))^(n+2)≤
        (r^2*remainderDecayConstant n)/(√T)^(n+2) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (remainderDecayConstant_pos _).le) (pow_pos hR _) (pow_le_pow_left₀ hR.le hDist _)
    have h₃ : r^2≤r^(s-(n:ℝ)) := by
      calc
        _=r^(2:ℝ) := by norm_num
        _≤_ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast at hs₂;linarith)
    have h₄ : (r^2*remainderDecayConstant n)/(√T)^(n+2)≤
        remainderDecayConstant n/(√T)^(n+2)*r^(s-(n:ℝ)) := by
      calc
        _=(remainderDecayConstant n/(√T)^(n+2))*r^2 := by ring
        _≤_ := mul_le_mul_of_nonneg_left h₃ (div_nonneg (remainderDecayConstant_pos _).le (by positivity))
    exact (show _≤_ from h₁).trans (h₂.trans h₄)
  have hGpos := (survivingHeatReal_bounds hP (c:=.forward) hΩ hΩC hz0 htw w.1).1
  refine ⟨hGpos,?_⟩
  change heatKernel w.1 (timeValue w.2)-(exitConvolution μ (timeValue w.2) w.1).toReal≤_
  change heatKernel z.1 (timeValue z.2)-(exitConvolution μ (timeValue z.2) z.1).toReal=0 at hZero
  unfold contactGradient contactGrowthConst
  rw [inner_sub_left,add_mul]
  linarith

/-- A local upper bound with an exponent >1 and nonnegative G forces
the spatial linear term to vanish. Test an actual small displacement
opposite to this vector, rather than assuming differentiability. -/
theorem actual_nonnegative_tangent_zero {n : ℕ} (b : Spatial n) {K α R : ℝ}
    (hK : 0≤K) (hα : 1<α) (hR : 0<R)
    (hTest : ∀ r : ℝ,0<r → r≤R → ∀ h : Spatial n,‖h‖≤r →
      0≤⟪b,h⟫_ℝ+K*r^α) : b=0 := by
  by_contra hn
  have hnorm : 0<‖b‖ := norm_pos_iff.mpr hn
  let β:=α-1
  have hβ : 0<β := sub_pos.mpr hα
  have hlim : Tendsto (fun j : ℕ=>K*(potentialRadius R j)^β) atTop (𝓝 0) := by
    have hp : ContinuousAt (fun x : ℝ=>x^β) 0 := (Real.continuous_rpow_const hβ.le).continuousAt
    have hpow : Tendsto (fun j : ℕ=>(potentialRadius R j)^β) atTop (𝓝 0) := by
      simpa [Function.comp_def,Real.zero_rpow hβ.ne'] using hp.tendsto.comp (potentialRadius_tendsto R)
    simpa using hpow.const_mul K
  obtain ⟨j,hj⟩ := (hlim.eventually_lt_const (show 0<‖b‖/2 by positivity)).exists
  let r := potentialRadius R j
  have hr : 0<r := potentialRadius_pos hR j
  have hrR : r≤R := potentialRadius_le hR.le j
  let h := (-(r/(2*‖b‖))) • b
  have hh : ‖h‖≤r := by
    unfold h
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)]
    have he : r/(2*‖b‖)*‖b‖=r/2 := by field_simp [hnorm.ne']
    rw [he]
    linarith
  have hi : ⟪b,h⟫_ℝ=-(r*‖b‖/2) := by
    unfold h
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hnorm.ne']
  have hpos' := hTest r hr hrR h hh
  have hpow : r^α=r*r^β := by
    calc
      _=r^((1:ℝ)+β) := by congr 1;unfold β;ring
      _=r^(1:ℝ)*r^β := Real.rpow_add hr _ _
      _=_ := by rw [Real.rpow_one]
  have hbound : K*r^β<‖b‖/2 := hj
  rw [hi,hpow] at hpos'
  nlinarith [mul_lt_mul_of_pos_left hbound hr]

theorem actual_contact_growth_at {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz0 : originST n∈Ω)
    (z : SpaceTime n) {s C T : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hT : 0<T) (hTz : T≤timeValue z.2)
    (hMass : ∀ ρ : ℝ,0<ρ → elapsedExitMeasure P .forward Ω (originST n) (ball z ρ)≤
      ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (hZero : actualG (elapsedExitMeasure P .forward Ω (originST n)) z=0) :
    contactGradient (elapsedExitMeasure P .forward Ω (originST n)) z=0 ∧
      ∀ r : ℝ,0<r → r≤min 1 (√T/2) → ∀ w∈ball z r,
       actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤
        contactGrowthConst n s C T*r^(s-(n:ℝ)) := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let R := min 1 (√T/2)
  have hR : 0<R := lt_min zero_lt_one (by positivity)
  have hα : 1<s-(n:ℝ) := by push_cast at hs₁;linarith
  have hc : contactGradient μ z=0 := by
    apply actual_nonnegative_tangent_zero _ (contactGrowthConst_nonneg _ _ _) hα hR
    intro r hr hrR h hh
    have H := actual_G_taylor_upper hP hΩ hΩC hz0 z hs₁ hs₂ hT hTz hMass hZero
      h 0 hr (hrR.trans (min_le_left _ _)) (hrR.trans (min_le_right _ _)) hh (by simp;positivity)
    exact H.1.trans H.2
  refine ⟨hc,fun r hr hrR w hw=>?_⟩
  let h := w.1-z.1
  let b := timeValue w.2-timeValue z.2
  have hw' : w=paraShift z h b := by
    unfold h b paraShift
    change w=paraMake (z.1+(w.1-z.1),timeValue z.2+(timeValue w.2-timeValue z.2))
    have h₁ : z.1+(w.1-z.1)=w.1 := by abel
    have h₂ : timeValue z.2+(timeValue w.2-timeValue z.2)=timeValue w.2 := by ring
    rw [h₁,h₂]
    exact (paraMake_value w).symm
  have hdist : max ‖h‖ (√|b|)<r := by
    rw [←parabolic_dist]
    exact hw
  have hh : ‖h‖≤r := ((max_lt_iff.mp hdist).1).le
  have hb : |b|≤r^2 := ((sqrt_abs_lt_iff hr).1 (max_lt_iff.mp hdist).2).le
  have H := actual_G_taylor_upper hP hΩ hΩC hz0 z hs₁ hs₂ hT hTz hMass hZero
    h b hr (hrR.trans (min_le_left _ _)) (hrR.trans (min_le_right _ _)) hh hb
  rw [←hw',hc,inner_zero_left,zero_add] at H
  exact H.2

end Caloric.Actual
