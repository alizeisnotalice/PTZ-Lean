import Caloric.ActualKilledThirds
import Caloric.ActualAnchorLiteralDelay
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The original Lemma 7 long-delay killed-kernel estimate obtained
from true deterministic and reversed path segments, literal finite
clock list and exact free Gaussian heat density. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric

lemma survivalMass_le_defect {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) {u:ℝ≥0} (hu:0<u) (x:Spatial n) : survivalMass c Ω s u x≤
      ENNReal.ofReal (2*actualExpectedDefect c Ω (√(u:ℝ)) (x,timeMake s)) := by
  let H:=√(u:ℝ)
  let R (p:SpatialPath n):=exitTime c Ω (x,timeMake s) p
  let A:Set (SpatialPath n):={p|(u:ℝ≥0∞)<R p}
  have hR:Measurable R:=exitTime_measurable hΩ _
  have hA:MeasurableSet A:=measurableSet_lt measurable_const hR
  have hU:(1/2:ℝ)≤laplaceDefect H (u:ℝ≥0∞) := by
    unfold laplaceDefect H
    rw [if_neg ENNReal.coe_ne_top,ENNReal.coe_toReal,sq_sqrt u.coe_nonneg]
    rw [show -(u:ℝ)/(u:ℝ)= -1 by field_simp [ne_of_gt (show 0<(u:ℝ) from by exact_mod_cast hu)]]
    have hE:exp (-1)≤1/2 := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by norm_num) exp_one_gt_two.le
    linarith
  have hp (p:SpatialPath n):A.indicator (fun _=>(1:ℝ≥0∞)) p≤ENNReal.ofReal (2*laplaceDefect H (R p)) := by
    by_cases hp:p∈A
    · rw [indicator_of_mem hp]
      have hp' : (u:ℝ≥0∞)≤R p := le_of_lt hp
      have h := hU.trans (laplaceDefect_mono H hp')
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [indicator_of_notMem hp];exact zero_le
  rw [survivalMass_exact c hΩ s u x]
  change wienerMeasure n A≤_
  rw [←lintegral_indicator_one hA]
  apply (lintegral_mono hp).trans_eq
  have hI:Integrable (fun p=>2*laplaceDefect H (R p)) (wienerMeasure n) :=
    (actualDefect_integrable (c:=c) hΩ H _).const_mul _
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun p=>mul_nonneg (by norm_num) (laplaceDefect_nonneg H (R p)))),
    integral_const_mul]
  rfl

/-- Both forward and backward survival through duration u for the
actual finite list, with the literal Lemma5 constants. -/
theorem actual_list_survival_mass {K N:ℕ}(hK:16≤K)(c:Clock){a:ℝ≥0}(ha:0<a)
    (u:ℕ→ℤ→ℝ)(hSep:∀k<N,∀i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty) (s:ℝ) (x:Spatial 1) {r:ℝ≥0}(hr:0<r) :
    survivalMass c (compactAbsorbingTarget C (2*K) a u (some N))ᶜ s r x≤
      ENNReal.ofReal (131072*(√(a:ℝ)+infDist x C)/√(r:ℝ)) := by
  let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
  have hH:0<√(r:ℝ):=sqrt_pos.2 (by exact_mod_cast hr)
  have h:actualExpectedDefect c Ω (√(r:ℝ)) (x,timeMake s)≤
      65536*(√(a:ℝ)+infDist x C)/√(r:ℝ) :=
    ((actual_anchor_finite_list hK c ha u hSep hC hCn).2.1 _ _ hH).trans (min_le_right _ _)
  apply (survivalMass_le_defect c hΩ s hr x).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤2*(65536*(√(a:ℝ)+infDist x C)/√(r:ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _=_ := by ring

lemma actual_list_target_nonempty {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (u:ℕ→ℤ→ℝ)(hSep:∀k<N,∀i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty):
    (compactAbsorbingTarget C (2*K) a u (some N)).Nonempty := by
  obtain ⟨x,hx⟩:=hCn
  let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
  have h:∀ᵐp∂wienerMeasure 1,exitTime .forward Ω (x,timeMake 0) p≠⊤:=
    (actual_anchor_finite_list hK Clock.forward ha u hSep hC ⟨x,hx⟩).2.2 _
  obtain ⟨p,hp⟩:=h.exists
  have ht:= (exitTime_isLeast hΩ hp).1
  exact ⟨trajectory .forward (x,timeMake 0) p _,by simpa [hitTimes,Ω] using ht⟩

lemma heatMiddle_prefactor_bound {D:ℝ≥0}(hD:0<D) :
    heatUniformPrefactor 1 (D/3)≤ENNReal.ofReal ((D:ℝ)^(-1/2:ℝ)) := by
  unfold heatUniformPrefactor
  apply ENNReal.ofReal_le_ofReal
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  simp only [Nat.cast_one,NNReal.coe_div,NNReal.coe_ofNat]
  exact rpow_le_rpow_of_nonpos hD0 (by nlinarith [Real.pi_gt_three]) (by norm_num)

lemma survival_third_scale {D:ℝ≥0}(hD:0<D) (M:ℝ) (hM:0≤M) :
    131072*M/√((D/3:ℝ≥0):ℝ)≤262144*M/√(D:ℝ) := by
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  have hd:0<√(D:ℝ):=sqrt_pos.2 hD0
  simp only [NNReal.coe_div,NNReal.coe_ofNat]
  rw [sqrt_div hD0.le]
  have h3 : 0<√(3:ℝ):=sqrt_pos.2 (by norm_num)
  have h32:√(3:ℝ)≤2:=by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg (3:ℝ)]
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  nlinarith [mul_le_mul_of_nonneg_left h32 (by positivity :0≤131072*M)]

lemma free_heat_one_large_bound (z:Spatial 1){D:ℝ≥0}(hD:0<D) :
    heatWeight z (D:ℝ)≤ENNReal.ofReal ((D:ℝ)^(-1/2:ℝ)*exp (-‖z‖^2/(4*(D:ℝ)))) := by
  unfold heatWeight heatKernel
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  rw [if_pos hD0]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  simp only [Nat.cast_one]
  exact rpow_le_rpow_of_nonpos hD0 (by nlinarith [Real.pi_gt_three]) (by norm_num)

set_option maxHeartbeats 1200000 in
/-- Literal Eq.(survive) for the actual list. The exact input object
is the killed transition density with the true boundary condition.
This is valid for every fixed realization satisfying separation,
any starting point x∈C, almost every actual spatial endpoint y. -/
theorem actual_list_survival_density {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:1≤a)
    (u:ℕ→ℤ→ℝ)(hSep:∀k<N,∀i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(s:ℝ)(x:Spatial 1)(hx:x∈C)
    {D:ℝ≥0}(hD:1≤D) :
    let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
    let hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
    ∀ᵐy∂volume,killedJointDensity .forward hΩ ((x,timeMake s),D) y≤
      ENNReal.ofReal (2^30*(√(a:ℝ))^2*(1+infDist y C)^(3/4:ℝ)*
        (D:ℝ)^(-5/4:ℝ)*exp (-‖x-y‖^2/(16*(D:ℝ)))) := by
  dsimp
  let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
  let L:=√(a:ℝ)
  have hD0:0<D:=zero_lt_one.trans_le hD
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hT:0<D/3:=by positivity
  have hE:D/3+D/3+D/3=D:=by apply NNReal.eq;push_cast;ring
  have hN:Ωᶜ.Nonempty:=by unfold Ω;rw [compl_compl];exact actual_list_target_nonempty hK ha0 u hSep hC hCn
  have hTwo := actual_killed_thirds_density .forward hΩ hN s hT x
  rw [hE] at hTwo
  filter_upwards [hTwo,actual_killed_free_density .forward hΩ s hD0 x] with y hA hB
  have hδx : 0≤ infDist x C:=infDist_nonneg
  have hδy : 0≤ infDist y C:=infDist_nonneg
  have hL0 : 0≤L:=sqrt_nonneg _
  have hFirst := (actual_list_survival_mass hK .forward ha0 u hSep hC hCn s x hT).trans
    (ENNReal.ofReal_le_ofReal (survival_third_scale hD0 (L+infDist x C) (by positivity)))
  rw [infDist_zero_of_mem hx,add_zero] at hFirst
  have hLast := (actual_list_survival_mass hK .backward ha0 u hSep hC hCn (clockTime .forward s D) y hT).trans
    (ENNReal.ofReal_le_ofReal (survival_third_scale hD0 (L+infDist y C) (by positivity)))
  have hFree := hB.trans (free_heat_one_large_bound (y-x) hD0)
  have hM := heatMiddle_prefactor_bound hD0
  -- combine the genuine first/last survival bound and the free density.
  let P:ℝ:=2^36*L*(L+infDist y C)*(D:ℝ)^(-3/2:ℝ)
  let Q:ℝ:=(D:ℝ)^(-1/2:ℝ)*exp (-‖y-x‖^2/(4*(D:ℝ)))
  have hP0:0≤P:=by positivity
  have hQ0:0≤Q:=by positivity
  have hDreal:0<(D:ℝ):=by exact_mod_cast hD0
  have hPD : (D:ℝ)^(-1/2:ℝ)*(262144*L/√(D:ℝ))*(262144*(L+infDist y C)/√(D:ℝ))=P := by
    unfold P
    have hInv : (√(D:ℝ))⁻¹=(D:ℝ)^(-1/2:ℝ) := by
      rw [sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,rpow_neg hDreal.le]
    simp_rw [div_eq_mul_inv,hInv]
    calc
      _=2^36*L*(L+infDist y C)*((D:ℝ)^(-1/2:ℝ)*(D:ℝ)^(-1/2:ℝ)*(D:ℝ)^(-1/2:ℝ)) := by ring
      _=_ := by rw [←rpow_add hDreal,←rpow_add hDreal];norm_num
  have hP:killedJointDensity .forward hΩ ((x,timeMake s),D) y≤ENNReal.ofReal P:=by
    apply hA.trans
    calc
      _≤ENNReal.ofReal ((D:ℝ)^(-1/2:ℝ))*ENNReal.ofReal (262144*L/√(D:ℝ))*
        ENNReal.ofReal (262144*(L+infDist y C)/√(D:ℝ)) := mul_le_mul' (mul_le_mul' hM hFirst) hLast
      _=_ := by rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),hPD]
  have hInter : killedJointDensity .forward hΩ ((x,timeMake s),D) y≤
      ENNReal.ofReal (P^(3/4:ℝ)*Q^(1/4:ℝ)) := by
    let p:=killedJointDensity .forward hΩ ((x,timeMake s),D) y
    have hP' := ENNReal.rpow_le_rpow hP (by norm_num : (0:ℝ)≤3/4)
    have hFree' : p≤ENNReal.ofReal Q:=hFree
    have hQ' := ENNReal.rpow_le_rpow hFree' (by norm_num : (0:ℝ)≤1/4)
    have h := mul_le_mul' hP' hQ'
    rw [←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at h
    rw [show (3/4:ℝ)+(1/4)=1 by norm_num,ENNReal.rpow_one] at h
    change p≤ENNReal.ofReal P^(3/4:ℝ)*ENNReal.ofReal Q^(1/4:ℝ) at h
    rw [ENNReal.ofReal_rpow_of_nonneg hP0 (by norm_num),ENNReal.ofReal_rpow_of_nonneg hQ0 (by norm_num),
      ←ENNReal.ofReal_mul (by positivity)] at h
    exact h
  apply hInter.trans
  apply ENNReal.ofReal_le_ofReal
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤a from by exact_mod_cast ha)
  have hDist:0≤ infDist y C:=infDist_nonneg
  have hLL:(L+infDist y C)^(3/4:ℝ)≤(L*(1+infDist y C))^(3/4:ℝ):=
    rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.2 hL) hDist]) (by norm_num)
  have hL2:L^(3/2:ℝ)≤L^2:=by simpa using rpow_le_rpow_of_exponent_le hL (by norm_num : (3/2:ℝ)≤2)
  have hPpow:P^(3/4:ℝ)=(2^36:ℝ)^(3/4:ℝ)*L^(3/4:ℝ)*(L+infDist y C)^(3/4:ℝ)*(D:ℝ)^(-9/8:ℝ) := by
    unfold P
    rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity),←rpow_mul hDreal.le,show (-3/2:ℝ)*(3/4)=-9/8 by norm_num]
  have hQpow:Q^(1/4:ℝ)=(D:ℝ)^(-1/8:ℝ)*exp (-‖x-y‖^2/(16*(D:ℝ))) := by
    unfold Q
    rw [mul_rpow (by positivity) (by positivity),←rpow_mul hDreal.le,←exp_mul,norm_sub_rev y x,
      show (-1/2:ℝ)*(1/4)=-1/8 by norm_num,show (-‖x-y‖^2/(4*(D:ℝ)))*(1/4) = -‖x-y‖^2/(16*(D:ℝ)) by ring]
  have hCst:(2^36:ℝ)^(3/4:ℝ)≤2^30 := by
    rw [←rpow_natCast (2:ℝ) (36:ℕ),←rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hFac:L^(3/4:ℝ)*(L+infDist y C)^(3/4:ℝ)≤L^2*(1+infDist y C)^(3/4:ℝ) := by
    rw [mul_rpow (by positivity) (by positivity)] at hLL
    calc
      _≤L^(3/4:ℝ)*(L^(3/4:ℝ)*(1+infDist y C)^(3/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hLL (by positivity)
      _=L^(3/2:ℝ)*(1+infDist y C)^(3/4:ℝ) := by
        rw [←mul_assoc,←rpow_add (zero_lt_one.trans_le hL)];norm_num
      _≤_ := mul_le_mul_of_nonneg_right hL2 (by positivity)
  rw [hPpow,hQpow]
  calc
    _=(2^36:ℝ)^(3/4:ℝ)*(L^(3/4:ℝ)*(L+infDist y C)^(3/4:ℝ))*
        ((D:ℝ)^(-9/8:ℝ)*(D:ℝ)^(-1/8:ℝ))*exp (-‖x-y‖^2/(16*(D:ℝ))) := by ring
    _=(2^36:ℝ)^(3/4:ℝ)*(L^(3/4:ℝ)*(L+infDist y C)^(3/4:ℝ))*
        (D:ℝ)^(-5/4:ℝ)*exp (-‖x-y‖^2/(16*(D:ℝ))) := by rw [←rpow_add hDreal];norm_num
    _≤_ := by
      have hU := mul_le_mul hCst hFac (by positivity) (by positivity)
      have hU := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity : 0≤(D:ℝ)^(-5/4:ℝ)))
        (by positivity :0≤exp (-‖x-y‖^2/(16*(D:ℝ))))
      convert hU using 1 <;> ring

end Caloric.Actual
