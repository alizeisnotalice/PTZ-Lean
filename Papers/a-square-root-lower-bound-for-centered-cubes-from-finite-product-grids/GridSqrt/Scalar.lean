import GridSqrt.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar transition estimates. Draft source: proof compilation still pending.
No appeal to a numerical experiment or to the desired grid estimate. -/
noncomputable section
namespace GridSqrt
open Real Set Filter
open scoped Topology

theorem ell_bounds : (0.69314718:ℝ) < ell ∧ ell < 0.69314719 := by
  unfold ell
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

theorem ell_pos : 0 < ell := by linarith [ell_bounds.1]
theorem ell_lt_one : ell < 1 := by linarith [ell_bounds.2]
theorem ell_inv_lt_three_half : 1/ell < 3/2 := by
  apply (div_lt_iff₀ ell_pos).mpr
  linarith [ell_bounds.1]
theorem ell_inv_gt_one : 1 < 1/ell := by
  apply (lt_div_iff₀ ell_pos).mpr
  linarith [ell_lt_one]

theorem a_ge {m : ℕ} (hm : 4≤m) : (3/4:ℝ) ≤ a m := by
  have hmr : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ)<m := by linarith
  unfold a
  have h := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
     (by norm_num : (0:ℝ)<4) hmr)
  linarith
theorem a_lt_one {m : ℕ} (hm : 4≤m) : a m < 1 := by
  have hmp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  unfold a
  linarith [div_pos zero_lt_one hmp]

theorem P_pos {m : ℕ} (hm : 4≤m) : 0 < P m := by
  unfold P
  linarith [a_ge hm, ell_inv_lt_three_half]
theorem P_lt_one {m : ℕ} (hm : 4≤m) : P m < 1 := by
  unfold P
  linarith [a_lt_one hm,ell_inv_gt_one]
theorem limitP_pos : 0<limitP := by
  unfold limitP
  linarith [ell_inv_lt_three_half]
theorem limitP_lt_one : limitP<1 := by
  unfold limitP
  linarith [ell_inv_gt_one]

theorem P4_gt_rational : (0.05730495:ℝ) < P 4 := by
  have h : 1/ell < (1.5:ℝ)-0.05730495 := by
    apply (div_lt_iff₀ ell_pos).mpr
    linarith [mul_lt_mul_of_pos_left ell_bounds.1 (by norm_num : (0:ℝ)<1.5-0.05730495)]
  unfold P a
  norm_num at *
  linarith

theorem limitP_gt_rational : (0.55730495:ℝ) < limitP := by
  have h : 1/ell < (2:ℝ)-0.55730495 := by
    apply (div_lt_iff₀ ell_pos).mpr
    linarith [mul_lt_mul_of_pos_left ell_bounds.1 (by norm_num : (0:ℝ)<2-0.55730495)]
  unfold limitP
  linarith

/-- Exact exponential chord bound. -/
theorem powTwo_chord {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    (2:ℝ)^u ≤ 1+u := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ))
    (Set.mem_univ ell) (show 0≤1-u by linarith) hu (by ring : (1-u)+u=1)
  change (1-u)*Real.exp 0+u*Real.exp ell ≥
    Real.exp ((1-u)*0+u*ell) at h
  rw [Real.exp_zero,show Real.exp ell=2 from Real.exp_log (by norm_num),
    mul_zero,zero_add,show u*ell=log 2*u by unfold ell; ring] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem powTwo_chord_strict {u : ℝ} (hu : 0<u) (hu1 : u<1) :
    (2:ℝ)^u < 1+u := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (0:ℝ))
    (Set.mem_univ ell) ell_pos.ne (show 0<1-u by linarith) hu
    (by ring : (1-u)+u=1)
  change (1-u)*Real.exp 0+u*Real.exp ell >
    Real.exp ((1-u)*0+u*ell) at h
  rw [Real.exp_zero,show Real.exp ell=2 from Real.exp_log (by norm_num),
    mul_zero,zero_add] at h
  rw [show u*ell=log 2*u by unfold ell; ring] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem rho_bounds {m : ℕ} (hm : 4≤m) : 0<rho m ∧ rho m<1 := by
  have hp := P_pos hm
  have hp1 := P_lt_one hm
  have hpow : (1:ℝ)<(2:ℝ)^(P m) := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  have ha : 0<a m := by linarith [a_ge hm]
  refine ⟨div_pos (mul_pos ha (sub_pos.mpr hpow)) hp,?_⟩
  unfold rho
  apply (div_lt_iff₀ hp).mpr
  have hh := powTwo_chord_strict hp hp1
  have hmul := mul_lt_mul_of_pos_right (a_lt_one hm) (sub_pos.mpr hpow)
  linarith

theorem Z_bounds {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    1≤Z u ∧ Z u-1≤u/2 := by
  have hlow : (1:ℝ)≤(2:ℝ)^u := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  unfold Z
  constructor <;> linarith [powTwo_chord hu hu1]

/-- Upper linear drift uses log Z ≤ ell*u and p+u≤P;
no unproved calculus bound. -/
theorem F_upper {m : ℕ} (hm : 4≤m) {p u : ℝ}
    (hp : 0≤p) (hu : 0≤u) (hpu : p+u≤P m) :
    F p u ≤ a m*((2:ℝ)^u-1) := by
  have hu1 : u≤1 := by linarith [P_lt_one hm]
  have hz := Z_bounds hu hu1
  have hz0 : 0<Z u := by linarith [hz.1]
  have hzp : Z u≤(2:ℝ)^u := by
    have hz1 := hz.1
    unfold Z at hz1 ⊢
    linarith
  have hlog : log (Z u)/ell ≤ u := by
    apply (div_le_iff₀ ell_pos).mpr
    have h := Real.log_le_log hz0 hzp
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at h
    unfold ell
    linarith
  have hlog2 : log (Z u)/ell ≤ (Z u-1)/ell :=
    div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hz0) ell_pos.le
  have hCoef : p+log (Z u)/ell ≤ P m := by linarith
  have hm1 := mul_le_mul_of_nonneg_right hCoef (sub_nonneg.mpr hz.1)
  calc
    F p u = (p+log (Z u)/ell)*(Z u-1)+log (Z u)/ell := by unfold F; ring
    _ ≤ P m*(Z u-1)+(Z u-1)/ell := add_le_add hm1 hlog2
    _ = a m*((2:ℝ)^u-1) := by unfold P Z; ring

theorem secant_bound {m : ℕ} (hm : 4≤m) {u : ℝ} (hu : 0≤u) (hup : u≤P m) :
    a m*((2:ℝ)^u-1) ≤ rho m*u := by
  let v := u/(P m)
  have hP := P_pos hm
  have hv0 : 0≤v := div_nonneg hu hP.le
  have hv1 : v≤1 := (div_le_iff₀ hP).mpr (by simpa using hup)
  have hvP : v*P m=u := div_mul_cancel₀ _ hP.ne'
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ))
    (Set.mem_univ (ell*P m)) (show 0≤1-v by linarith) hv0 (by ring : (1-v)+v=1)
  change (1-v)*Real.exp 0+v*Real.exp (ell*P m) ≥
    Real.exp ((1-v)*0+v*(ell*P m)) at h
  rw [Real.exp_zero,mul_zero,zero_add,show v*(ell*P m)=ell*u by rw [←hvP]; ring] at h
  unfold ell at h
  rw [←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h
  have h' : (2:ℝ)^u-1 ≤ v*((2:ℝ)^(P m)-1) := by linarith
  have ha : 0≤a m := by linarith [a_ge hm]
  refine (mul_le_mul_of_nonneg_left h' ha).trans_eq ?_
  unfold rho v
  ring

/-- Explicit uniform quadratic error: |F_p(u)-γ₀(p)u|≤2u² on the
source's full compact triangle. This replaces an unspecified O(u²). -/
theorem F_quadratic {p u : ℝ} (hp : 0≤p) (hp1 : p≤1) (hu : 0≤u) (hu1 : u≤1) :
    |F p u-gamma0 p*u| ≤ 2*u^2 := by
  let v := ell*u
  let δ := Z u-1
  have hv0 : 0≤v := mul_nonneg ell_pos.le hu
  have hvu : v≤u := mul_le_of_le_one_left hu ell_lt_one.le
  have hv1 : |v|≤1 := by rw [abs_of_nonneg hv0]; linarith
  have hz := Z_bounds hu hu1
  have hδ0 : 0≤δ := sub_nonneg.mpr hz.1
  have hδu : δ≤u/2 := hz.2
  have hδexp : δ=(Real.exp v-1)/2 := by
    unfold δ Z v ell
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have hExp := Real.abs_exp_sub_one_sub_id_le hv1
  have hExp1 := Real.add_one_le_exp v
  have hδg : 0≤δ-v/2 := by rw [hδexp]; linarith
  have hδg' : δ-v/2 ≤ u^2/2 := by
    rw [hδexp]
    have hh := (abs_le.mp hExp).2
    have hs := pow_le_pow_left₀ hv0 hvu 2
    linarith
  have h1δ : 0<1+δ := by linarith
  have hl1 := Real.log_le_sub_one_of_pos h1δ
  have hl2 := Real.one_sub_inv_le_log_of_pos h1δ
  have hR0 : 0≤(1+δ)*log (1+δ)-δ := by
    have hh := mul_le_mul_of_nonneg_left hl2 h1δ.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h1δ.ne'] at hh
    linarith
  have hR1 : (1+δ)*log (1+δ)-δ≤δ^2 := by
    have hh := mul_le_mul_of_nonneg_left hl1 h1δ.le
    nlinarith only [hh]
  have hInv : 0<1/ell := div_pos zero_lt_one ell_pos
  have hi2 : 1/ell≤3/2 := ell_inv_lt_three_half.le
  have hδsq := pow_le_pow_left₀ hδ0 hδu 2
  have hR : (1+δ)*log (1+δ)-δ ≤ u^2/4 := by nlinarith
  have hF : F p u-gamma0 p*u =
      (1/ell+p)*(δ-v/2)+((1+δ)*log (1+δ)-δ)/ell := by
    unfold F gamma0 v δ
    rw [show 1+(Z u-1)=Z u by ring]
    field_simp [ell_pos.ne']
    ring
  rw [hF,abs_of_nonneg (add_nonneg
    (mul_nonneg (add_nonneg hInv.le hp) hδg) (div_nonneg hR0 ell_pos.le))]
  have hc : 1/ell+p≤5/2 := by linarith
  have hA := (mul_le_mul_of_nonneg_right hc hδg).trans
    (mul_le_mul_of_nonneg_left hδg' (by norm_num : (0:ℝ)≤5/2))
  have hB := div_le_div_of_nonneg_right hR ell_pos.le
  have hB' : u^2/4/ell≤(3/2)*(u^2/4) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hi2) (by positivity)
  linarith only [hA,hB,hB',sq_nonneg u]

end GridSqrt
