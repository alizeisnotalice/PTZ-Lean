import R506.FringeCaps
import R506.Mass
noncomputable section
namespace PTZ.R506
def rateC (d k:ℕ) : ℝ :=
    (peak d * Real.exp (-2*Real.pi)/2) * capConstant k /
     ((2000*((k:ℝ)+1))^((k:ℝ)*((3:ℝ)/2))) / (4*pktMass d)
theorem rateC_pos (d k:ℕ) : 0<rateC d k := by
  have := peak_pos d; have := pktMass_pos d; have := capConstant_pos k
  unfold rateC; positivity

theorem full_rate_ineq (d k:ℕ) (hk:k+1=d+d) {R:ℝ} (hR:2000*((k:ℝ)+1)≤R) :
    rateC d k * R^((d:ℝ)-7/2) * (2*pktMass d) <
      (Fintype.card (GIndex k R):ℝ)^((3:ℝ)/2) *
        (peak d * Real.exp (-2*Real.pi)/2) * (capConstant k / R^(k+3)) := by
  let N:ℝ := Fintype.card (GIndex k R)
  let D:ℝ := 2000*((k:ℝ)+1)
  let t:ℝ := (k:ℝ)*((3:ℝ)/2)
  let q:ℝ := peak d*Real.exp (-2*Real.pi)/2
  have ht : 0<R := by have : (0:ℝ)≤k := Nat.cast_nonneg k; linarith
  have hD : 0<D := by unfold D; positivity
  have hq : 0<q := by unfold q; have := peak_pos d; positivity
  have hC := capConstant_pos k
  have hP := pktMass_pos d
  have h1 : (R/D)^k ≤ N := gridN_count k hR
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ (R/D)^k) h1 (by norm_num : (0:ℝ) ≤ 3/2)
  have h3 : R^t/D^t ≤ N^((3:ℝ)/2) := by
    rw [←Real.div_rpow ht.le hD.le,Real.rpow_mul (by positivity),Real.rpow_natCast]
    exact h2
  have hc : (k:ℝ)+1 = d+d := by exact_mod_cast hk
  have hd : R^((d:ℝ)-7/2) * R^(k+3) = R^t := by
    rw [← Real.rpow_add_natCast ht.ne']; congr 1; dsimp [t]; push_cast; linarith
  have he : rateC d k * R^((d:ℝ)-7/2) * (2*pktMass d) =
      (R^t/D^t) * q * (capConstant k/R^(k+3)) / 2 := by
    rw [← hd]
    change (q*capConstant k/D^t/(4*pktMass d)) * _ * (2*pktMass d) = _
    field_simp
    ring
  rw [he]
  have pos : 0<(R^t/D^t)*q*(capConstant k/R^(k+3)) := by positivity
  apply lt_of_lt_of_le (show _/2 < (R^t/D^t)*q*(capConstant k/R^(k+3)) by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hq.le) (by positivity)

theorem root_weight (N:ℝ) (hN:0<N) :
    N*(Real.sqrt N)⁻¹^2=1 ∧ N*((Real.sqrt N)⁻¹)*N=N^((3:ℝ)/2) := by
  constructor
  · rw [inv_pow,Real.sq_sqrt hN.le,mul_inv_cancel₀ hN.ne']
  · rw [show (3:ℝ)/2=1/2+1 by norm_num, Real.rpow_add_one hN.ne', ← Real.sqrt_eq_rpow]
    have hn := Real.sq_sqrt hN.le; have hs:=Real.sqrt_pos.mpr hN
    field_simp
end PTZ.R506
