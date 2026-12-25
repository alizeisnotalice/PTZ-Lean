import Gilbert.TransverseSum
noncomputable section
namespace GS.Levels
/-- Square-root part of the simultaneous signed-sum receiver. Absence of
positive small counts is used explicitly; no number-of-levels factor appears. -/
theorem sqrt_receiver {p x Y s₀:ℝ} (hp : 1/2<p) (xp : 0<x) (yp : 0<Y) (sp : 0<s₀)
    (n : ℕ) (s : ℝ→ℝ) (size : ∀ r∈ladder n x,s r=0 ∨ s₀≤s r)
    (budget : ∀ r∈ladder n x, r*s r≤Y) :
    ((ladder n x).map (fun r => r^p*Real.sqrt (s r))).sum ≤
    Y^p*s₀^(-(p-1/2))/(1-(1/2:ℝ)^(p-1/2)) := by
  let θ := p-1/2
  have tp : 0<θ := by dsimp [θ]; linarith
  let f := fun r : ℝ => if r≤Y/s₀ then r^θ else 0
  have point (r : ℝ) (hr : r∈ladder n x) : r^p*Real.sqrt (s r) ≤ Real.sqrt Y*f r := by
    have rp := positive_levels _ (ladder_admissible n x xp).1 _ hr
    by_cases zero : s r=0
    · have z : 0≤f r := by dsimp only [f]; split_ifs; exact Real.rpow_nonneg rp.le _; exact le_rfl
      simpa only [zero,Real.sqrt_zero,mul_zero] using mul_nonneg (Real.sqrt_nonneg Y) z
    · have ss := (size r hr).resolve_left zero
      have spos := sp.trans_le ss
      have cut : r ≤ Y/s₀ := (le_div_iff₀ sp).mpr ((mul_le_mul_of_nonneg_left ss rp.le).trans (budget r hr))
      have pack := Real.sqrt_le_sqrt (budget r hr)
      rw [Real.sqrt_mul rp.le] at pack
      have ex : r^p=r^θ * Real.sqrt r := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add rp]
        congr 1; dsimp only [θ]; ring
      dsimp only [f]; rw [if_pos cut,ex,mul_assoc,mul_comm (Real.sqrt Y)]
      exact mul_le_mul_of_nonneg_left pack (Real.rpow_nonneg rp.le _)
  apply (sum_cmp _ _ _ point).trans
  rw [sum_scal]
  have dy := dyadic_small tp n x (Y/s₀) xp (div_pos yp sp)
  apply (mul_le_mul_of_nonneg_left dy (Real.sqrt_nonneg Y)).trans
  apply le_of_eq
  dsimp only [f] at *
  rw [Real.div_rpow yp.le sp.le,Real.rpow_neg sp.le,Real.sqrt_eq_rpow]
  have val : Y^(1/2:ℝ)*Y^θ=Y^p := by
    rw [←Real.rpow_add yp]; congr 1; dsimp [θ]; ring
  rw [←val]; ring

/-- Scalar entropy estimate with explicit constants; the logarithm is
1+log(K/s), with s=0 defined in Lean and killed by the prefactor. -/
theorem entropy_receiver_point {γ K t : ℝ} (g0:0<γ) (g1:γ<1) (Kp:0<K) (t0:0≤t) (tK:t≤K) :
    t*Real.sqrt (1+Real.log (K/t)) ≤ Real.sqrt (1+1/(2*(1-γ)))*K^(1-γ)*t^γ := by
  by_cases Z : t=0
  · simp [Z,Real.zero_rpow g0.ne']
  have tp := lt_of_le_of_ne t0 (Ne.symm Z)
  let α := 1-γ
  have ap : 0<α := by dsimp only [α]; linarith
  let u := K/t
  have up : 0<u := div_pos Kp tp
  have u1 : 1≤u := (one_le_div tp).mpr tK
  have ua : 1≤u^(2*α) := Real.one_le_rpow u1 (by positivity)
  have q := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos up (2*α))
  rw [Real.log_rpow up] at q
  have C : 0≤1+1/(2*α) := by positivity
  have step : 1+Real.log u≤ (1+1/(2*α))*u^(2*α) := by
    have A := (le_div_iff₀ (show 0<2*α by positivity)).mpr (show Real.log u*(2*α)≤ u^(2*α)-1 by linarith)
    have B : (u^(2*α)-1)/(2*α) ≤ u^(2*α)/(2*α) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [A.trans B,ua,show (1+1/(2*α))*u^(2*α)=u^(2*α)+u^(2*α)/(2*α) by ring]
  have sq := Real.sqrt_le_sqrt step
  rw [Real.sqrt_mul C,show u^(2*α)=(u^α)^2 by rw [mul_comm (2:ℝ) α,Real.rpow_mul up.le,Real.rpow_two],
    Real.sqrt_sq (Real.rpow_nonneg up.le _)] at sq
  have id : t*u^α=K^α*t^γ := by
    dsimp only [u]; rw [Real.div_rpow Kp.le tp.le]
    have tt : t^γ*t^α=t := by rw [←Real.rpow_add tp,show γ+α=1 by dsimp only [α]; ring,Real.rpow_one]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos tp α)]; linarith only [show t*K^α=K^α*(t^γ*t^α) by rw [tt]; ring]
  have bound := mul_le_mul_of_nonneg_left sq t0
  change t*Real.sqrt (1+Real.log u) ≤ Real.sqrt (1+1/(2*α))*K^α*t^γ
  convert bound using 1
  rw [mul_assoc,←id]; ring
end GS.Levels
