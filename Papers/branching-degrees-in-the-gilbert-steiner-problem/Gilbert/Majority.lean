import Gilbert.Occupancy
noncomputable section
namespace GS.Levels
/-- Explicit squared budget used in the majority branch: small groups are
controlled by the first axial gap, large ones by the second axial gap. -/
theorem majority_combine {F P D Kpow κ δ η A X Y:ℝ}
    (P0:0≤P) (FP:P≤F) (D0:0≤D) (X0:0≤X) (Y0:0≤Y)
    (κ0:0<κ) (δ0:0<δ) (K0:0≤Kpow) (A0:0≤A)
    (first:δ*D≤F-P) (second:κ*A^2≤F^2-P^2)
    (small:4*X^2≤Kpow^2*F*(δ*D)) (large:Y≤η*Kpow*A) (eta:0≤η)
    (choice:4*η^2≤κ) :
    (X+Y)^2 ≤ Kpow^2*(F^2-P^2) := by
  have f0:=P0.trans FP
  have B := mul_le_mul_of_nonneg_left first (mul_nonneg (sq_nonneg Kpow) f0)
  have Xb : 4*X^2 ≤ Kpow^2*(F^2-P^2) := by
    apply small.trans (B.trans _)
    have := mul_nonneg P0 (sub_nonneg.mpr FP)
    calc
      Kpow^2*F*(F-P) = Kpow^2*(F*(F-P)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [this]) (sq_nonneg Kpow)
  have C:=mul_le_mul_of_nonneg_right choice (sq_nonneg A)
  have E:=mul_le_mul_of_nonneg_left (C.trans second) (sq_nonneg Kpow)
  have S:=mul_self_le_mul_self Y0 large
  nlinarith only [Xb,E,S,sq_nonneg (X-Y)]

theorem monotone_entropy_envelope {s k K:ℝ} (s0:0≤s) (sk:s≤k) (kK:k≤K) :
    s*Real.sqrt (1+Real.log (K/s)) ≤ k*Real.sqrt (1+Real.log (K/k)) := by
  rcases s0.eq_or_lt with h|sp
  · subst s; simpa using mul_nonneg sk (Real.sqrt_nonneg _)
  have kp:=sp.trans_le sk
  have Kp:=kp.trans_le kK
  have L0:=Real.log_nonneg ((one_le_div kp).mpr kK)
  have T0:=Real.log_nonneg ((one_le_div sp).mpr (sk.trans kK))
  have logeq : Real.log (K/s)=Real.log (K/k)+Real.log (k/s) := by
    rw [Real.log_div Kp.ne' sp.ne',Real.log_div Kp.ne' kp.ne',Real.log_div kp.ne' sp.ne'];ring
  have L:=Real.log_le_sub_one_of_pos (div_pos kp sp)
  have mk:=mul_le_mul_of_nonneg_left L (sq_nonneg s)
  have q : s^2*(k/s-1)=s*(k-s) := by field_simp;ring
  rw [q] at mk
  have ss:=mul_self_le_mul_self sp.le sk
  have mm:=mul_le_mul_of_nonneg_right ss L0
  have pp:=mul_nonneg (sub_nonneg.mpr sk) kp.le
  have bound : s^2*(1+Real.log (K/s)) ≤ k^2*(1+Real.log (K/k)) := by rw [logeq];nlinarith only [mk,ss,mm,pp]
  have r1:=Real.sq_sqrt (show 0≤1+Real.log (K/s) by linarith)
  have r2:=Real.sq_sqrt (show 0≤1+Real.log (K/k) by linarith)
  have sq : (s*Real.sqrt (1+Real.log (K/s)))^2 ≤ (k*Real.sqrt (1+Real.log (K/k)))^2 := by simpa [mul_pow,r1,r2] using bound
  exact (sq_le_sq₀ (mul_nonneg sp.le (Real.sqrt_nonneg _)) (mul_nonneg kp.le (Real.sqrt_nonneg _))).mp sq
end GS.Levels
