import R339.CSWZMacroExtractionBudget
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma dyScale_power_mixed {j n:ℕ}(hn:n≤j)(a b:ℝ):
    dyScale n^a*dyScale (j-n)^b=
      Real.exp (-Real.log 2*(a*(n:ℝ)+b*((j-n:ℕ):ℝ))):=by
  rw [dyScale_pow_exp,dyScale_pow_exp,←Real.exp_add]
  congr 1
  ring

lemma dyScale_loss_absorb {j:ℕ}{z F M b:ℝ}(hM:0≤M)
    (H:dyScale j^(z-b)*M≤dyScale j^(-b)*F):
    dyScale j^z*M≤F:=by
  apply (mul_le_mul_left (Real.rpow_pos_of_pos (dyScale_pos j) (-b))).mp
  calc
    _=dyScale j^(z-b)*M:=by rw [←mul_assoc,←Real.rpow_add (dyScale_pos j)];congr 2;ring
    _≤_:=H

/-- Scalar endpoint of the actual small-drop branch. A uniform
positive proportion of the depth receives the high gain; the fine
loss and the explicitly paid total loss are absorbed by that gain. -/
theorem actual_small_gain_absorb {B j n:ℕ}(hB:0<B)(hn:n≤j)
    {k η r ρ α a μ M F:ℝ}(hα:α*(j:ℝ)≤(n:ℝ))(hr:0≤r)(hρ:0≤ρ)
    (hM:0≤M)(hBud:a+ρ+μ≤r*α)
    (H:Real.exp (macroLog B*((k-η+r)*(n:ℝ)))*dyScale (B*j-B*n)^(η+ρ-k)*M≤(baseScale B j)^(-a)*F):
    (baseScale B j)^(η-k-μ)*M≤F:=by
  have hnB:B*n≤B*j:=Nat.mul_le_mul_left B hn
  have Hn:((B*j-B*n:ℕ):ℝ)=(B:ℝ)*((j:ℝ)-(n:ℝ)):=by rw [Nat.cast_sub hnB];push_cast;ring
  have eC:Real.exp (macroLog B*((k-η+r)*(n:ℝ)))=dyScale (B*n)^(η-k-r):=by
    change _=(baseScale B n)^(η-k-r)
    rw [baseScale_macroExp]
    congr 1
    ring
  have hDepth:(η-k-r)*((B*n:ℕ):ℝ)+(η+ρ-k)*((B*j-B*n:ℕ):ℝ) ≤
      (η-k-μ-a)*((B*j:ℕ):ℝ):=by
    rw [Hn];push_cast
    have H0:=mul_le_mul_of_nonneg_left hα hr
    have H1:=mul_le_mul_of_nonneg_right hBud (Nat.cast_nonneg (α:=ℝ) j)
    have H2:=mul_nonneg hρ (sub_nonneg.mpr (show (n:ℝ)≤j by exact_mod_cast hn))
    have H3:(η-k-r)*(n:ℝ)+(η+ρ-k)*((j:ℝ)-(n:ℝ))≤(η-k-μ-a)*(j:ℝ):=by
      nlinarith only [H0,H1,H2,mul_nonneg hρ (Nat.cast_nonneg (α:=ℝ) n)]
    calc
      _=(B:ℝ)*((η-k-r)*(n:ℝ)+(η+ρ-k)*((j:ℝ)-(n:ℝ))):=by ring
      _≤(B:ℝ)*((η-k-μ-a)*(j:ℝ)):=mul_le_mul_of_nonneg_left H3 (Nat.cast_nonneg _)
      _=_:=by ring
  have hPow:(baseScale B j)^(η-k-μ-a) ≤ dyScale (B*n)^(η-k-r)*dyScale (B*j-B*n)^(η+ρ-k):=by
    rw [dyScale_power_mixed hnB,show baseScale B j=dyScale (B*j) from rfl,dyScale_pow_exp]
    apply Real.exp_le_exp.mpr
    have HE:=mul_le_mul_of_nonneg_left hDepth (Real.log_pos (by norm_num:1<(2:ℝ))).le
    nlinarith only [HE]
  rw [eC] at H
  exact dyScale_loss_absorb hM ((mul_le_mul_of_nonneg_right hPow hM).trans H)

/-- Scalar endpoint of the actual large-drop branch. The number of
actual retained points is at least a near-critical power, the
sparse gain is received on a fixed positive share of physical depth,
and the true summed overlap loss has already been counted. -/
theorem actual_large_gain_absorb {j h:ℕ}(hh:h≤j)
    {k η ρ u ε a μ β P M F:ℝ}(hβ:β*(j:ℝ)≤(h:ℝ))(hρ:0≤ρ)(hu:0≤u)(hM:0≤M)
    (hP:dyScale j^(ε-k)≤P)(hBud:a+u+ε+μ≤ρ*β)
    (H:dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*P*M≤dyScale j^(-a)*F):
    dyScale j^(η-k-μ)*M≤F:=by
  have hDepth:(η-ρ)*(h:ℝ)+(η+u)*((j-h:ℕ):ℝ)+(ε-k)*(j:ℝ)≤
      (η-k-μ-a)*(j:ℝ):=by
    rw [Nat.cast_sub hh]
    have H0:=mul_le_mul_of_nonneg_left hβ hρ
    have H1:=mul_le_mul_of_nonneg_right hBud (Nat.cast_nonneg (α:=ℝ) j)
    have H2:=mul_nonneg hu (Nat.cast_nonneg (α:=ℝ) h)
    nlinarith only [H0,H1,H2]
  have hPow:dyScale j^(η-k-μ-a)≤dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*dyScale j^(ε-k):=by
    rw [mul_comm (dyScale (j-h)^(η+u)),dyScale_power_mixed hh,dyScale_pow_exp j (ε-k),←Real.exp_add,dyScale_pow_exp j (η-k-μ-a)]
    apply Real.exp_le_exp.mpr
    have HE:=mul_le_mul_of_nonneg_left hDepth (Real.log_pos (by norm_num:1<(2:ℝ))).le
    nlinarith only [HE]
  have H0:dyScale j^(η-k-μ-a)*M≤dyScale (j-h)^(η+u)*dyScale h^(η-ρ)*P*M:=
    mul_le_mul_of_nonneg_right (hPow.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (Real.rpow_nonneg (dyScale_pos _).le _)))) hM
  exact dyScale_loss_absorb hM (H0.trans H)

end
end R339.CSWZ
