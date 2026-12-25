import Gilbert.EqualFixed
noncomputable section
open Filter Set
namespace GS.EqualLadder
/-- Exact two-sided fixed-p order of the equal-mass free-center problem in the
paper's ambient dimension d, not dimension d+1 or a subsequence. -/
theorem equal_fixed_order {p : ℝ} (hp:1/2<p) (hp':p<1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ d:ℕ in atTop,
      between (equalMassCounts d p) (c*(d:ℝ)^(1/(2*(1-p)))) (C*(d:ℝ)^(1/(2*(1-p)))) := by
  obtain ⟨b,b0,lo⟩ := fixed_equal_lower hp hp'
  obtain ⟨C,C0,up⟩ := uniform_restricted_upper hp hp'
  let h := 1/(2*(1-p))
  have hp0:0<h := by dsimp only [h]; have := sub_pos.mpr hp';positivity
  have tw:0<(2:ℝ)^h := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨b/(2:ℝ)^h,C,div_pos b0 tw,C0,?_⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp lo
  apply eventually_atTop.mpr; refine ⟨n₀+2,?_⟩
  intro d hd
  have d2:2≤d := by omega
  have hq:n₀≤d-1 := by omega
  obtain ⟨n,hn',B⟩ := hn (d-1) hq
  rw [show d-1+1=d by omega] at hn'
  have q0:0≤((d-1:ℕ):ℝ) := Nat.cast_nonneg _
  have bound : (d:ℝ)≤2*((d-1:ℕ):ℝ) := by exact_mod_cast (show d≤2*(d-1) by omega)
  have P := Real.rpow_le_rpow (Nat.cast_nonneg _) bound hp0.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) q0] at P
  have red : (b/(2:ℝ)^h)*(d:ℝ)^h≤b*((d-1:ℕ):ℝ)^h := by
    have m:=mul_le_mul_of_nonneg_left P (div_nonneg b0.le tw.le)
    apply m.trans_eq; field_simp; ring
  refine ⟨fun m hm => ?_,⟨n,hn',red.trans B⟩⟩
  have u := up d d2 (some 1) (some 1) (fun r hr => by simpa using le_of_eq (Option.some.inj hr)) m (Or.inl hm)
  have mf : massFactor d (some 1) (some 1)≤1 := by simp [massFactor]
  calc
    _ ≤ _ := u
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left mf (mul_nonneg C0.le (Real.rpow_nonneg (Nat.cast_nonneg d) h))
end GS.EqualLadder
