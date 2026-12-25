import Mathlib
namespace R493
noncomputable section

lemma massSquare_partial (D V M C L ε : ℝ) (hD : 0 ≤ D) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hC : 0 < C) (hL : 0 < L) (he : 0 ≤ ε)
    (h : Real.sqrt D≤C*L*Real.sqrt V+C*ε*Real.sqrt M) :
    (max 0 (Real.sqrt D-C*ε*Real.sqrt M))^2/(C^2*L^2) ≤ V := by
  have hh : max 0 (Real.sqrt D-C*ε*Real.sqrt M) ≤ C*L*Real.sqrt V := by
    exact max_le (by positivity) (by linarith)
  have hsq := sq_le_sq₀ (le_max_left _ _) (by positivity : 0 ≤ C*L*Real.sqrt V) |>.2 hh
  rw [mul_pow,mul_pow,Real.sq_sqrt hV] at hsq
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

lemma massSquare_all (V M C L : ℝ) (hV : 0 ≤ V) (hM : 0 ≤ M) (hC : 0 < C) (hL : 0 < L)
    (h : Real.sqrt M ≤ C*L*Real.sqrt V+C*(1/(2*C))*Real.sqrt M) :
    M/(4*C^2*L^2) ≤ V := by
  have hh : C*(1/(2*C))=1/2 := by field_simp <;> ring
  rw [hh] at h
  have hx : Real.sqrt M ≤ 2*C*L*Real.sqrt V := by linarith
  have hn : 0 ≤ 2*C*L*Real.sqrt V := by positivity
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg M) hn).2 hx
  rw [Real.sq_sqrt hM,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hV] at hsq
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

end
end R493
