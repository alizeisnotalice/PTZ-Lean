import Mathlib

/-!
# R210: Basic Definitions for Regular Polygon Multipliers

Shared definitions for *Endpoint Bounds for Regular Polygon Multipliers*
(Peng, Tang, Zheng):
- `logTerm M = log(2 + M)`
- rotating orthonormal frame `(unitNormal θ, unitTangent θ)`
- `dot` product on `ℝ × ℝ`
- `realSign` and the directional Hilbert transform multiplier `hilbertSymbol s = -i sgn(s)`
-/

noncomputable section

namespace R210

/-- Logarithmic factor `L_M = log(2 + M)`. -/
def logTerm (M : ℝ) : ℝ := Real.log (2 + M)

lemma logTerm_pos {M : ℝ} (hM : 0 ≤ M) : 0 < logTerm M := by
  unfold logTerm
  apply Real.log_pos
  linarith

lemma logTerm_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ logTerm M :=
  (logTerm_pos hM).le

/-- Euclidean dot product on `ℝ² = ℝ × ℝ`. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- Unit normal vector `n_θ = (cos θ, sin θ)`. -/
def unitNormal (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Unit tangent vector `t_θ = (-sin θ, cos θ)`. -/
def unitTangent (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

lemma dot_unitNormal_self (θ : ℝ) : dot (unitNormal θ) (unitNormal θ) = 1 := by
  simp [dot, unitNormal, ← sq, Real.cos_sq_add_sin_sq]

lemma dot_unitTangent_self (θ : ℝ) : dot (unitTangent θ) (unitTangent θ) = 1 := by
  simp [dot, unitTangent, ← sq, Real.sin_sq_add_cos_sq]

lemma dot_unitNormal_unitTangent (θ : ℝ) : dot (unitNormal θ) (unitTangent θ) = 0 := by
  simp [dot, unitNormal, unitTangent]; ring

/-- Real sign function `sgn : ℝ → {-1, 0, 1}`. -/
def realSign (s : ℝ) : ℝ :=
  if s > 0 then 1 else if s < 0 then -1 else 0

lemma realSign_of_pos {s : ℝ} (hs : 0 < s) : realSign s = 1 := by
  simp [realSign, hs]

lemma realSign_of_neg {s : ℝ} (hs : s < 0) : realSign s = -1 := by
  have h : ¬(s > 0) := not_lt.mpr hs.le
  simp [realSign, h, hs]

lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

lemma abs_realSign_le_one (s : ℝ) : |realSign s| ≤ 1 := by
  unfold realSign
  split_ifs <;> norm_num

/-- Multiplier symbol of the directional Hilbert transform: `m(s) = -i sgn(s)`. -/
def hilbertSymbol (s : ℝ) : ℂ := -Complex.I * (realSign s : ℂ)

lemma hilbertSymbol_of_pos {s : ℝ} (hs : 0 < s) : hilbertSymbol s = -Complex.I := by
  simp [hilbertSymbol, realSign_of_pos hs]

lemma hilbertSymbol_of_neg {s : ℝ} (hs : s < 0) : hilbertSymbol s = Complex.I := by
  simp [hilbertSymbol, realSign_of_neg hs]

lemma hilbertSymbol_zero : hilbertSymbol 0 = 0 := by
  simp [hilbertSymbol, realSign_zero]

end R210
