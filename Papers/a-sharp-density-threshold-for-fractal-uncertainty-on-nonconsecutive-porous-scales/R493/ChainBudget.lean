import R493.DensityTransfer
namespace R493
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def chainPrefix (s : ℕ→ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i,s j

lemma chainPrefix_succ (s : ℕ→ℝ) (i : ℕ) :
    chainPrefix s (i+1)=chainPrefix s i+s i := by simp [chainPrefix,Finset.sum_range_succ]

lemma chainPrefix_le_growth (s : ℕ→ℝ) (D : ℝ) (J : ℕ)
    (hD : 1 < D) (hs : ∀ i < J,0 ≤ s i)
    (hg : ∀ i,i+1 < J → D*s i ≤ s (i+1)) :
    ∀ i < J,chainPrefix s i ≤ s i/(D-1) := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp only [chainPrefix,Finset.range_zero,Finset.sum_empty]
    exact div_nonneg (hs 0 hi) (by linarith)
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    rw [chainPrefix_succ]
    apply (le_div_iff₀ (by linarith : 0 < D-1)).2
    have hh := mul_le_mul_of_nonneg_right hprev (by linarith : 0 ≤ D-1)
    rw [div_mul_cancel₀ _ (by linarith)] at hh
    nlinarith [hg i (by omega)]

lemma chainScale_lower (s : ℕ→ℝ) (D : ℝ) (J : ℕ) (hD : 1 < D)
    (hs : ∀ i < J,0 ≤ s i) (hg : ∀ i,i+1 < J → D*s i ≤ s (i+1)) :
    ∀ i < J,s 0 ≤ s i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hprev := ih (by omega)
    exact hprev.trans (le_trans (by nlinarith [hs i (by omega)]) (hg i hi))

/-- The actual geometric decay of all preceding amplified errors. -/
theorem chainError_bound (s : ℕ→ℝ) (D c C ε : ℝ) (J : ℕ)
    (hD : 1 < D) (hc : 0 < c) (hC : 0 ≤ C) (he : 0 < ε) (hJ : 0 < J)
    (hs : ∀ i < J,0 ≤ s i) (hg : ∀ i,i+1 < J → D*s i ≤ s (i+1))
    (hDC : C/(D-1) ≤ c/2) (hinit : 2/c*Real.log ((J:ℝ)/ε) ≤ s 0) :
    ∀ i < J,Real.exp (C*chainPrefix s i)*Real.exp (-c*s i) ≤ ε/J := by
  intro i hi
  rw [←Real.exp_add]
  have hprefix := chainPrefix_le_growth s D J hD hs hg i hi
  have hlow := chainScale_lower s D J hD hs hg i hi
  have hCsum : C*chainPrefix s i ≤ (c/2)*s i := by
    calc
      _ ≤ C*(s i/(D-1)) := mul_le_mul_of_nonneg_left hprefix hC
      _ = (C/(D-1))*s i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDC (hs i hi)
  have hlog : Real.log ((J:ℝ)/ε) ≤ c*s i/2 := by
    have hh := hinit.trans hlow
    have hmul := mul_le_mul_of_nonneg_right hh hc.le
    have hEq : 2/c*Real.log ((J:ℝ)/ε)*c=2*Real.log ((J:ℝ)/ε) := by field_simp
    rw [hEq] at hmul
    linarith
  calc
    _ ≤ Real.exp (-c*s i/2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-Real.log ((J:ℝ)/ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = ε/J := by
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      field_simp

/-- Exact finite telescope with a fixed ambient norm. -/
theorem chainTelescoping (s L : ℕ→ℝ) (C ε F : ℝ) (J : ℕ) (hJ : 0 < J)
    (hstep : ∀ i < J,
      Real.exp (C*chainPrefix s i)*L i ≤ Real.exp (C*chainPrefix s (i+1))*L (i+1)+(ε/J)*F) :
    L 0 ≤ Real.exp (C*chainPrefix s J)*L J+ε*F := by
  have H : ∀ k ≤ J,L 0 ≤ Real.exp (C*chainPrefix s k)*L k+(k:ℝ)*(ε/J)*F := by
    intro k hk
    induction k with
    | zero => simp [chainPrefix]
    | succ k ih =>
      have hh := ih (by omega)
      have hn := hstep k (by omega)
      push_cast
      linarith
  have h := H J le_rfl
  have hEq : (J:ℝ)*(ε/J)*F=ε*F := by
    field_simp [show (J:ℝ)≠0 by exact_mod_cast hJ.ne']
  rwa [hEq] at h

def chainRadius (r0 lam : ℝ) (i : ℕ) : ℝ := r0/lam^i

def chainScale (r0 lam : ℝ) (u : ℕ→ℕ) (i : ℕ) : ℝ :=
  chainRadius r0 lam (i+1)*(2:ℝ)^(u i)

lemma chainRadius_pos (r0 lam : ℝ) (i : ℕ) (hr : 0 < r0) (hlam : 0 < lam) :
    0 < chainRadius r0 lam i := by unfold chainRadius; positivity

lemma chainRadius_relation (r0 lam : ℝ) (i : ℕ) (hlam : 0 < lam) :
    lam*chainRadius r0 lam (i+1)=chainRadius r0 lam i := by
  unfold chainRadius
  rw [pow_succ]
  field_simp <;> ring

theorem chainRadius_exists (r0 lam r : ℝ) (hr0 : 0 < r0) (hlam : 1 < lam) (hr : 0 < r) :
    ∃ J : ℕ,0 < J ∧ chainRadius r0 lam J ≤ r := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (r0/r) hlam
  refine ⟨J+1,by omega,?_⟩
  have hh : r0/r < lam^(J+1) := hJ.trans_le (pow_le_pow_right₀ hlam.le (by omega))
  unfold chainRadius
  exact (div_le_iff₀ (by positivity)).2 (by
    have h := (div_lt_iff₀ hr).1 hh
    linarith [h])

lemma chainScale_growth (r0 lam : ℝ) (u : ℕ→ℕ) (m i : ℕ)
    (hr0 : 0 < r0) (hlam : 0 < lam) (hu : u i+m ≤ u (i+1)) :
    (2:ℝ)^m/lam*chainScale r0 lam u i ≤ chainScale r0 lam u (i+1) := by
  unfold chainScale chainRadius
  have hh : (2:ℝ)^(u i+m) ≤ (2:ℝ)^(u (i+1)) :=
    pow_le_pow_right₀ (by norm_num) hu
  rw [pow_add] at hh
  calc
    (2:ℝ)^m/lam*(r0/lam^(i+1)*(2:ℝ)^(u i)) =
        r0/lam^(i+2)*((2:ℝ)^(u i)*(2:ℝ)^m) := by
          rw [show i+2=(i+1)+1 by omega,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

lemma chainConstants_exists (r0 lam ν c C H ε : ℝ) (J : ℕ)
    (hr0 : 0 < r0) (hlam : 1 < lam) (hν : 0 < ν) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : 0 < H) (he : 0 < ε) (hJ : 0 < J) :
    ∃ m : ℕ,0 < m ∧ 1 < (2:ℝ)^m/lam ∧
      C/((2:ℝ)^m/lam-1) ≤ c/2 ∧ 4/ν ≤ (2:ℝ)^m ∧
      H ≤ chainRadius r0 lam 1*(2:ℝ)^m ∧
      2/c*Real.log ((J:ℝ)/ε) ≤ chainRadius r0 lam 1*(2:ℝ)^m := by
  let r1 := chainRadius r0 lam 1
  have hr1 : 0 < r1 := chainRadius_pos _ _ _ hr0 (by linarith)
  let L := max (lam*(2+2*C/c)) (max (4/ν) (max (H/r1) ((2/c*Real.log ((J:ℝ)/ε))/r1)))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt L (by norm_num : 1 < (2:ℝ))
  let m := k+1
  have hL : L < (2:ℝ)^m := hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : lam*(2+2*C/c) < (2:ℝ)^m := (le_max_left _ _).trans_lt hL
  have h2 : 4/ν < (2:ℝ)^m := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hL
  have h3 : H/r1 < (2:ℝ)^m :=
    (le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have h4 : (2/c*Real.log ((J:ℝ)/ε))/r1 < (2:ℝ)^m :=
    (le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have H1 := (lt_div_iff₀ (show 0 < lam by linarith)).2 (by simpa [mul_comm] using h1)
  have H1' : 2 + 2*C/c < (2:ℝ)^m/lam := by convert H1 using 1 <;> ring
  have hnn : 0 ≤ 2*C/c := by positivity
  have hD : 1 < (2:ℝ)^m/lam := by linarith only [H1',hnn]
  refine ⟨m,by dsimp [m]; omega,hD,?_,h2.le,?_,?_⟩
  · apply (div_le_iff₀ (by linarith : 0 < (2:ℝ)^m/lam-1)).2
    have hmul := mul_le_mul_of_nonneg_right H1'.le (show 0 ≤ c/2 by positivity)
    have hEq : (2+2*C/c)*(c/2)=c+C := by field_simp <;> ring
    rw [hEq] at hmul
    nlinarith
  · exact le_of_lt (by simpa [mul_comm] using (div_lt_iff₀ hr1).1 h3)
  · exact le_of_lt (by simpa [mul_comm] using (div_lt_iff₀ hr1).1 h4)

end
end R493
