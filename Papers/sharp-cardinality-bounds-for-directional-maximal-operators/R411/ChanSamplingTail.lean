import Mathlib
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def chanHitCount {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) : ℝ :=
  ∑ j : Fin N,if x j∈R then 1 else 0

/-- Exact finite exponential moment of the iid hit count. This is the
counting version, so rational weights can be represented by integer
copies without measure-theoretic assumptions. -/
lemma chanHit_exp_sum {H : Type} [Fintype H] (N : ℕ) (R : Finset H) :
    (∑ x : Fin N→H,Real.exp (-chanHitCount R x))=
      (∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0)))^N := by
  have H := Finset.sum_pow' (Finset.univ : Finset H)
    (fun h=>Real.exp (-(if h∈R then (1:ℝ) else 0))) N
  rw [Fintype.piFinset_univ] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro x hx
  rw [chanHitCount,← Finset.sum_neg_distrib,Real.exp_sum]

theorem chanHit_lower_count {H : Type} [Fintype H] (N : ℕ) (R : Finset H) (τ : ℝ) :
    ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)).card:ℝ)≤
      Real.exp τ*(∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0)))^N := by
  rw [← chanHit_exp_sum,Finset.mul_sum]
  let S := Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)
  calc
    _=∑ x∈S,(1:ℝ) := by simp [S]
    _≤∑ x∈S,Real.exp τ*Real.exp (-chanHitCount R x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have H := (Finset.mem_filter.mp hx).2
      linarith
    _≤∑ x : Fin N→H,Real.exp τ*Real.exp (-chanHitCount R x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>by positivity)

lemma chanHit_exp_single_sum {H : Type} [Fintype H] (R : Finset H) :
    (∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0))) =
      (Fintype.card H:ℝ)-(R.card:ℝ)*(1-Real.exp (-1)) := by
  simp_rw [apply_ite (fun x : ℝ=>-x),apply_ite Real.exp,neg_zero,Real.exp_zero]
  rw [Finset.sum_ite]
  have hRcard : ((Finset.univ.filter (fun h : H=>h∈R)).card:ℝ)=(R.card:ℝ) := by
    rw [show Finset.univ.filter (fun h : H=>h∈R)=R by ext x; simp]
  have H' : ((Finset.univ.filter (fun h : H=>h∉R)).card:ℝ)=(Fintype.card H:ℝ)-(R.card:ℝ) := by
    rw [show Finset.univ.filter (fun h : H=>h∉R)=Finset.univ\R by ext x; simp]
    rw [Finset.card_sdiff (Finset.subset_univ R),Finset.card_univ,Nat.cast_sub (Finset.card_le_univ R)]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [hRcard,H',mul_one]
  ring

/-- A heavy set is hit at least N/(4r) times by at least half of all
length-N samples if N≥4r. Used in the second sample of the finite
double-sampling epsilon-net argument. -/
theorem chanHeavyRange_half_samples {H : Type} [Fintype H] [Nonempty H]
    (N : ℕ) (R : Finset H) (r : ℝ) (hr : 0<r)
    (hHeavy : (Fintype.card H:ℝ)/r≤R.card) (hN : 4*r≤N) :
    ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<(N:ℝ)/(4*r))).card:ℝ)≤
      (Fintype.card H:ℝ)^N/2 := by
  let K := (Fintype.card H:ℝ)
  have hK : 0<K := by unfold K; exact_mod_cast Fintype.card_pos
  let p := (R.card:ℝ)/K
  have hp0 : 0≤p := by unfold p; positivity
  have hp1 : p≤1 := by unfold p; rw [div_le_one hK]; unfold K; exact_mod_cast Finset.card_le_univ R
  have hp : r⁻¹≤p := by
    unfold p
    apply (le_div_iff₀ hK).2
    simpa [K,div_eq_mul_inv,mul_comm] using hHeavy
  have he : Real.exp (-1:ℝ)≤1/2 := by
    rw [Real.exp_neg]
    have H := Real.add_one_le_exp (1:ℝ)
    simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0<(2:ℝ))).2 (by linarith)
  let τ := (N:ℝ)/(4*r)
  have hBound := chanHit_lower_count N R τ
  rw [chanHit_exp_single_sum] at hBound
  change ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)).card:ℝ)≤
    Real.exp τ*(K-(R.card:ℝ)*(1-Real.exp (-1)))^N at hBound
  have hS0 : 0≤1-p*(1-Real.exp (-1)) := by
    have HH := mul_le_mul_of_nonneg_left hp1 (by linarith : 0≤1-Real.exp (-1))
    linarith [Real.exp_pos (-1:ℝ)]
  have hS1 : 1-p*(1-Real.exp (-1))≤Real.exp (-p/2) := by
    have HH := Real.add_one_le_exp (-p/2)
    nlinarith [mul_le_mul_of_nonneg_left he hp0]
  have hSk : K-(R.card:ℝ)*(1-Real.exp (-1))=K*(1-p*(1-Real.exp (-1))) := by
    dsimp [p]
    field_simp [hK.ne'] <;> ring
  rw [hSk,mul_pow] at hBound
  refine hBound.trans ?_
  have HH := pow_le_pow_left₀ hS0 hS1 N
  have HH' := mul_le_mul_of_nonneg_left HH (mul_nonneg (Real.exp_pos τ).le (pow_nonneg hK.le N))
  rw [← Real.exp_nat_mul] at HH'
  refine (show Real.exp τ*(K^N*(1-p*(1-Real.exp (-1)))^N)≤
      (K^N)*Real.exp (τ+(N:ℝ)*(-p/2)) by
      calc
        _=(Real.exp τ*K^N)*(1-p*(1-Real.exp (-1)))^N := by ring
        _≤(Real.exp τ*K^N)*Real.exp ((N:ℝ)*(-p/2)) := HH'
        _=_ := by rw [Real.exp_add]; ring).trans ?_
  have hτ : 1≤τ := (one_le_div (by positivity)).2 hN
  have hP : τ+(N:ℝ)*(-p/2)≤-1 := by
    have H := mul_le_mul_of_nonneg_left hp (by positivity : 0≤(N:ℝ)/2)
    have hEq : (N:ℝ)/2*r⁻¹=2*τ := by unfold τ; field_simp [hr.ne'] <;> ring
    rw [hEq] at H
    linarith
  have hExp := (Real.exp_le_exp.mpr hP).trans he
  exact (mul_le_mul_of_nonneg_left hExp (pow_nonneg hK.le N)).trans_eq (by ring)

end
end R411
