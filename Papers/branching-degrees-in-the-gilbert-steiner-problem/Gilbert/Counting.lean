import Gilbert.Class
import Gilbert.PairBound
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS
variable {d : ℕ} {ι κ : Type*} [DecidableEq κ]

def blockK (p : ℝ) := 2*((2:ℝ)^p)^2/(2*p-1) + ((2:ℝ)^p)^2

theorem shell_energy (s : Finset ι) (e : ι → Space d) (m : ι → ℝ)
    (unit : ∀ i ∈ s, ‖e i‖=1) {p l : ℝ} (hp : 1/2<p) (hp' : p<1) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    (∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫^2) + ‖∑ i ∈ s,e i‖^2 ≤ blockK p * (s.card:ℝ)^(2*p) := by
  have H := projection_block_gram_bound s e unit (A:=2*((2:ℝ)^p)^2/(2*p-1)*(s.card:ℝ)^(2*p-1))
      (fun v hv => by
        simpa only [real_inner_comm v] using shell_squared_projection s m e v hv hp hp' hl mass test)
  have V := shell_vector_sum s m e (by linarith : 0<p) hl mass test
  have V2 := mul_self_le_mul_self (norm_nonneg _) V
  have kpow : (s.card:ℝ) * (s.card:ℝ)^(2*p-1) = (s.card:ℝ)^(2*p) := by
    calc
      _ = (s.card:ℝ)^(1:ℝ)*(s.card:ℝ)^(2*p-1) := by rw [Real.rpow_one]
      _ = (s.card:ℝ)^(1+(2*p-1)) := (Real.rpow_add' (Nat.cast_nonneg _) (by linarith : 1+(2*p-1)≠0)).symm
      _ = _ := by congr 1; ring
  have pk : ((s.card:ℝ)^p)^2 = (s.card:ℝ)^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num; congr 1; ring
  have hvec : ‖∑ i ∈ s,e i‖^2 ≤ ((2:ℝ)^p)^2*(s.card:ℝ)^(2*p) := by
    rw [←pk, ←mul_pow]; simpa only [sq] using V2
  apply (add_le_add H hvec).trans
  dsimp only [blockK]
  rw [add_mul]
  rw [← mul_assoc, mul_comm (s.card:ℝ),mul_assoc,kpow]

theorem blockK_pos {p : ℝ} (hp : 1/2<p) : 0 < blockK p := by
  unfold blockK
  have h : 0<2*p-1 := by linarith
  positivity

/-- Proposition 2.2, one separated class: the exact squared Gram estimate and the
explicit cardinal bound, uniformly in all the mass shells of the class. -/
theorem separated_class_card (s : Finset ι) (types : Finset κ) (key : ι → κ) (scale : κ → ℝ)
    (maps : ∀ i ∈ s, key i ∈ types) (e : ι → Space d) (m : ι → ℝ)
    (unit : ∀ i ∈ s, ‖e i‖=1) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (scalepos : ∀ c ∈ types, 0 < scale c) (mass : ∀ i ∈ s, scale (key i) ≤ m i ∧ m i ≤ 2*scale (key i))
    (test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p)
    (cross : ∀ i ∈ s, ∀ j ∈ s, key i ≠ key j → ⟪e i,e j⟫ ≤ 1/(2*(d:ℝ))) :
    (s.card:ℝ) ≤ (2*blockK p*d)^(1/(2*(1-p))) := by
  classical
  have D : (1:ℝ)≤d := by exact_mod_cast hd
  have K := blockK_pos hp
  have coeff : 1/(d:ℝ)-1/(2*d)=1/(2*d) := by field_simp; ring
  have hlow := gram_polynomial_lower s e unit hd (ε:=1/(2*d)) ((div_le_one (by positivity)).mpr (by linarith))
  rw [coeff] at hlow
  have hupper := polynomial_split s types key maps e unit (by positivity) cross
  have bound : (1/(2*(d:ℝ))) * (s.card:ℝ)^2 ≤ blockK p * (s.card:ℝ)^(2*p) := calc
    _ ≤ _ := hlow.trans hupper
    _ ≤ ∑ c ∈ types, blockK p*((s.filter (fun i => key i=c)).card:ℝ)^(2*p) := by
      apply Finset.sum_le_sum; intro c hc
      let T := s.filter (fun i => key i=c)
      have hT : T ⊆ s := Finset.filter_subset _ _
      exact shell_energy T e m (fun i hi => unit i (hT hi)) hp hp' (scalepos c hc)
        (fun i hi => by simpa only [(Finset.mem_filter.mp hi).2] using mass i (hT hi))
        (fun t ht => test t (ht.trans hT))
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_power_of_card_blocks s types key maps (by linarith)) K.le
  by_cases hzero : s.card=0
  · rw [hzero, Nat.cast_zero]; positivity
  have X : (0:ℝ)<s.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hpow : (s.card:ℝ)^(2*(1-p)) ≤ 2*blockK p*d := by
    apply (mul_le_mul_right (Real.rpow_pos_of_pos X (2*p))).mp
    rw [←Real.rpow_add X,show 2*(1-p)+2*p=2 by ring,Real.rpow_two]
    have aux := (div_le_iff₀ (show 0<2*(d:ℝ) by positivity)).mp (show (s.card:ℝ)^2/(2*d) ≤ _ by convert bound using 1; ring)
    linarith [show blockK p*(s.card:ℝ)^(2*p)*(2*d) = 2*blockK p*d*(s.card:ℝ)^(2*p) by ring]
  have E : 0 < 2*(1-p) := by linarith
  have A := Real.rpow_le_rpow (Real.rpow_nonneg X.le _) hpow (show 0 ≤ 1/(2*(1-p)) by positivity)
  rwa [←Real.rpow_mul X.le,mul_one_div_cancel E.ne',Real.rpow_one] at A
end GS
