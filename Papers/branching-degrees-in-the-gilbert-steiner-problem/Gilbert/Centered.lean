import Gilbert.EqualReduction
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι : Type*}

/-- Deterministic part of the equal-mass cap argument: omit one direction and
use the supporting tangent of x^p at n. The use of free-star balance is essential. -/
theorem single_omission (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1)
    (bal : (∑ j ∈ s,e j)=(s.card:ℝ)^p • u)
    (test : ∀ t⊆s, ‖∑ j ∈ t,e j‖ ≤ (t.card:ℝ)^p) {i : ι} (hi : i∈s) :
    p*(s.card:ℝ)^(p-1) ≤ ⟪u,e i⟫ := by
  classical
  have hn : 1≤s.card := Finset.one_le_card.mpr ⟨i,hi⟩
  have T := test (s.erase i) (Finset.erase_subset _ _)
  have eq : (∑ j ∈ s.erase i,e j)=(s.card:ℝ)^p • u-e i := by
    rw [←bal]; exact eq_sub_of_add_eq' (Finset.add_sum_erase s e hi)
  rw [eq,Finset.card_erase_of_mem hi,Nat.cast_sub hn,Nat.cast_one] at T
  have h := (real_inner_le_norm u ((s.card:ℝ)^p • u-e i)).trans_eq (show ‖u‖*‖(s.card:ℝ)^p • u-e i‖ = _ by rw [unit,one_mul])
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at h
  linarith [pow_increment (by exact_mod_cast hn : (1:ℝ)≤s.card) hp hp']

/-- Each centered vector and their total quadratic energy, prior to averaging
over cap directions. -/
theorem centered_geometry (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1) (spos : 0<s.card) (units : ∀ i∈s,‖e i‖=1)
    (bal : (∑ j ∈ s,e j)=(s.card:ℝ)^p • u)
    (test : ∀ t⊆s, ‖∑ j ∈ t,e j‖ ≤ (t.card:ℝ)^p) :
    let b := (s.card:ℝ)^(p-1)
    let z := fun i => e i - b • u
    (∑ i ∈ s,z i)=0 ∧ (∑ i ∈ s,‖z i‖^2)=(s.card:ℝ)*(1-b^2) ∧
    ∀ i ∈ s, ‖z i‖^2 ≤ 1-b^2+2*(1-p)*b^2 := by
  classical
  let b := (s.card:ℝ)^(p-1)
  have hsp : (0:ℝ)<s.card := by exact_mod_cast spos
  have bpos := Real.rpow_pos_of_pos hsp (p-1)
  have nb : (s.card:ℝ)*b=(s.card:ℝ)^p := by
    dsimp only [b]; rw [Real.rpow_sub_one hsp.ne']; field_simp
  have bunit : ‖b • u‖=b := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos bpos,unit,mul_one]
  have norm2 (i : ι) (hi : i∈s) : ‖e i - b • u‖^2 = (1+b^2)-2*b*⟪u,e i⟫ := by
    rw [norm_sub_sq_real,units i hi,one_pow,bunit,real_inner_smul_right,real_inner_comm (e i)]; ring
  constructor
  · change (∑ i ∈ s,(e i-b • u))=0
    rw [Finset.sum_sub_distrib,bal,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,nb,sub_self]
  constructor
  · change (∑ i ∈ s,‖e i-b • u‖^2) = (s.card:ℝ)*(1-b^2)
    rw [Finset.sum_congr rfl norm2,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      ←Finset.mul_sum,←inner_sum,bal,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,←nb]
    ring
  · intro i hi; change ‖e i-b • u‖^2 ≤ _
    rw [norm2 i hi]
    have h := single_omission s e u unit hp hp' bal test hi
    change p*b ≤ _ at h
    change _ ≤ 1-b^2+2*(1-p)*b^2
    nlinarith [mul_le_mul_of_nonneg_left h bpos.le]
end GS
