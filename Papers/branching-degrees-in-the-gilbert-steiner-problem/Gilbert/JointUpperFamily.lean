import Gilbert.BalancedCut
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000

structure Family (d:ℕ) (ι:Type*) where
  s : Finset ι
  e : ι→Space d
  u : Space d
  p : ℝ
  pp : 1/2 < p
  p1 : p < 1
  card2 : 2 ≤ s.card
  unit : ‖u‖=1
  units : ∀ i∈s,‖e i‖=1
  balance : ∑ i∈s,e i = (s.card:ℝ)^p • u
  subsetTest : ∀ I ⊆ s, ‖∑ i∈I,e i‖ ≤ (I.card:ℝ)^p

namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def N : ℝ := F.s.card
def a : ℝ := 1-F.p
def b : ℝ := F.N^(F.p-1)
def z (i:ι) : Space d := F.e i-F.b • F.u
def L : ℝ := (∑ i∈F.s,‖F.z i‖)/F.N
def U : ℝ := F.N^(2*F.a)-1
def C : ℝ := 1-F.b^2+2*F.a*F.b^2
lemma N_ge_two : 2 ≤ F.N := by unfold N; exact_mod_cast F.card2
lemma N_pos : 0 < F.N := by linarith [F.N_ge_two]
lemma a_pos : 0 < F.a := sub_pos.mpr F.p1
lemma a_half : F.a < 1/2 := by dsimp[a]; linarith [F.pp]
lemma b_pos : 0 < F.b := Real.rpow_pos_of_pos F.N_pos _
lemma b_lt_one : F.b < 1 := by
  unfold b
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [F.N_ge_two]) (by linarith [F.p1])
lemma N_b : F.N*F.b=F.N^F.p := by
  rw [b,Real.rpow_sub_one F.N_pos.ne']; field_simp [F.N_pos.ne']
lemma geom : (∑ i∈F.s,F.z i)=0 ∧ (∑ i∈F.s,‖F.z i‖^2)=F.N*(1-F.b^2) ∧
    ∀ i∈F.s,‖F.z i‖^2≤F.C := by
  have H := centered_geometry F.s F.e F.u F.unit (by linarith [F.pp] : 0<F.p)
    F.p1.le (by have := F.card2; omega : 0<F.s.card) F.units F.balance F.subsetTest
  exact H
lemma z_ne_zero {i:ι} (hi:i∈F.s) : F.z i≠0 := by
  intro hz
  have he : F.e i=F.b • F.u := sub_eq_zero.mp hz
  have hm := F.units i hi
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos F.b_pos,F.unit,mul_one] at hm
  linarith [F.b_lt_one]
lemma z_norm_le_two {i:ι} (hi:i∈F.s) : ‖F.z i‖≤2 := by
  have H := norm_sub_le (F.e i) (F.b • F.u)
  rw [F.units i hi,norm_smul,Real.norm_eq_abs,abs_of_pos F.b_pos,F.unit,mul_one] at H
  change ‖F.z i‖ ≤ 1+F.b at H
  linarith [F.b_lt_one]
lemma C_pos : 0<F.C := by
  dsimp[C]
  have H : F.b^2<1 := by nlinarith [F.b_pos,F.b_lt_one]
  nlinarith [mul_pos (show 0<2*F.a by linarith [F.a_pos]) (sq_pos_of_pos F.b_pos)]
lemma L_nonneg : 0≤F.L := div_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _) F.N_pos.le
lemma L_lower : (1-F.b^2)/Real.sqrt F.C ≤ F.L := by
  have hc : 0<Real.sqrt F.C := Real.sqrt_pos.mpr F.C_pos
  have H : ∀ i∈F.s, ‖F.z i‖^2≤Real.sqrt F.C*‖F.z i‖ := by
    intro i hi
    have H1 := F.geom.2.2 i hi
    have H2 : ‖F.z i‖≤Real.sqrt F.C := (sq_le_sq₀ (norm_nonneg _) hc.le).mp (by
      rw [Real.sq_sqrt F.C_pos.le]; exact H1)
    simpa [sq] using mul_le_mul_of_nonneg_right H2 (norm_nonneg _)
  have Hsum := Finset.sum_le_sum H
  rw [F.geom.2.1,←Finset.mul_sum] at Hsum
  unfold L
  apply (div_le_div_iff₀ hc F.N_pos).mpr
  simpa [mul_comm] using Hsum
lemma U_nonneg : 0≤F.U := by
  dsimp[U]
  have H := Real.one_le_rpow (by linarith [F.N_ge_two] : 1≤F.N) (by linarith [F.a_pos] : 0≤2*F.a)
  linarith
lemma bU : F.b^2*(F.U+1)=1 := by
  rw [U,sub_add_cancel,b,←Real.rpow_natCast,←Real.rpow_mul F.N_pos.le,←Real.rpow_add F.N_pos]
  rw [show (F.p-1)*((2:ℕ):ℝ)+2*F.a=0 by dsimp[a]; norm_num; ring,Real.rpow_zero]
lemma C_formula : F.C=F.b^2*(F.U+2*F.a) := by
  dsimp[C]; nlinarith [F.bU]

def cutFrac (I:Finset ι) : ℝ := (I.card:ℝ)/F.N
def cutVec (I:Finset ι) : Space d := F.N⁻¹ • ∑ i∈I,F.z i
def quota (I:Finset ι) : ℝ := ‖F.cutVec I‖^2/F.cutFrac I

lemma cutFrac_nonneg (I:Finset ι) : 0≤F.cutFrac I := div_nonneg (Nat.cast_nonneg _) F.N_pos.le
lemma cutFrac_le_one {I:Finset ι} (hI:I⊆F.s) : F.cutFrac I≤1 :=
  (div_le_one F.N_pos).mpr (by unfold N; exact_mod_cast Finset.card_le_card hI)
lemma cutVec_le {I:Finset ι} (hI:I⊆F.s) : ‖F.cutVec I‖≤2*F.cutFrac I := by
  rw [cutVec,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.N_pos)]
  have H := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>F.z_norm_le_two (hI hi))
  rw [Finset.sum_const,nsmul_eq_mul] at H
  have h := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr F.N_pos.le)
  dsimp[cutFrac]; rw [div_eq_inv_mul]; nlinarith only [h]
lemma quota_bound {I:Finset ι} (hI:I⊆F.s) :
    0≤F.quota I ∧ F.quota I≤4 := by
  constructor
  · exact div_nonneg (sq_nonneg _) (F.cutFrac_nonneg _)
  · by_cases h : F.cutFrac I=0
    · simp [quota,h]
    · have hp : 0<F.cutFrac I := lt_of_le_of_ne (F.cutFrac_nonneg I) (Ne.symm h)
      have H := pow_le_pow_left₀ (norm_nonneg _) (F.cutVec_le hI) 2
      apply (div_le_iff₀ hp).mpr
      have hx := F.cutFrac_le_one hI
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]

/-- Actual normalized cut inequality with the linear term deliberately
retained. It is valid also for empty cuts, using zero division. -/
theorem cut_inequality {I:Finset ι} (hI:I⊆F.s) :
    2*F.b*inner ℝ F.u (F.cutVec I)+F.quota I ≤
      F.b^2*((F.cutFrac I)^(2*F.p-1)-F.cutFrac I) := by
  classical
  let x := F.cutFrac I
  let Z := F.cutVec I
  have hqpos : 0<2*F.p-1 := by linarith [F.pp]
  by_cases h : I.Nonempty
  · have hx : 0<x := div_pos (by exact_mod_cast Finset.card_pos.mpr h) F.N_pos
    have hnorm : ‖(F.b*x) • F.u+Z‖≤F.b*x^F.p := by
      have he : (F.b*x) • F.u+Z=F.N⁻¹ • ∑ i∈I,F.e i := by
        dsimp only [Z,cutVec,z,x,cutFrac]
        rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_sub,
          smul_smul,smul_smul]
        module
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.N_pos)]
      apply (mul_le_mul_of_nonneg_left (F.subsetTest I hI) (inv_nonneg.mpr F.N_pos.le)).trans_eq
      unfold b x cutFrac
      rw [Real.div_rpow (Nat.cast_nonneg _) F.N_pos.le,Real.rpow_sub_one F.N_pos.ne']
      field_simp [F.N_pos.ne', (Real.rpow_pos_of_pos F.N_pos F.p).ne']; ring
    have sqH := mul_self_le_mul_self (norm_nonneg _) hnorm
    rw [←sq,←sq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos F.b_pos hx),
      F.unit,mul_one,real_inner_smul_left] at sqH
    have ep : x^(2*F.p-1)*x=(x^F.p)^2 := by
      rw [Real.rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne',←Real.rpow_natCast,←Real.rpow_mul hx.le]
      norm_num; congr 1; ring
    change 2*F.b*inner ℝ F.u Z+‖Z‖^2/x≤F.b^2*(x^(2*F.p-1)-x)
    apply (mul_le_mul_right hx).mp
    rw [add_mul,div_mul_cancel₀ _ hx.ne']
    nlinarith [show F.b^2*(x^(2*F.p-1)-x)*x=F.b^2*((x^F.p)^2-x^2) by rw [mul_assoc,sub_mul,ep];ring]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he,cutFrac,cutVec,quota,Real.zero_rpow hqpos.ne']
end Family
end GS.JointUpper
