import Gilbert.SparseFrame
noncomputable section
open scoped BigOperators
namespace GS.Signs
theorem log_tail (u : ℝ) (hu:8≤u) : u/2≤u-1-Real.log u := by
  have pos : 0<u/4 := by linarith
  have four : (Real.log 4)≤2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; linarith
  have H := Real.log_le_sub_one_of_pos pos
  rw [Real.log_div (by linarith) (by norm_num)] at H
  linarith

def sizeEntropy (k s : ℕ) : ℝ := (s:ℝ)*(1+Real.log (2*k/s))
def largeCut (k q s : ℕ) : ℝ := 8*(1+sizeEntropy k s/q)

theorem entropy_nonneg {k s : ℕ} (hs : s∈Finset.Icc 1 k) : 0 ≤ sizeEntropy k s := by
  have a : (0:ℝ)<s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
  have b : (s:ℝ)≤k := by exact_mod_cast (Finset.mem_Icc.mp hs).2
  have c := Real.log_nonneg ((one_le_div a).mpr (by linarith : (s:ℝ)≤2*k))
  dsimp [sizeEntropy]; positivity

theorem largeCut_budget (k q : ℕ) (hq : 0<q) (s : ℕ) (hs : s∈Finset.Icc 1 k) :
    ((k.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(largeCut k q s-1-Real.log (largeCut k q s))/2) ≤
      Real.exp (-2*(q:ℝ)) := by
  let L := sizeEntropy k s
  let u := largeCut k q s
  have en : 0≤L := entropy_nonneg hs
  have pos : (0:ℝ)<q := by exact_mod_cast hq
  have hu : 8≤u := by
    change 8≤8*(1+L/q)
    linarith [div_nonneg en pos.le]
  have h := mul_le_mul_of_nonneg_left (log_tail u hu) pos.le
  have mul : (q:ℝ)*u=8*q+8*L := by dsimp only [u,largeCut,L]; field_simp; ring
  have sn : 0<s := (Finset.mem_Icc.mp hs).1
  have kn : 0<k := sn.trans_le (Finset.mem_Icc.mp hs).2
  apply (mul_le_mul_of_nonneg_right (signed_choices_le k s sn kn) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
  change L + -(q:ℝ)*(u-1-Real.log u)/2 ≤ _
  linarith only [h,mul,en]

/-- A single q-dimensional frame satisfying the correct signed sparse sum threshold
simultaneously at all nonzero cardinalities; condition for existence is completely
explicit (k < exp(2q)) and independent of the tested support. -/
theorem all_sizes_frame (k q : ℕ) (hq : 0<q) (hkq : (k:ℝ)*Real.exp (-2*(q:ℝ))<1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧ ∀ w : Word k, w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*largeCut k q w.1.card := by
  apply sparse_frame k q hq (largeCut k q)
  · intro s hs
    have e := entropy_nonneg hs
    dsimp [largeCut]; linarith [div_nonneg e (Nat.cast_nonneg q : (0:ℝ)≤q)]
  · apply (Finset.sum_le_sum (largeCut_budget k q hq)).trans_lt
    simpa using hkq
end GS.Signs
