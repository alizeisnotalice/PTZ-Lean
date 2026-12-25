import Gilbert.LatitudeRealization
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
theorem gram_upper {α : Type*} {q:ℕ} (I:Finset α) (Z:α→Space q) (μ:ℝ)
    (unit:∀ i∈I,‖Z i‖=1) (off:∀ i∈I,∀ j∈I,i≠j→⟪Z i,Z j⟫≤μ) :
    ‖∑ i∈I,Z i‖^2 ≤ (I.card:ℝ)+μ*(I.card:ℝ)*((I.card:ℝ)-1) := by
  classical
  rw [←gram_linear_sum]
  have row (i:α) (hi:i∈I) : (∑ j∈I,⟪Z i,Z j⟫) ≤ 1+((I.card:ℝ)-1)*μ := by
    rw [←Finset.add_sum_erase I _ hi,real_inner_self_eq_norm_sq,unit i hi,one_pow]
    apply add_le_add_left
    calc
      _ ≤ ∑ _ ∈ I.erase i,μ := Finset.sum_le_sum (fun j hj =>
        off _ hi _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm)
      _ = _ := by simp [Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩),nsmul_eq_mul]
  apply (Finset.sum_le_sum row).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem small_nontrivial {t p μ b S:ℝ} (hp:1/2<p) (t2:2≤t) (tS:t≤S)
    (μ0:0≤μ) (size : (μ+b^2)*S ≤ 2^(2*p-1)-1) :
    t^2*b^2+(1-b^2)*(t+μ*t*(t-1)) ≤ t^(2*p) := by
  have tp:0<t := by linarith
  have side : 0 ≤ t + μ*t*(t-1) := by 
    have h := mul_nonneg (mul_nonneg μ0 tp.le) (by linarith : 0≤t-1)
    linarith
  have spill := mul_nonneg (sq_nonneg b) side
  have c0 := add_nonneg μ0 (sq_nonneg b)
  have cf := mul_le_mul_of_nonneg_left tS c0
  have total := mul_le_mul_of_nonneg_left (cf.trans size) tp.le
  have power := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) t2 (by linarith : 0≤2*p-1)
  have T := mul_le_mul_of_nonneg_right power tp.le
  have eq : t^(2*p)=t^(2*p-1)*t :=
    (congrArg (fun a:ℝ => t^a) (show 2*p=(2*p-1)+1 by ring)).trans (Real.rpow_add_one' tp.le (by linarith))
  rw [eq]; nlinarith only [spill,total,T,mul_nonneg μ0 tp.le]

theorem near_full {t n r p S:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n)
    (half:n-t≤t) (rr:r=n-t) (rS:r≤S) (hS:S≤(1-p)*t^(2*p-1)) :
    r^2 ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  subst r
  have n0 := t0.trans_le tn
  have qt : (1/2:ℝ)≤t/n := (le_div_iff₀ n0).mpr (by linarith)
  have P := mul_le_mul_of_nonneg_right (rS.trans hS) (sub_nonneg.mpr tn)
  apply _root_.le_trans _ (budget_major hp hp' t0 tn)
  have F := mul_le_mul_of_nonneg_left qt (mul_nonneg (mul_nonneg (by linarith : 0≤2*(1-p)) (Real.rpow_nonneg t0.le (2*p-1))) (sub_nonneg.mpr tn))
  have eq : t^(2*p)=t^(2*p-1)*t :=
    (congrArg (fun a:ℝ => t^a) (show 2*p=(2*p-1)+1 by ring)).trans (Real.rpow_add_one' t0.le (by linarith))
  rw [eq]
  calc
    (n-t)^2 ≤ (1-p)*t^(2*p-1)*(n-t) := by nlinarith only [P]
    _ ≤ _ := by convert F using 1 <;> ring
end GS.EqualLadder
