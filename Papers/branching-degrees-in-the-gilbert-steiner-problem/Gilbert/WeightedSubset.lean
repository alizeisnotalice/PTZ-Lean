import Gilbert.EqualFixedMatch
import Gilbert.SmallParameters
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
/-- Off-diagonal cost paid by coherence, with exact diagonal. -/
theorem gram_weighted {α : Type*} {d:ℕ} (I:Finset α) (v:α→Space d) (w:α→ℝ) (μ:ℝ)
    (μ0:0≤μ) (pos:∀ i∈I,0≤w i) (unit:∀ i∈I,‖v i‖≤1)
    (off:∀ i∈I,∀ j∈I,i≠j→⟪v i,v j⟫≤μ) :
    ‖∑ i∈I,w i • v i‖^2 ≤ (∑ i∈I,(w i)^2)+ μ*(∑ i∈I,w i)^2 := by
  classical
  rw [←gram_linear_sum]
  have pt (i : α) (hi:i∈I) (j:α) (hj:j∈I) :
      ⟪w i • v i,w j • v j⟫ ≤ (if i=j then (w i)^2 else 0)+μ*(w i*w j) := by
    rw [real_inner_smul_left,real_inner_smul_right]
    by_cases h:i=j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      have U := mul_self_le_mul_self (norm_nonneg _) (unit _ hi)
      have A := mul_le_mul_of_nonneg_left U (sq_nonneg (w i))
      nlinarith only [A,mul_nonneg μ0 (mul_self_nonneg (w i))]
    · rw [if_neg h,zero_add]
      have G:=mul_le_mul_of_nonneg_left (off i hi j hj h) (mul_nonneg (pos i hi) (pos j hj))
      linarith only [G]
  apply (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (pt i hi))).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_mul,Finset.mul_sum,sq]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro i hi;simp [hi]
  · apply Finset.sum_congr rfl;intro i hi
    apply Finset.sum_congr rfl;intro j hj; ring

/-- The induction step when one selected leaf dominates. Real w are physical
masses and the induction hypothesis is imposed only on the proper remainder. -/
theorem dominant_step {α : Type*} {d:ℕ} (J:Finset α) (v:α→Space d) (w:α→ℝ) {p m y μ L:ℝ}
    (hp:1/2<p) (hp':p<1) (m0:0 < m) (y0:0≤y) (μ0:0≤μ)
    (u:Space d) (unit:‖u‖=1) (weights:∀ i∈J,0≤w i)
    (coh:∀ i∈J,⟪u,v i⟫≤μ)
    (scale:∑ i∈J,(w i)^p ≤ m^p*L*y)
    (small:2*μ*L≤p/2) (tiny:y^(2*p)≤p*y/2)
    (proper:‖∑ i∈J,(w i)^p • v i‖≤(m*y)^p) :
    ‖m^p • u + ∑ i∈J,(w i)^p • v i‖ ≤ (m*(1+y))^p := by
  classical
  let V := ∑ i∈J,(w i)^p • v i
  let t := m^p
  have tp:0<t := Real.rpow_pos_of_pos m0 _
  have cross : ⟪u,V⟫≤μ*∑ i∈J,(w i)^p := by
    dsimp only [V]; rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    rw [real_inner_smul_right,mul_comm μ]
    exact mul_le_mul_of_nonneg_left (coh _ hi) (Real.rpow_nonneg (weights _ hi) _)
  have cg := mul_le_mul_of_nonneg_left (cross.trans (mul_le_mul_of_nonneg_left scale μ0)) (by positivity : 0≤2*t)
  have qy : ‖V‖^2≤t^2*y^(2*p) := by
    rw [Real.mul_rpow m0.le y0] at proper
    have h:=mul_self_le_mul_self (norm_nonneg _) proper
    have id : (y^p)^2=y^(2*p) := by rw [←Real.rpow_mul_natCast y0];congr 1;push_cast;ring
    rw [←id]; dsimp only [V,t]; nlinarith only [h]
  have square := norm_add_sq_real (t • u) V
  rw [real_inner_smul_left,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos tp] at square
  have b := one_add_mul_self_le_rpow_one_add (s:=y) (by linarith) (by linarith : 1≤2*p)
  have Q := mul_le_mul_of_nonneg_left tiny (sq_nonneg t)
  have Q' := mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg t) y0)
  have B := mul_le_mul_of_nonneg_left b (sq_nonneg t)
  rw [Real.mul_rpow m0.le (by linarith : 0≤1+y)]
  change ‖t • u+V‖≤t*(1+y)^p
  apply le_of_not_gt; intro bad
  have less := mul_self_lt_mul_self (mul_nonneg tp.le (Real.rpow_nonneg (by linarith : 0≤1+y) _)) bad
  have id : ((1+y)^p)^2=(1+y)^(2*p) := by
    rw [←Real.rpow_mul_natCast (by linarith : 0≤1+y)]; congr 1;push_cast;ring
  have nonneg := mul_nonneg (mul_nonneg (sq_nonneg t) y0) (by linarith : 0≤p)
  nlinarith only [less,id,qy,square,cg,Q,Q',B,nonneg]
end GS.Multiscale
