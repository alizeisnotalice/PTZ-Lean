import Gilbert.CountingSum
noncomputable section
namespace GS.Levels
theorem entropy_receiver {p γ x Y K : ℝ} (pp : 0<p) (pg : p<γ) (g1 : γ<1) (xp : 0<x)
    (yp : 0<Y) (kp : 0<K) (n : ℕ) (s : ℝ→ℝ) (hs : ∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)
    (budget : ∀ r∈ladder n x,r*s r≤Y) :
    ((ladder n x).map (fun r => r^p*(s r*Real.sqrt (1+Real.log (K/s r))))).sum ≤
    Real.sqrt (1+1/(2*(1-γ)))*Y^p*K^(1-p)*
      (1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(γ-p))) := by
  classical
  let α := 1-γ
  let θ := γ-p
  let c := Real.sqrt (1+1/(2*α))
  let Z := Y/K
  have ap : 0<α := sub_pos.mpr g1
  have tp : 0<θ := sub_pos.mpr pg
  have cp : 0≤c := Real.sqrt_nonneg _
  have gp : 0<γ := pp.trans pg
  have Zp : 0<Z := div_pos yp kp
  let f := fun r : ℝ => if r≤Z then r^p else 0
  let g := fun r : ℝ => if Z<r then r^(-θ) else 0
  let C := K^α * Y^γ
  have CP : 0≤C := mul_nonneg (Real.rpow_nonneg kp.le _) (Real.rpow_nonneg yp.le _)
  have point (r : ℝ) (hr : r∈ladder n x) :
      r^p*(s r*Real.sqrt (1+Real.log (K/s r))) ≤ c*(K*f r) + c*(C*g r) := by
    have rp := positive_levels _ (ladder_admissible n x xp).1 r hr
    have t0 := (hs r hr).1
    have P := mul_le_mul_of_nonneg_left (entropy_receiver_point gp g1 kp t0 (hs r hr).2) (Real.rpow_nonneg rp.le p)
    apply P.trans
    change r^p*(c*K^α*s r^γ) ≤ _
    by_cases sm : r≤Z
    · dsimp only [f,g]; rw [if_pos sm,if_neg (not_lt.mpr sm),mul_zero,mul_zero,add_zero]
      have Q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t0 (hs r hr).2 gp.le) (mul_nonneg (Real.rpow_nonneg rp.le p) (mul_nonneg cp (Real.rpow_nonneg kp.le α)))
      have identity : K^α*K^γ=K := by rw [←Real.rpow_add kp,show α+γ=1 by dsimp only [α]; ring,Real.rpow_one]
      calc
        _ ≤ r^p*(c*K^α*K^γ) := by convert Q using 1 <;> ring
        _ = _ := by rw [mul_assoc c,identity]; ring
    · dsimp only [f,g]; rw [if_neg sm,if_pos (lt_of_not_ge sm),mul_zero,mul_zero,zero_add]
      have sr : s r≤Y/r := (le_div_iff₀ rp).mpr (by simpa only [mul_comm] using budget r hr)
      have Q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t0 sr gp.le) (mul_nonneg (Real.rpow_nonneg rp.le p) (mul_nonneg cp (Real.rpow_nonneg kp.le α)))
      have id : r^(-θ)=r^p/r^γ := by rw [show -θ=p-γ by dsimp only [θ]; ring,Real.rpow_sub rp]
      rw [Real.div_rpow yp.le rp.le] at Q
      rw [id]; dsimp only [C]; convert Q using 1 <;> ring
  apply (sum_cmp _ _ _ point).trans
  rw [List.sum_map_add,sum_scal,sum_scal,sum_scal,sum_scal]
  have small := dyadic_small pp n x Z xp Zp
  have big := dyadic_large tp n x Z xp Zp
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small kp.le) cp
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left big CP) cp
  apply (add_le_add a b).trans
  let U := Y^p*K^(1-p)
  have kz : K*Z^p=U := by
    dsimp only [Z,U]; rw [Real.div_rpow yp.le kp.le,Real.rpow_sub kp,Real.rpow_one]; ring
  have cz : C*Z^(-θ)=U := by
    have id : Y^γ*Y^(-θ)=Y^p := by rw [←Real.rpow_add yp,show γ+ -θ=p by dsimp only [θ];ring]
    have id' : K^α*K^θ=K^(1-p) := by rw [←Real.rpow_add kp,show α+θ=1-p by dsimp only [α,θ];ring]
    dsimp only [C,Z,U]
    rw [Real.div_rpow yp.le kp.le,Real.rpow_neg kp.le,div_inv_eq_mul,←id,←id']; ring
  change c*(K*(Z^p/_))+c*(C*(Z^(-θ)/_)) ≤ c*Y^p*K^(1-p)*_
  rw [←mul_div_assoc K (Z^p),←mul_div_assoc C (Z^(-θ)),kz,cz]
  dsimp only [U,θ,c,α]; exact le_of_eq (by ring)

/-- Both pieces of Lemma 3.2 with explicit constants and *all* sizes and
dimensions, as opposed to an asymptotic choice of s₀,b. -/
theorem transverse_receiver {p γ x Y K q s₀ C : ℝ} (hp:1/2<p) (pg:p<γ) (g1:γ<1)
    (xp:0<x) (yp:0<Y) (kp:0<K) (qp:0<q) (sp:0<s₀) (C0:0≤C)
    (n:ℕ) (s Z:ℝ→ℝ) (range : ∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)
    (large : ∀ r∈ladder n x,s r=0 ∨ s₀≤s r) (budget : ∀ r∈ladder n x,r*s r≤Y)
    (signed : ∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) :
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤
      C*Y^p*(s₀^(-(p-1/2))/(1-(1/2:ℝ)^(p-1/2))+
      (K^(1-p)/Real.sqrt q)*Real.sqrt (1+1/(2*(1-γ)))*(1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(γ-p)))) := by
  classical
  let f := fun r : ℝ => r^p*Real.sqrt (s r)
  let g := fun r : ℝ => r^p*(s r*Real.sqrt (1+Real.log (K/s r)))
  have pt (r : ℝ) (hr : r∈ladder n x) : r^p*Z r ≤ C*f r+(C/Real.sqrt q)*g r := by
    apply (mul_le_mul_of_nonneg_left (signed _ hr) (Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ hr).le p)).trans
    dsimp only [f,g]; exact le_of_eq (by ring)
  apply (sum_cmp _ _ _ pt).trans; rw [List.sum_map_add,sum_scal,sum_scal]
  have sq := sqrt_receiver hp xp yp sp n s large budget
  have ent := entropy_receiver (by linarith : 0<p) pg g1 xp yp kp n s range budget
  have bound := add_le_add (mul_le_mul_of_nonneg_left sq C0) (mul_le_mul_of_nonneg_left ent (div_nonneg C0 (Real.sqrt_nonneg q)))
  apply bound.trans; exact le_of_eq (by ring)
end GS.Levels
