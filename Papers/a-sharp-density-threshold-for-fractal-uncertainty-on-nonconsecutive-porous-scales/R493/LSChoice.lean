import R493.LSLocal
namespace R493.LS
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

def extrapK (γ:ℝ) := 32*Real.exp 2/γ

def expC (γ:ℝ) : ℝ := 8/γ + 2*extrapK γ*(8*extrapK γ*Real.exp 1+6)

def chosenOrder (γ x:ℝ) : ℕ := ⌈8*extrapK γ*Real.exp 1*(1+x)⌉₊+4

theorem extrapK_ge_one {γ:ℝ} (hγ:0 < γ) (hγ':γ ≤ 1) : 1 ≤ extrapK γ := by
  unfold extrapK
  apply (le_div_iff₀ hγ).mpr
  have h := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)
  linarith

theorem interp_bound {γ:ℝ} (hγ:0 < γ) (hγ':γ ≤ 1) (n:ℕ) :
    interpolantFactor γ n+1 ≤ (extrapK γ)^(n+1) := by
  let m : ℝ := (n:ℝ)+1
  let L : ℝ := 16/γ
  let K : ℝ := L*Real.exp 2
  have hm : 1 ≤ m := by dsimp[m]; linarith [show (0:ℝ)≤n from Nat.cast_nonneg _]
  have hL : 1 ≤ L := by dsimp[L]; apply (le_div_iff₀ hγ).mpr; linarith
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hL (Real.one_le_exp (by norm_num))
  have hA : interpolantFactor γ n ≤ K^(n+1) := by
    unfold interpolantFactor
    change m*(16*m/γ)^n/n.factorial ≤ _
    rw [show 16*m/γ=L*m by dsimp[L]; ring,mul_pow]
    have H := Real.pow_div_factorial_le_exp m (by positivity) n
    have Hm : m ≤ Real.exp m := le_trans (by linarith : m ≤ m+1) (Real.add_one_le_exp m)
    have hstep := mul_le_mul Hm H (by positivity) (Real.exp_pos _).le
    calc
      _ = L^n*(m*(m^n/n.factorial)) := by ring
      _ ≤ L^n*(Real.exp m * Real.exp m) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = L^n*(Real.exp 2)^(n+1) := by
        rw [←Real.exp_add,←Real.exp_nat_mul]; congr 1; dsimp[m]; push_cast; ring
      _ ≤ K^(n+1) := by
        dsimp[K]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (Nat.le_succ n)) (by positivity)
  have hpow : 1 ≤ K^(n+1) := one_le_pow₀ hK
  have hK2 : extrapK γ=2*K := by dsimp[extrapK,K,L]; ring
  rw [hK2,mul_pow]
  have htwo : (2:ℝ) ≤ 2^(n+1) := le_trans (by norm_num : (2:ℝ) ≤ 2^1)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ 2*K^(n+1) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)

theorem power_factorial_small {z:ℝ} (hz:0 ≤ z) (n:ℕ) (hn:0 < n)
    (h : 8*Real.exp 1*z ≤ (n:ℝ)) : z^n/(n.factorial:ℝ) ≤ (1/8:ℝ)^n := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hE := Real.pow_div_factorial_le_exp (n:ℝ) hnp.le n
  have hrat : (z/(n:ℝ))*Real.exp 1 ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hnp]
    linarith [h]
  calc
    _ = (z/(n:ℝ))^n*((n:ℝ)^n/n.factorial) := by rw [div_pow]; field_simp
    _ ≤ (z/(n:ℝ))^n*Real.exp (n:ℝ) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = ((z/(n:ℝ))*Real.exp 1)^n := by rw [mul_pow,←Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hrat _

theorem order_bounds {γ x:ℝ} (hγ:0 < γ) (hx:0 ≤ x) :
    let n := chosenOrder γ x
    4 ≤ n ∧ 8*extrapK γ*Real.exp 1*(1+x) ≤ (n:ℝ) ∧
      ((n+1:ℕ):ℝ) ≤ (8*extrapK γ*Real.exp 1+6)*(1+x) := by
  dsimp only
  let T := 8*extrapK γ*Real.exp 1*(1+x)
  have hT : 0 ≤ T := by dsimp[T,extrapK]; positivity
  have h1 := Nat.le_ceil T
  have h2 := Nat.ceil_lt_add_one hT
  unfold chosenOrder
  change 4 ≤ ⌈T⌉₊+4 ∧ T ≤ (↑(⌈T⌉₊+4):ℝ) ∧
      (↑(⌈T⌉₊+4+1):ℝ) ≤ (8*extrapK γ*Real.exp 1+6)*(1+x)
  refine ⟨Nat.le_add_left 4 _,?_,?_⟩
  · push_cast; linarith
  push_cast
  dsimp [T] at h2
  linarith

/-- The literal error coefficient in the one-cell theorem, multiplied by
the two global Bernstein budgets, is at most one half. -/
theorem absorption {γ x:ℝ} (hγ:0 < γ) (hγ':γ ≤ 1) (hx:0 ≤ x) :
    let n := chosenOrder γ x
    4*(interpolantFactor γ n+1)^2*(x^(n+1)/(n.factorial:ℝ))^2*(1+x^2) ≤ 1/2 := by
  dsimp only
  let n := chosenOrder γ x
  let K := extrapK γ
  let z := K*x
  let m := n+1
  have hK : 1 ≤ K := extrapK_ge_one hγ hγ'
  have hA0 : 0 ≤ interpolantFactor γ n := by unfold interpolantFactor; positivity
  have hA := interp_bound hγ hγ' n
  obtain ⟨hn,hlo,hhi⟩ := order_bounds hγ hx
  have hn1 : 0 < n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hex : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hKp : 0 ≤ K := by linarith
  have hz : 0 ≤ z := by dsimp[z]; positivity
  have hzz : 8*Real.exp 1*z ≤ (n:ℝ) := by
    change 8*K*Real.exp 1*(1+x) ≤ (n:ℝ) at hlo
    dsimp[z]; nlinarith only [hlo, mul_nonneg (show 0 ≤ (8:ℝ)*Real.exp 1 by positivity) hKp]
  have hzN : z ≤ (n:ℝ) := by nlinarith only [hzz,mul_nonneg (show 0 ≤ 8*Real.exp 1-1 by linarith) hz]
  have hxN : 1+x ≤ (n:ℝ) := by
    change 8*K*Real.exp 1*(1+x) ≤ (n:ℝ) at hlo
    have hh : 1 ≤ 8*K*Real.exp 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hex)]
    nlinarith only [hlo,mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ 1+x)]
  have hfactor := power_factorial_small hz n hn1 hzz
  have hNpow : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (n.lt_two_pow_self).le
  have hterm : K^m*x^m/(n.factorial:ℝ)*(1+x) ≤ (1/2:ℝ)^n := by
    have hpos : 0 ≤ z^n/(n.factorial:ℝ) := by positivity
    calc
      _ = z*(1+x)*(z^n/(n.factorial:ℝ)) := by dsimp[m,z]; rw [pow_succ,pow_succ,mul_pow]; ring
      _ ≤ ((n:ℝ)*(n:ℝ))*((1/8:ℝ)^n) :=
        mul_le_mul (mul_le_mul hzN hxN (by positivity) (by positivity)) hfactor hpos (by positivity)
      _ ≤ (2^n*2^n)*((1/8:ℝ)^n) := mul_le_mul_of_nonneg_right
        (mul_le_mul hNpow hNpow (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [←mul_pow,←mul_pow]; norm_num
  have hE : 0 ≤ K^m*x^m/(n.factorial:ℝ) := by positivity
  have hA' : 0 ≤ interpolantFactor γ n+1 := by linarith
  have h1 : (interpolantFactor γ n+1)^2 ≤ (K^m)^2 := pow_le_pow_left₀ hA' hA _
  have h2 : 1+x^2 ≤ (1+x)^2 := by nlinarith
  calc
    _ ≤ 4*(K^m)^2*(x^m/(n.factorial:ℝ))^2*(1+x)^2 := by dsimp[m]; gcongr
    _ = 4*(K^m*x^m/(n.factorial:ℝ)*(1+x))^2 := by ring
    _ ≤ 4*((1/2:ℝ)^n)^2 := by gcongr
    _ ≤ 1/2 := by
      have hp : (1/2:ℝ)^n ≤ (1/2:ℝ)^4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hs := pow_le_pow_left₀ (show 0 ≤ (1/2:ℝ)^n by positivity) hp 2
      norm_num at hs
      linarith

theorem exp_cost {γ x:ℝ} (hγ:0 < γ) (hγ':γ ≤ 1) (hx:0 ≤ x) :
    8*(interpolantFactor γ (chosenOrder γ x))^2/γ ≤ Real.exp (expC γ*(1+x)) := by
  let K := extrapK γ
  let n := chosenOrder γ x
  have hAn : 0 ≤ interpolantFactor γ n := by unfold interpolantFactor; positivity
  have hA : interpolantFactor γ n+1 ≤ K^(n+1) := interp_bound hγ hγ' _
  have hK : 1 ≤ K := extrapK_ge_one hγ hγ'
  have hKe : K ≤ Real.exp K := le_trans (by linarith : K ≤ K+1) (Real.add_one_le_exp K)
  have hN := (order_bounds hγ hx).2.2
  change (↑(n+1):ℝ) ≤ (8*K*Real.exp 1+6)*(1+x) at hN
  have h1 : interpolantFactor γ n ≤ Real.exp (((n+1:ℕ):ℝ)*K) := calc
    _ ≤ K^(n+1) := by linarith
    _ ≤ (Real.exp K)^(n+1) := pow_le_pow_left₀ (by linarith) hKe _
    _ = _ := (Real.exp_nat_mul K _).symm
  have h2 : 8/γ ≤ Real.exp (8/γ) := le_trans (by linarith : 8/γ ≤ 8/γ+1) (Real.add_one_le_exp _)
  change 8*(interpolantFactor γ n)^2/γ ≤ _
  calc
    _ = 8/γ*(interpolantFactor γ n)^2 := by ring
    _ ≤ Real.exp (8/γ)*(Real.exp (((n+1:ℕ):ℝ)*K))^2 := by gcongr
    _ = Real.exp (8/γ+2*((n+1:ℕ):ℝ)*K) := by
      rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; norm_num; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp [expC]
      change 8/γ+2*(↑(n+1):ℝ)*K ≤ (8/γ+2*K*(8*K*Real.exp 1+6))*(1+x)
      have h := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2*K)
      nlinarith only [h,mul_nonneg (show 0 ≤ 8/γ by positivity) hx]
end
end R493.LS
