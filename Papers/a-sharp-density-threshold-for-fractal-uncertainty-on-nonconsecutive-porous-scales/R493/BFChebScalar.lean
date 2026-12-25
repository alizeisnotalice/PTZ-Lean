import Mathlib
open Polynomial
noncomputable section
namespace R493
set_option maxHeartbeats 1500000

def BFcheb (n:ℕ) (t:ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval t
@[simp] lemma BFcheb_zero (t:ℝ) : BFcheb 0 t=1 := by simp [BFcheb]
@[simp] lemma BFcheb_one (t:ℝ) : BFcheb 1 t=t := by simp [BFcheb]
lemma BFcheb_rec (n:ℕ) (t:ℝ) :
    BFcheb (n+2) t=2*t*BFcheb (n+1) t-BFcheb n t := by
  simp [BFcheb,Polynomial.Chebyshev.T_add_two,Polynomial.eval_mul]
lemma BFcheb_unit (n:ℕ) {t:ℝ} (h0:-1≤t) (h1:t≤1) :
    |BFcheb n t|≤1 := by
  have He := Polynomial.Chebyshev.T_real_cos (n:=((n:ℕ):ℤ)) (θ:=Real.arccos t)
  rw [Real.cos_arccos h0 h1] at He
  rw [BFcheb,He]
  exact Real.abs_cos_le_one _

def BFbase (t:ℝ) := t+Real.sqrt (t^2-1)
lemma BFbase_ge_one {t:ℝ} (h:1≤t) : 1≤BFbase t := by
  unfold BFbase; linarith [Real.sqrt_nonneg (t^2-1)]
lemma BFbase_le_four {t:ℝ} (h:1≤t) (h2:t≤2) : BFbase t≤4 := by
  have hs : Real.sqrt (t^2-1)≤2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by nlinarith : 0≤t^2-1)]
    nlinarith
  dsimp[BFbase]; linarith
lemma BFbase_inv {t:ℝ} (ht:1≤t) : (BFbase t)⁻¹=t-Real.sqrt (t^2-1) := by
  have hp : 0<BFbase t := zero_lt_one.trans_le (BFbase_ge_one ht)
  apply inv_eq_of_mul_eq_one_left
  unfold BFbase
  rw [show (t-Real.sqrt (t^2-1))*(t+Real.sqrt (t^2-1))=
    t^2-(Real.sqrt (t^2-1))^2 by ring,
    Real.sq_sqrt (by nlinarith : 0≤t^2-1)]
  ring

theorem BFcheb_pos_form (n:ℕ) {t:ℝ} (ht:1≤t) :
    BFcheb n t=((BFbase t)^n+((BFbase t)⁻¹)^n)/2 := by
  have hb : 0<BFbase t := zero_lt_one.trans_le (BFbase_ge_one ht)
  let u := Real.log (BFbase t)
  have hcosh : Real.cosh u=t := by
    rw [Real.cosh_eq,Real.exp_neg]
    dsimp[u]; rw [Real.exp_log hb,BFbase_inv ht]
    unfold BFbase; ring
  have H := Polynomial.Chebyshev.T_real_cosh u (n:ℤ)
  rw [hcosh] at H
  rw [BFcheb,H,Real.cosh_eq]
  have he : Real.exp ((n:ℝ)*u)=(BFbase t)^n := by rw [Real.exp_nat_mul,show Real.exp u=BFbase t from Real.exp_log hb]
  have he' : Real.exp (-((n:ℝ)*u)) = ((BFbase t)⁻¹)^n := by rw [Real.exp_neg,he,inv_pow]
  push_cast at *
  rw [he,he']

theorem BFcheb_bound (n:ℕ) {t:ℝ} (ht:0≤t) (h2:t≤2) :
    |BFcheb n t|≤(4:ℝ)^n := by
  by_cases h:t≤1
  · exact (BFcheb_unit n (by linarith) h).trans (one_le_pow₀ (by norm_num))
  · have h1 := le_of_lt (lt_of_not_ge h)
    have hbase := BFbase_ge_one h1
    have hbpos : 0<BFbase t := by linarith
    have hb' : 0≤(BFbase t)⁻¹ := by positivity
    rw [BFcheb_pos_form n h1,abs_of_nonneg (by positivity)]
    have hA : BFbase t^n≤(4:ℝ)^n := pow_le_pow_left₀ hbpos.le (BFbase_le_four h1 h2) _
    have hB : ((BFbase t)⁻¹)^n≤(4:ℝ)^n := pow_le_pow_left₀ hb'
      ((inv_le_one₀ hbpos).mpr hbase |>.trans (by norm_num)) _
    linarith

theorem BFcheb_exp_gain (n:ℕ) {t α δ:ℝ} (hα:0<α) (hδ:0<δ)
    (ht:1+α*δ≤t) (h2:t≤2) :
    Real.exp ((Real.sqrt α/4)*(n:ℝ)*Real.sqrt δ)/2≤|BFcheb n t| := by
  have ht' : 1≤t := by linarith [mul_pos hα hδ]
  have hb := BFbase_ge_one ht'
  have hb4 := BFbase_le_four ht' h2
  have hbp : 0<BFbase t := by linarith
  have hs : Real.sqrt α*Real.sqrt δ≤BFbase t-1 := by
    rw [←Real.sqrt_mul hα.le]
    have H := Real.sqrt_le_sqrt (show α*δ≤t^2-1 by nlinarith [sq_nonneg (t-1)])
    dsimp[BFbase]; linarith
  have htlog : (BFbase t-1)/BFbase t≤Real.log (BFbase t) := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hbp)
    rw [Real.log_inv] at H
    rw [sub_div,div_self hbp.ne',one_div]
    linarith
  have hgain : Real.sqrt α*Real.sqrt δ/4≤Real.log (BFbase t) := by
    apply le_trans _ htlog
    exact div_le_div_of_nonneg_left (show 0≤Real.sqrt α*Real.sqrt δ by positivity) hbp hb4
      |>.trans (div_le_div_of_nonneg_right hs hbp.le)
  have harg := mul_le_mul_of_nonneg_right hgain (show 0≤(n:ℝ) by positivity)
  have hA : Real.exp ((Real.sqrt α/4)*(n:ℝ)*Real.sqrt δ)≤(BFbase t)^n := by
    rw [←show Real.exp ((n:ℝ)*Real.log (BFbase t))=(BFbase t)^n by rw [Real.exp_nat_mul,Real.exp_log hbp]]
    apply Real.exp_le_exp.mpr; nlinarith [harg]
  rw [BFcheb_pos_form n ht',abs_of_nonneg (by positivity)]
  linarith [show 0≤((BFbase t)⁻¹)^n by positivity]
end R493
