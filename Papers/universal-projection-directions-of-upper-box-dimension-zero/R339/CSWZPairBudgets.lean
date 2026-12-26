import R339.CSWZSmallDoublingRank
import R339.CSWZPackPlanePrune
import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma log_card_loss_of_mul {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {K:ℝ}(hK:0 < K)(H:(P.card:ℝ) ≤ K*Q.card):
    Real.log P.card-Real.log Q.card ≤ Real.log K := by
  have h := Real.log_le_log (by exact_mod_cast hP.card_pos : 0 < (P.card:ℝ)) H
  rw [Real.log_mul hK.ne' (by exact_mod_cast hQ.card_pos.ne')] at h
  linarith

lemma log_card_loss_of_pow {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {K n:ℕ}(hK:0 < K)(H:P.card ≤ K^n*Q.card):
    Real.log P.card-Real.log Q.card ≤ (n:ℝ)*Real.log K := by
  have hk:0 < (K:ℝ) := by exact_mod_cast hK
  have H':(P.card:ℝ) ≤ (K:ℝ)^n*Q.card := by exact_mod_cast H
  have T := log_card_loss_of_mul hP hQ (pow_pos hk n) H'
  rwa [Real.log_pow] at T

lemma log_card_ratio_le {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:dyScale j^η*P.card ≤ (Q.card:ℝ)):
    Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2 := by
  rw [dyScale_pow_exp] at H
  have hPp:0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) hPp) H
  rw [Real.log_mul (Real.exp_pos _).ne' hPp.ne',Real.log_exp] at h
  nlinarith

lemma log_card_upper_ratio {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:(P.card:ℝ) ≤ dyScale j^(-η)*Q.card):
    Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2 := by
  rw [dyScale_pow_exp] at H
  have h := log_card_loss_of_mul hP hQ (Real.exp_pos _) H
  rw [Real.log_exp] at h
  nlinarith

lemma card_ratio_of_log_loss {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2):
    dyScale j^η*P.card ≤ (Q.card:ℝ) := by
  rw [dyScale_pow_exp]
  have hPp:0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hQp:0 < (Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hPp) hQp).mp ?_
  rw [Real.log_mul (Real.exp_pos _).ne' hPp.ne',Real.log_exp]
  nlinarith

lemma nat_block_exp (L n:ℕ)(η:ℝ):
    η*((L*n:ℕ):ℝ)*Real.log 2=η*(n:ℝ)*blockLog L := by
  rw [Nat.cast_mul,blockLog_eq]
  ring

lemma nat_log_nonneg {a:ℕ}(ha:0 < a):0 ≤ Real.log (a:ℝ) := 
  Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt ha)

lemma log_nat_le_log_nat {a b:ℕ}(ha:0 < a)(h:a ≤ b):Real.log (a:ℝ) ≤ Real.log (b:ℝ) := 
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

def pairBlockCost (d L:ℕ):ℝ := 
  Real.log (2*(L*d+1)^2:ℕ)+(d:ℝ)*Real.log 4+Real.log (sumPackConstant d)+
    Real.log 2+Real.log (planeShiftConstant d (8*d+2))

theorem pair_block_cost_bounds (d L:ℕ):
    Real.log (2*(L*d+1):ℕ) ≤ pairBlockCost d L∧
    (d:ℝ)*Real.log 4 ≤ pairBlockCost d L∧
    Real.log (2*(L*d+1)^2:ℕ) ≤ pairBlockCost d L∧
    Real.log (sumPackConstant d) ≤ pairBlockCost d L∧
    Real.log 2+Real.log (planeShiftConstant d (8*d+2)) ≤ pairBlockCost d L := by
  have h1 := nat_log_nonneg (show 0 < 2*(L*d+1)^2 by positivity)
  have h2:0 ≤ (d:ℝ)*Real.log 4 := by positivity
  have h3 := nat_log_nonneg (show 0 < sumPackConstant d by unfold sumPackConstant;positivity)
  have h4:0 ≤ Real.log 2+Real.log (planeShiftConstant d (8*d+2)) := add_nonneg (by positivity)
    (nat_log_nonneg (show 0 < planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity))
  have h5 := log_nat_le_log_nat (show 0 < 2*(L*d+1) by positivity) (show 2*(L*d+1) ≤ 2*(L*d+1)^2 by nlinarith)
  norm_cast at h1 h3 h5
  unfold pairBlockCost
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- All sufficiently long block lengths absorb every local
pair cost; the chosen length is subsequently allowed to
depend on the true rank inverse. -/
theorem pair_block_cost_eventually (d:ℕ)(γ:ℝ)(hγ:0 < γ):
    ∃L0:ℕ,4 ≤ L0∧∀L ≥ L0,pairBlockCost d L ≤ γ*blockLog L := by
  let C := Real.log (2*(d+1)^2:ℕ)+(d:ℝ)*Real.log 4+Real.log (sumPackConstant d)+
    Real.log 2+Real.log (planeShiftConstant d (8*d+2))
  have hC:0 ≤ C := by
    unfold C
    have h1 := nat_log_nonneg (show 0 < 2*(d+1)^2 by positivity)
    have h3 := nat_log_nonneg (show 0 < sumPackConstant d by unfold sumPackConstant;positivity)
    have h4 := nat_log_nonneg (show 0 < planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity)
    positivity
  have hE:0 < γ*Real.log 2 := mul_pos hγ (Real.log_pos (by norm_num))
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2:ℝ) ((C+4)/(γ*Real.log 2)))
  have hm2:2 ≤ m := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hm): (2:ℝ) ≤ (m:ℝ))
  have hM:C+4 ≤ γ*Real.log 2*(m:ℝ) := by
    have H := ((le_max_right (2:ℝ) ((C+4)/(γ*Real.log 2))).trans_lt hm)
    linarith [(div_lt_iff₀ hE).mp H]
  refine ⟨m*m,by nlinarith,?_⟩
  intro L hL
  have hL1:1 ≤ L := by nlinarith
  have hLp:0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  let t := Real.sqrt (L:ℝ)
  have ht0:0 ≤ t := Real.sqrt_nonneg _
  have htSq:t^2=(L:ℝ) := Real.sq_sqrt hLp.le
  have htM:(m:ℝ) ≤ t := by
    have H:((m:ℝ)^2) ≤ (L:ℝ) := by exact_mod_cast (show m^2 ≤ L by simpa [pow_two] using hL)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have ht1:1 ≤ t := by exact (show (1:ℝ) ≤ (m:ℝ) from by exact_mod_cast (show 1 ≤ m by omega)).trans htM
  have htP:0 < t := by linarith
  have hSize:2*(L*d+1)^2 ≤ (2*(d+1)^2)*L^2 := by
    have H:L*d+1 ≤ (d+1)*L := by nlinarith
    calc
      _ ≤ 2*((d+1)*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H _)
      _=_ := by ring
  have hLog1 : Real.log (2*(L*d+1)^2:ℕ) ≤ Real.log (2*(d+1)^2:ℕ)+2*Real.log (L:ℝ) := by
    calc
      _ ≤ Real.log ((2*(d+1)^2)*L^2:ℕ) := log_nat_le_log_nat (by positivity) hSize
      _ = _ := by
        rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
        norm_num
  have hLog2:Real.log (L:ℝ) ≤ 2*t := by
    rw [←htSq,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos htP]
  have hMain:C+4*t ≤ γ*blockLog L := by
    rw [blockLog_eq,←htSq]
    have H:C+4 ≤ γ*Real.log 2*t := hM.trans (mul_le_mul_of_nonneg_left htM hE.le)
    have H':C ≤ C*t := le_mul_of_one_le_right hC ht1
    nlinarith [mul_le_mul_of_nonneg_right H ht0]
  unfold pairBlockCost
  unfold C at hMain
  linarith

lemma local_loss_absorbed (d L:ℕ){β:ℝ}(hβ:0 < β)(hL:0 < L):
    ∃n0:ℕ,∀n ≥ n0,Real.log ((11:ℕ)^d) ≤ β*(n:ℝ)*blockLog L∧
      Real.log 2 ≤ β*(n:ℝ)*blockLog L := by
  have hBL:0 < blockLog L := blockLog_pos hL
  have hE:0 < β*blockLog L := mul_pos hβ hBL
  obtain ⟨n0,hn0⟩ := exists_nat_gt (max (Real.log ((11:ℕ)^d)) (Real.log 2)/(β*blockLog L))
  refine ⟨n0,?_⟩
  intro n hn
  have hn':max (Real.log ((11:ℕ)^d)) (Real.log 2)/(β*blockLog L) ≤ (n:ℝ) := 
    hn0.le.trans (by exact_mod_cast hn)
  have H: max (Real.log ((11:ℕ)^d)) (Real.log 2) ≤ (n:ℝ)*(β*blockLog L) := (div_le_iff₀ hE).mp hn'
  exact ⟨(le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
end
end R339.CSWZ
