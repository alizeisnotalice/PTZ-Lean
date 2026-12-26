import R339.ActualBranchTree
import R339.ActualMissingChild
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def dyScale(i:ℕ):ℝ:=((2:ℝ)⁻¹)^i
def offsetG(D:ℕ):ℕ:=D+2
def singularDepth (D B i:ℕ):ℕ:=(i+offsetG D)/B+1
def scaleBudgetK (B M:ℕ):ℕ:=B*(M+1)
def scaleBudgetH (D B M:ℕ):ℕ:=B*(M+1)+offsetG D+1
def geomBeta (D B M:ℕ):ℝ:=dyScale (offsetG D+B*(M+1))
def spreadBeta (D B M:ℕ):ℝ:=min (geomBeta D B M)
    (min ((-Real.log (1-((2:ℝ)^D)⁻¹))/(Real.log 2*(scaleBudgetK B M:ℝ))) (1/2))
def spreadConst (D B M:ℕ):ℝ:=(2:ℝ)^((spreadBeta D B M)*(scaleBudgetH D B M:ℝ))

lemma dyScale_eq_base (B N:ℕ):dyScale (B*N)=(baseInv (2^B))^N:=by
  unfold dyScale baseInv
  push_cast
  rw [pow_mul,inv_pow]

lemma G_pow_gt (D:ℕ):(D:ℝ)+1<(2:ℝ)^(offsetG D):=by
  unfold offsetG
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [show D+1+2=(D+2)+1 by omega,pow_succ]
    push_cast
    have H:1≤(2:ℝ)^(D+2):=one_le_pow₀ (by norm_num)
    linarith

lemma depth_inside_ball (D B i:ℕ)(hB:0<B):
    (baseInv (2^B))^(singularDepth D B i)<dyScale i/(D+1):=by
  rw [←dyScale_eq_base]
  have hNat:i+offsetG D≤B*singularDepth D B i:=by
    unfold singularDepth
    have H:=Nat.mod_lt (i+offsetG D) hB
    have H2:=Nat.mod_add_div (i+offsetG D) B
    rw [Nat.mul_add,mul_one]
    omega
  have H:dyScale (B*singularDepth D B i)≤dyScale (i+offsetG D):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hNat
  refine H.trans_lt ?_
  unfold dyScale
  rw [pow_add]
  apply (lt_div_iff₀ (by positivity:(0:ℝ)<D+1)).mpr
  have hG:=G_pow_gt D
  have hGpos:0<(2:ℝ)^(offsetG D):=by positivity
  rw [inv_pow]
  rw [mul_assoc]
  conv_rhs=>rw [←mul_one (((2:ℝ)^i)⁻¹)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [mul_comm,inv_pow,←div_eq_mul_inv]
  exact (div_lt_one hGpos).mpr hG

lemma beta_le_child_scale (D B i M a:ℕ)(hB:0<B)
    (ha:a≤singularDepth D B i+M):
    geomBeta D B M*dyScale i≤(baseInv (2^B))^a:=by
  have hNat:B*a≤ i+offsetG D+B*(M+1):=by
    have h:=Nat.mul_le_mul_left B ha
    unfold singularDepth at h
    rw [Nat.mul_add,Nat.mul_add,mul_one] at h
    have H:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H
    rw [Nat.mul_add,mul_one]
    omega
  rw [←dyScale_eq_base]
  unfold geomBeta dyScale
  rw [←pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

lemma nextActive_le {B:ℕ}{m:ℕ→ℕ}(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    {j N h:ℕ}(hN:B*N≤j)(hh:h≤N):
    activeLevel B m (prefixCount (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) h+1)≤h+m j:=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let a:=prefixCount n hn h
  have hPrev:activeLevel B m a≤h:=by
    by_cases ha:a=0
    · simp [ha,activeLevel]
    · have hInside:=prefixCount_inside n hn h (a-1) (by omega)
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel (by omega:1≤a)]
      rwa [he] at hInside
  change activeLevel B m (a+1)≤h+m j
  rw [activeLevel]
  have hstep:=hmono ((Nat.mul_le_mul_left B (hPrev.trans hh)).trans hN)
  omega

lemma depth_late_count (D B M N:ℕ)(hB:0<B):
    ((Finset.range (B*N+1)).filter fun i=>N-M<singularDepth D B i).card≤scaleBudgetH D B M:=by
  let l:=B*N-(B*(M+1)+offsetG D)
  have hSub:((Finset.range (B*N+1)).filter fun i=>N-M<singularDepth D B i)⊆Finset.Icc l (B*N):=by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    refine ⟨?_,by omega⟩
    unfold singularDepth at hi
    have H:=Nat.mul_le_mul_left B (show N-M≤(i+offsetG D)/B by omega)
    have H2:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H2
    unfold l
    by_cases hMN:M≤N
    · rw [Nat.mul_sub_left_distrib] at H
      have H3:=Nat.mul_le_mul_left B hMN
      rw [Nat.mul_add,mul_one]
      omega
    · have H3:=Nat.mul_le_mul_left B (show N≤M by omega)
      rw [Nat.mul_add,mul_one]
      omega
  refine (Finset.card_le_card hSub).trans ?_
  rw [Nat.card_Icc]
  unfold l scaleBudgetH
  omega

lemma depth_fiber_count (D B M n:ℕ)(hB:0<B)
    (S:Finset ℕ)(h:∀i∈S,singularDepth D B i<n ∧ n≤singularDepth D B i+M):
    S.card≤scaleBudgetK B M:=by
  let lo:=B*(n-(M+1))-offsetG D
  let hi:=B*n
  -- shift by the common offset instead of clipping the upper endpoint
  have hInj:Function.Injective (fun i:ℕ=>i+offsetG D):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+offsetG D)⊆Finset.Ico (B*(n-(M+1))) (B*n):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    have H:=h i hi
    unfold singularDepth at H
    simp only [Finset.mem_Ico]
    have H1:=Nat.mul_le_mul_left B (show n-(M+1)≤(i+offsetG D)/B from Nat.sub_le_iff_le_add.mpr (by linarith [H.2]))
    have H2:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H2
    have H3:=Nat.mul_le_mul_left B (show (i+offsetG D)/B+1≤n by omega)
    have H4:=Nat.mod_lt (i+offsetG D) hB
    have H5:=Nat.mod_add_div (i+offsetG D) B
    rw [Nat.mul_add,mul_one] at H3
    exact ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Ico,Nat.mul_sub_left_distrib] at H
  unfold scaleBudgetK
  omega
end
end R339.Actual
