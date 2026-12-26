import R157.LpInsert
import Mathlib.Topology.Algebra.InfiniteSum.Ring
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1200000
variable {I:Type*}{J:I→Type*}
variable {E F G:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]
variable [NormedAddCommGroup G][InnerProductSpace ℂ G][CompleteSpace G]

def fiberEmbedding (i:I):J i↪(Σ j,J j) where
  toFun k:=⟨i,k⟩
  inj':=fun x y h=>by cases h;rfl

def lpFiber (a:ℓ²((Σ j,J j),E))(i:I):ℓ²(J i,E):=lpRestrict (fiberEmbedding i) a
lemma lpFiber_coord (a:ℓ²((Σ j,J j),E))(i:I)(k:J i):lpFiber a i k=a ⟨i,k⟩:=
  lpRestrict_apply (fiberEmbedding i) a k
lemma lp_sq_summable {K:Type*} (a:ℓ²(K,E)):Summable (fun u=>‖a u‖^2):=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
lemma lpFiber_norm_summable (a:ℓ²((Σ j,J j),E)):Summable (fun i=>‖lpFiber a i‖^2):=by
  have H:Summable (fun i=>∑'k:J i,‖a ⟨i,k⟩‖^2):=
    ((summable_sigma_of_nonneg (fun u=>sq_nonneg (‖a u‖))).1 (lp_sq_summable a)).2
  simpa only [lp_square_norm,lpFiber_coord] using H
lemma lpFiber_norm_sum (a:ℓ²((Σ j,J j),E)):∑'i,‖lpFiber a i‖^2=‖a‖^2:=by
  simp only [lp_square_norm,lpFiber_coord]
  exact ((lp_sq_summable a).tsum_sigma' (fun i=>by simpa only [lpFiber_coord] using lp_sq_summable (lpFiber a i))).symm

def fiberActionFun (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)) (a:ℓ²((Σ i,J i),E)):
    (Σ i,J i)→F:=fun u=>Ts u.1 (lpFiber a u.1) u.2

lemma fiberAction_mem (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)){C:ℝ}(hC:0≤C)
    (h:∀i,‖Ts i‖≤C)(a:ℓ²((Σ i,J i),E)):Memℓp (fiberActionFun Ts a) 2:=by
  apply memℓp_gen
  have hS:Summable (fun u=>‖fiberActionFun Ts a u‖^2):=by
    apply (summable_sigma_of_nonneg (fun u=>sq_nonneg (‖fiberActionFun Ts a u‖))).2
    constructor
    · intro i
      exact lp_sq_summable (Ts i (lpFiber a i))
    · have hE:∀i:I,(∑'k:J i,‖fiberActionFun Ts a ⟨i,k⟩‖^2)=‖Ts i (lpFiber a i)‖^2:=
        fun i=>(lp_square_norm (Ts i (lpFiber a i))).symm
      simp_rw [hE]
      apply Summable.of_nonneg_of_le (fun i=>sq_nonneg _) (fun i=>?_ ) (Summable.mul_left (C^2) (lpFiber_norm_summable a))
      have H:‖Ts i (lpFiber a i)‖≤C*‖lpFiber a i‖:=
        ((Ts i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (by ring)

  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hS

lemma fiberAction_norm (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)){C:ℝ}(hC:0≤C)
    (h:∀i,‖Ts i‖≤C)(a:ℓ²((Σ i,J i),E)):
    ‖(⟨fiberActionFun Ts a,fiberAction_mem Ts hC h a⟩:ℓ²((Σ i,J i),F))‖≤C*‖a‖:=by
  let b:ℓ²((Σ i,J i),F):=⟨fiberActionFun Ts a,fiberAction_mem Ts hC h a⟩
  have hF:∀i,lpFiber b i=Ts i (lpFiber a i):=by
    intro i
    apply lp.ext;funext k
    rw [lpFiber_coord]
    rfl
  change ‖b‖≤C*‖a‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [←lpFiber_norm_sum b]
  simp_rw [hF]
  have H:∀i,‖Ts i (lpFiber a i)‖^2≤C^2*‖lpFiber a i‖^2:=by
    intro i
    exact (pow_le_pow_left₀ (norm_nonneg _) (((Ts i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))) 2).trans_eq (by ring)
  have hS:=lpFiber_norm_summable b
  simp_rw [hF] at hS
  refine (hS.tsum_le_tsum H (Summable.mul_left (C^2) (lpFiber_norm_summable a))).trans_eq ?_
  rw [tsum_mul_left,lpFiber_norm_sum,mul_pow]

/-- A true Hilbert direct sum of uniformly bounded operators on all
actual fibers, with the exact uniform norm budget. -/
def actualFiberOperator (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)){C:ℝ}(hC:0≤C)(h:∀i,‖Ts i‖≤C):
    ℓ²((Σ i,J i),E)→L[ℂ]ℓ²((Σ i,J i),F):=
  LinearMap.mkContinuous {
    toFun:=fun a=>⟨fiberActionFun Ts a,fiberAction_mem Ts hC h a⟩
    map_add':=fun a b=>by
      apply lp.ext;funext u
      change fiberActionFun Ts (a+b) u=fiberActionFun Ts a u+fiberActionFun Ts b u
      simp [fiberActionFun,lpFiber,map_add]
    map_smul':=fun c a=>by
      apply lp.ext;funext u
      change fiberActionFun Ts (c•a) u=c•fiberActionFun Ts a u
      simp [fiberActionFun,lpFiber,map_smul]
  } C (fiberAction_norm Ts hC h)

lemma actualFiberOperator_fiber (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)){C:ℝ}(hC:0≤C)(h:∀i,‖Ts i‖≤C)
    (a:ℓ²((Σ i,J i),E))(i:I):
    lpFiber (actualFiberOperator Ts hC h a) i=Ts i (lpFiber a i):=by
  apply lp.ext;funext k
  rw [lpFiber_coord]
  rfl

lemma actualFiberOperator_bound (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F)){C:ℝ}(hC:0≤C)(h:∀i,‖Ts i‖≤C):
    ‖actualFiberOperator Ts hC h‖≤C:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  exact fiberAction_norm Ts hC h

/-- Actual uniformly bounded right inverses on the disjoint chain
fibers synthesize a right inverse on the entire coefficient space. -/
theorem actualFiberOperator_right (Ts:∀i:I,ℓ²(J i,E)→L[ℂ]ℓ²(J i,F))
    (Qs:∀i:I,ℓ²(J i,F)→L[ℂ]ℓ²(J i,E)){C D:ℝ}(hC:0≤C)(hD:0≤D)
    (hT:∀i,‖Ts i‖≤C)(hQ:∀i,‖Qs i‖≤D)(hR:∀i,(Ts i).comp (Qs i)=1):
    (actualFiberOperator Ts hC hT).comp (actualFiberOperator Qs hD hQ)=1:=by
  apply ContinuousLinearMap.ext
  intro a
  apply lp.ext
  funext u
  rcases u with ⟨i,k⟩
  change actualFiberOperator Ts hC hT (actualFiberOperator Qs hD hQ a) ⟨i,k⟩=a ⟨i,k⟩
  rw [←lpFiber_coord,actualFiberOperator_fiber,actualFiberOperator_fiber]
  have H:=DFunLike.congr_fun (hR i) (lpFiber a i)
  change Ts i (Qs i (lpFiber a i))=lpFiber a i at H
  rw [H,lpFiber_coord]
end
end R157
