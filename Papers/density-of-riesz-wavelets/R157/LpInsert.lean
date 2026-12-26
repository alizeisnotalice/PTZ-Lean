import R157.LpChannelPack
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Basic
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {I J:Type*}{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]

def lpInsertFun (e:I↪J)(f:ℓ²(I,E)):J→E:=Function.extend e f 0
lemma lpInsertFun_at (e:I↪J)(f:ℓ²(I,E))(i:I):
    lpInsertFun e f (e i)=f i:=e.injective.extend_apply _ _ _
lemma lpInsertFun_zero (e:I↪J)(f:ℓ²(I,E)){j:J}(hj:j∉Set.range e):
    lpInsertFun e f j=0:=Function.extend_apply' _ _ _ hj
lemma lpInsert_normSq_extend (e:I↪J)(f:ℓ²(I,E)):
    (fun j=>‖lpInsertFun e f j‖^2)=Function.extend e (fun i=>‖f i‖^2) 0:=by
  funext j
  by_cases hj:j∈Set.range e
  · obtain ⟨i,rfl⟩:=hj
    rw [lpInsertFun_at,e.injective.extend_apply]
  · rw [lpInsertFun_zero e f hj,Function.extend_apply' _ _ _ hj,norm_zero]
    norm_num
lemma lpInsert_mem (e:I↪J)(f:ℓ²(I,E)):Memℓp (lpInsertFun e f) 2:=by
  have H:Summable (fun j=>‖lpInsertFun e f j‖^2):=by
    rw [lpInsert_normSq_extend]
    apply (summable_extend_zero e.injective).2
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using H)

/-- Honest zero-extension along an arbitrary injective index map; the
norm identity is the actual sum of the nonzero coordinates. -/
def lpInsert (e:I↪J):ℓ²(I,E)→ₗᵢ[ℂ]ℓ²(J,E) where
  toFun f:=⟨lpInsertFun e f,lpInsert_mem e f⟩
  map_add' f g:=by
    apply lp.ext;funext j
    by_cases hj:j∈Set.range e
    · obtain ⟨i,rfl⟩:=hj
      change lpInsertFun e (f+g) (e i)=lpInsertFun e f (e i)+lpInsertFun e g (e i)
      simp [lpInsertFun_at]
    · change lpInsertFun e (f+g) j=lpInsertFun e f j+lpInsertFun e g j
      simp [lpInsertFun_zero _ _ hj]
  map_smul' c f:=by
    apply lp.ext;funext j
    by_cases hj:j∈Set.range e
    · obtain ⟨i,rfl⟩:=hj
      change lpInsertFun e (c•f) (e i)=c•lpInsertFun e f (e i)
      simp [lpInsertFun_at]
    · change lpInsertFun e (c•f) j=c•lpInsertFun e f j
      simp [lpInsertFun_zero _ _ hj]
  norm_map' f:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_square_norm,lp_square_norm]
    change (∑'j,‖lpInsertFun e f j‖^2)=∑'i,‖f i‖^2
    rw [lpInsert_normSq_extend]
    have H:HasSum (fun i=>‖f i‖^2) (∑'i,‖f i‖^2):=by
      apply Summable.hasSum
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    exact ((hasSum_extend_zero e.injective).2 H).tsum_eq
lemma lpInsert_at (e:I↪J)(f:ℓ²(I,E))(i:I):lpInsert e f (e i)=f i:=lpInsertFun_at e f i
lemma lpInsert_zero (e:I↪J)(f:ℓ²(I,E)){j:J}(hj:j∉Set.range e):
    lpInsert e f j=0:=lpInsertFun_zero e f hj
lemma lpInsert_single (e:I↪J)[DecidableEq I][DecidableEq J](i:I)(v:E):
    lpInsert e (lp.single 2 i v)=lp.single 2 (e i) v:=by
  apply lp.ext;funext j
  by_cases hj:j∈Set.range e
  · obtain ⟨k,rfl⟩:=hj
    rw [lpInsert_at,lp.single_apply,lp.single_apply]
    by_cases h:k=i
    · subst k;simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (fun H=>h (e.injective H))]
  · rw [lpInsert_zero _ _ hj,lp.single_apply,Pi.single_eq_of_ne (fun h=>hj ⟨i,h.symm⟩)]

def lpRestrict (e:I↪J):ℓ²(J,E)→L[ℂ]ℓ²(I,E):=(lpInsert e).toContinuousLinearMap.adjoint
lemma lpRestrict_apply (e:I↪J)(f:ℓ²(J,E))(i:I):lpRestrict e f i=f (e i):=by
  classical
  apply ext_inner_right ℂ
  intro v
  rw [←lp.inner_single_right]
  unfold lpRestrict
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ f (lpInsert e (lp.single 2 i v))=_
  rw [lpInsert_single,lp.inner_single_right]
lemma lpRestrict_insert (e:I↪J)(f:ℓ²(I,E)):lpRestrict e (lpInsert e f)=f:=by
  apply lp.ext;funext i
  rw [lpRestrict_apply,lpInsert_at]
lemma lpRestrict_norm_le (e:I↪J)(f:ℓ²(J,E)):‖lpRestrict e f‖≤‖f‖:=by
  have H:‖(lpInsert (E:=E) e).toContinuousLinearMap‖≤1:=LinearIsometry.norm_toContinuousLinearMap_le _
  refine ((lpRestrict e).le_opNorm f).trans ?_
  unfold lpRestrict
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) H
end
end R157
