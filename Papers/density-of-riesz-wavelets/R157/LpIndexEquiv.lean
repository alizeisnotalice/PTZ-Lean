import Mathlib.Analysis.InnerProductSpace.l2Space
namespace R157
open scoped ENNReal lp
noncomputable section
variable {I J E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

lemma lp_reindex_mem (e:I≃J)(f:ℓ²(J,E)):Memℓp (fun i:I=>f (e i)) 2:=by
  apply memℓp_gen
  have h:Summable (fun j:J=>‖f j‖^(2:ℝ≥0∞).toReal):=(lp.memℓp f).summable (by norm_num)
  exact e.summable_iff.mpr h
def lpReindex (e:I≃J):ℓ²(J,E)≃ₗᵢ[ℂ]ℓ²(I,E) where
  toFun f:=⟨fun i=>f (e i),lp_reindex_mem e f⟩
  invFun f:=⟨fun j=>f (e.symm j),lp_reindex_mem e.symm f⟩
  left_inv f:=by apply lp.ext;funext j;change f (e (e.symm j))=f j;rw [e.apply_symm_apply]
  right_inv f:=by apply lp.ext;funext i;change f (e.symm (e i))=f i;rw [e.symm_apply_apply]
  map_add' f g:=by apply lp.ext;funext i;rfl
  map_smul' c f:=by apply lp.ext;funext i;rfl
  norm_map' f:=by
    have hP:0<(2:ℝ≥0∞).toReal:=by norm_num
    have hI:∀x:ℓ²(I,E),‖x‖=(∑' i:I,‖x i‖^(2:ℝ≥0∞).toReal)^(1/(2:ℝ≥0∞).toReal):=
      fun x=>lp.norm_eq_tsum_rpow hP x
    have hJ:∀x:ℓ²(J,E),‖x‖=(∑' j:J,‖x j‖^(2:ℝ≥0∞).toReal)^(1/(2:ℝ≥0∞).toReal):=
      fun x=>lp.norm_eq_tsum_rpow hP x
    rw [hI,hJ]
    congr 1
    exact e.tsum_eq (fun j=>‖f j‖^(2:ℝ≥0∞).toReal)
lemma lpReindex_apply (e:I≃J)(f:ℓ²(J,E))(i:I):lpReindex e f i=f (e i):=rfl
lemma lpReindex_single [DecidableEq I][DecidableEq J](e:I≃J)(j:J)(v:E):
    lpReindex e (lp.single 2 j v)=lp.single 2 (e.symm j) v:=by
  apply lp.ext
  funext i
  simp only [lpReindex_apply,lp.single_apply,Pi.single_apply]
  have he:(e i=j)↔(i=e.symm j):=by
    constructor
    · intro h;rw [←h,e.symm_apply_apply]
    · intro h;rw [h,e.apply_symm_apply]
  by_cases h:i=e.symm j
  · subst i
    simp only [e.apply_symm_apply,if_pos rfl]
  · have hJ:¬e i=j:=fun hi=>h (he.mp hi)
    simp only [if_neg h,if_neg hJ,if_neg (Ne.symm h),if_neg (Ne.symm hJ)]
end
end R157
