import R157.HardyExactRankFactor
import R157.PhysicalHardyTuple
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal lp BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {I E F:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

lemma lpPointwiseCLM_mem (T:E→L[ℂ]F)(x:ℓ²(I,E)):Memℓp (fun i=>T (x i)) 2:=by
  have hS:Summable (fun i=>‖x i‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp x).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hY:Summable (fun i=>‖T (x i)‖^2):=by
    apply Summable.of_nonneg_of_le (fun i=>sq_nonneg _) (fun i=>?_ ) (hS.mul_left (‖T‖^2))
    exact (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x i)) 2).trans_eq (by ring)
  exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hY)

def lpPointwiseCLM (T:E→L[ℂ]F):ℓ²(I,E)→L[ℂ]ℓ²(I,F):=
  LinearMap.mkContinuous {
    toFun:=fun x=>⟨fun i=>T (x i),lpPointwiseCLM_mem T x⟩
    map_add':=fun x y=>by apply lp.ext;funext i;exact T.map_add _ _
    map_smul':=fun c x=>by apply lp.ext;funext i;exact T.map_smul _ _
  } ‖T‖ (fun x=>by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    rw [lp_square_norm, mul_pow,lp_square_norm,←tsum_mul_left]
    have hx:Summable (fun i=>‖x i‖^2):=by
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp x).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    have hTx:Summable (fun i=>‖T (x i)‖^2):=by
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lpPointwiseCLM_mem T x).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    exact hTx.tsum_le_tsum (fun i=>(pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x i)) 2).trans_eq (by ring)) (hx.mul_left _)
  )
lemma lpPointwiseCLM_coord (T:E→L[ℂ]F)(x:ℓ²(I,E))(i:I):lpPointwiseCLM T x i=T (x i):=rfl
lemma lpPointwiseCLM_adjoint (T:E→L[ℂ]F):
    (lpPointwiseCLM (I:=I) T).adjoint=lpPointwiseCLM T.adjoint:=by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  simp only [lpPointwiseCLM_coord,ContinuousLinearMap.adjoint_inner_left]
lemma lpPointwiseCLM_isometry (T:E→L[ℂ]F)(h:∀v,‖T v‖=‖v‖)(x:ℓ²(I,E)):
    ‖lpPointwiseCLM T x‖=‖x‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [lp_square_norm,lp_square_norm]
  simp only [lpPointwiseCLM_coord,h]
lemma lpPointwiseCLM_single [DecidableEq I](T:E→L[ℂ]F)(i:I)(v:E):
    lpPointwiseCLM T (lp.single 2 i v)=lp.single 2 i (T v):=by
  apply lp.ext;funext j
  by_cases h:j=i
  · subst j;rw [lpPointwiseCLM_coord,lp.single_apply_self,lp.single_apply_self]
  · rw [lpPointwiseCLM_coord,lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,T.map_zero]

variable {d m n:ℕ}{A:Aut (d+1)}
def constantHardyData (B:VChannel n→L[ℂ]VChannel m):HardyMatrixData m n where
  coeff j:=if j=0 then B else 0
  H2:=by
    classical
    apply summable_of_ne_finset_zero (s:={0})
    intro j hj
    have hn:j≠0:=by simpa using hj
    simp [hn]
lemma constantHardyData_coeff_zero (B:VChannel n→L[ℂ]VChannel m):
    (constantHardyData B).coeff 0=B:=by simp [constantHardyData]
lemma constantHardyData_coeff_pos (B:VChannel n→L[ℂ]VChannel m){j:ℕ}(hj:0<j):
    (constantHardyData B).coeff j=0:=by simp [constantHardyData,hj.ne']

lemma lpChannelPack_single (i:TorusChartIndex (d+1))(β:Fin n):
    lpChannelPack (TorusChartIndex (d+1)) n (lp.single 2 (i,β) (1:ℂ))=
      lp.single 2 i (channelBasis n β):=by
  classical
  apply lp.ext;funext j
  apply WithLp.ofLp_injective;funext α
  change (lp.single 2 (i,β) (1:ℂ):ℓ²(TorusChartIndex (d+1)×Fin n,ℂ)) (j,α)=
    (lp.single 2 i (channelBasis n β):ℓ²(TorusChartIndex (d+1),VChannel n)) j α
  by_cases h:j=i
  · subst j
    rw [lp.single_apply_self,channelBasis_coords]
    by_cases hα:α=β
    · subst α;rw [lp.single_apply_self];simp
    · rw [lp.single_apply_ne _ _ _ (fun H=>hα (congrArg Prod.snd H)),if_neg hα]
  · rw [lp.single_apply_ne _ _ _ (fun H=>h (congrArg Prod.fst H)),
      lp.single_apply_ne _ _ _ h]
    rfl
lemma lpChannelPack_symm_single (i:TorusChartIndex (d+1))(v:VChannel m):
    (lpChannelPack (TorusChartIndex (d+1)) m).symm (lp.single 2 i v)=
      ∑α:Fin m,v α•lp.single 2 (i,α) (1:ℂ):=by
  classical
  apply (lpChannelPack (TorusChartIndex (d+1)) m).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_sum]
  simp_rw [map_smul,lpChannelPack_single]
  apply lp.ext;funext j
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases h:j=i
  · subst j
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_self]
    simpa only [channelBasis,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin m) ℂ).sum_repr v).symm
  · simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_ne _ _ _ h,smul_zero,Finset.sum_const_zero]

/-- True constant channel mixing in the fixed affine basis, not
conditional on any Hardy multiplier or Corona result. -/
def constantPhysicalSynthesis (R:ReferenceMultiwavelet A m)(B:VChannel n→L[ℂ]VChannel m):
    ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1):=
  R.basis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lpChannelPack (TorusChartIndex (d+1)) m).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((lpPointwiseCLM (I:=TorusChartIndex (d+1)) B).comp
        (lpChannelPack (TorusChartIndex (d+1)) n).toLinearIsometry.toContinuousLinearMap))

theorem actual_constant_physical_synthesis (R:ReferenceMultiwavelet A m)
    (B:VChannel n→L[ℂ]VChannel m)(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M):
    ∀w:MultiIndex (d+1) n,constantPhysicalSynthesis R B (lp.single 2 w 1)=
      actualSpatialAffine A w.1.1 w.1.2 (physicalHardyGenerator R (constantHardyData B) w.2):=by
  classical
  rintro ⟨⟨i,k⟩,β⟩
  change R.basis.repr.symm ((lpChannelPack (TorusChartIndex (d+1)) m).symm
      (lpPointwiseCLM B (lpChannelPack (TorusChartIndex (d+1)) n (lp.single 2 ((i,k),β) 1))))=_
  rw [lpChannelPack_single,lpPointwiseCLM_single,lpChannelPack_symm_single,map_sum]
  simp_rw [map_smul,R.basis.repr_symm_single]
  have H:=physicalHardyGenerator_affine_expansion R (constantHardyData B) M hA i k β
  let s:Finset (ℕ×Fin m):=({0}:Finset ℕ).product Finset.univ
  have hZ:∀w:ℕ×Fin m,w∉s→(constantHardyData B).coeff w.1 (channelBasis n β) w.2 •
      R.basis ((i+(w.1:ℤ),(integerFreq M)^[w.1] k),w.2)=0:=by
    intro w hw
    have hn:w.1≠0:=by
      intro he;apply hw
      rcases w with ⟨j,α⟩
      change j=0 at he
      subst j;simp [s]
    rw [constantHardyData_coeff_pos B (Nat.pos_iff_ne_zero.mpr hn)]
    simp
  rw [H.unique (hasSum_sum_of_ne_finset_zero hZ)]
  unfold s
  have hR:=Finset.sum_product ({0}:Finset ℕ) (Finset.univ:Finset (Fin m))
    (fun v:ℕ×Fin m=>(constantHardyData B).coeff v.1 (channelBasis n β) v.2 •
      R.basis ((i+(v.1:ℤ),(integerFreq M)^[v.1] k),v.2))
  symm
  refine hR.trans ?_
  simp only [Finset.sum_singleton,constantHardyData_coeff_zero,Nat.cast_zero,add_zero,Function.iterate_zero_apply]

lemma adjoint_equiv_norm (e:E≃ₗᵢ[ℂ]F)(y:F):
    ‖e.toLinearIsometry.toContinuousLinearMap.adjoint y‖=‖y‖:=by
  have h:e.toLinearIsometry.toContinuousLinearMap=(e:E→L[ℂ]F):=rfl
  rw [h,LinearIsometryEquiv.adjoint_eq_symm]
  exact e.symm.norm_map y

theorem actual_constant_physical_Parseval (R:ReferenceMultiwavelet A m)
    (B:VChannel n→L[ℂ]VChannel m)(hB:∀v,‖B.adjoint v‖=‖v‖):
    ∀y:FreqL2 (d+1),‖(constantPhysicalSynthesis R B).adjoint y‖=‖y‖:=by
  intro y
  unfold constantPhysicalSynthesis
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,lpPointwiseCLM_adjoint]
  rw [adjoint_equiv_norm,lpPointwiseCLM_isometry _ hB,adjoint_equiv_norm,adjoint_equiv_norm]
end
end R157
