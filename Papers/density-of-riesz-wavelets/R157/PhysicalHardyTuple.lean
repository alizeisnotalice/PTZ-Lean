import R157.PhysicalMultiMask
import R157.LpInsert
import R157.ActualChainPartition
namespace R157
open Set Filter MeasureTheory Finset
open scoped ENNReal Topology BigOperators lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {d m n:ℕ}{A:Aut (d+1)}

/-- Coefficient arrays in the literal H² matrix class. The hypothesis
is summability of the sum of column energies (the Frobenius budget),
not bounded analytic multiplication or frame synthesis. -/
structure HardyMatrixData (m n:ℕ) where
  coeff:ℕ → VChannel n →L[ℂ]VChannel m
  H2:Summable (fun j=>∑β:Fin n,‖coeff j (channelBasis n β)‖^2)
lemma hardyMatrix_column_sq_summable (P:HardyMatrixData m n)(β:Fin n):
    Summable (fun j=>‖P.coeff j (channelBasis n β)‖^2):=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun j=>Finset.single_le_sum (f:=fun β:Fin n=>‖P.coeff j (channelBasis n β)‖^2)
    (fun β _=>sq_nonneg (‖P.coeff j (channelBasis n β)‖)) (Finset.mem_univ β)) P.H2
def hardyMatrixColumn (P:HardyMatrixData m n)(β:Fin n):ℓ²(ℕ,VChannel m):=
  ⟨fun j=>P.coeff j (channelBasis n β),by
    apply memℓp_gen
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hardyMatrix_column_sq_summable P β⟩

def zeroTranslateEmbedding (d:ℕ):ℕ↪TorusChartIndex d where
  toFun j:=(j,0)
  inj':=fun j k h=>by
    have hh:(j:ℤ)=(k:ℤ):=congrArg Prod.fst h
    exact_mod_cast hh

/-- Actual generator of the source one-sided zero-translate class. -/
def physicalHardyGenerator (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n):FreqL2 (d+1):=
  R.basis.repr.symm ((lpChannelPack (TorusChartIndex (d+1)) m).symm
    (lpInsert (zeroTranslateEmbedding (d+1)) (hardyMatrixColumn P β)))
lemma physicalHardyGenerator_coeff (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n)
    (j:ℕ)(α:Fin m):
    R.basis.repr (physicalHardyGenerator R P β) (((j:ℤ),0),α)=P.coeff j (channelBasis n β) α:=by
  unfold physicalHardyGenerator
  rw [LinearIsometryEquiv.apply_symm_apply]
  change lpInsert (zeroTranslateEmbedding (d+1)) (hardyMatrixColumn P β)
    ((zeroTranslateEmbedding (d+1)) j) α=_
  rw [lpInsert_at]
  rfl
lemma physicalHardyGenerator_coeff_zero (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n)
    (i:ℤ)(k:ZVec (d+1))(α:Fin m)(h : ¬ ((0 : ℤ) ≤ i ∧ k = 0)):
    R.basis.repr (physicalHardyGenerator R P β) ((i,k),α)=0:=by
  unfold physicalHardyGenerator
  rw [LinearIsometryEquiv.apply_symm_apply]
  change lpInsert (zeroTranslateEmbedding (d+1)) (hardyMatrixColumn P β) (i,k) α=0
  have hOut:(i,k)∉Set.range (zeroTranslateEmbedding (d+1)):=by
    rintro ⟨j,hj⟩
    have h1:(j:ℤ)=i:=congrArg Prod.fst hj
    have h2:(0:ZVec (d+1))=k:=congrArg Prod.snd hj
    exact h ⟨by omega,h2.symm⟩
  rw [lpInsert_zero _ _ hOut]
  rfl

lemma physicalHardyGenerator_norm_sq (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n):
    ‖physicalHardyGenerator R P β‖^2=∑'j:ℕ,‖P.coeff j (channelBasis n β)‖^2:=by
  unfold physicalHardyGenerator
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,lp_square_norm]
  rfl

/-- Actual source physical tuple and its true complete coefficient
isometry, before any frame criterion is invoked. -/
theorem physicalHardyGenerator_tuple_energy (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n):
    ∑β:Fin n,‖physicalHardyGenerator R P β‖^2=∑'j:ℕ,∑β:Fin n,‖P.coeff j (channelBasis n β)‖^2:=by
  simp_rw [physicalHardyGenerator_norm_sq]
  rw [Summable.tsum_finsetSum]
  exact fun β _=>hardyMatrix_column_sq_summable P β

lemma physicalHardyGenerator_positive (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n):
    PositiveDetail R (physicalHardyGenerator R P β):=by
  rintro ⟨⟨i,k⟩,α⟩ hi
  exact physicalHardyGenerator_coeff_zero R P β i k α (fun H=>not_le_of_gt hi H.1)

/-- Exact physical synthesis affine coefficients. The source chain
translation action is obtained by applying the verified whole
integer-affine group law to every actual Hilbert basis column. -/
theorem physicalHardyGenerator_affine_expansion (R:ReferenceMultiwavelet A m)
    (P:HardyMatrixData m n)(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (i:ℤ)(k:ZVec (d+1))(β:Fin n):
    HasSum (fun v:ℕ×Fin m=>(P.coeff v.1 (channelBasis n β) v.2)•
      R.basis (((i+(v.1:ℤ)),(integerFreq M)^[v.1] k),v.2))
      (actualSpatialAffine A i k (physicalHardyGenerator R P β)):=by
  -- The coefficient sum is restricted to the genuine support of the
  -- zero-translate embedding; the other summands are exactly zero.
  let f:=physicalHardyGenerator R P β
  let L:FreqL2 (d+1) →L[ℂ]FreqL2 (d+1):=(actualSpatialAffine A i k).toLinearIsometry.toContinuousLinearMap
  have hFull:HasSum (fun u=>R.basis.repr f u•L (R.basis u)) (L f):=by
    simpa only [map_smul] using (R.basis.hasSum_repr f).mapL L
  let e:(ℕ×Fin m)↪MultiIndex (d+1) m:={
    toFun:=fun v=>(((v.1:ℤ),0),v.2)
    inj':=fun v w h=>by
      apply Prod.ext
      · have hh:(v.1:ℤ)=(w.1:ℤ):=congrArg (fun u:MultiIndex (d+1) m=>u.1.1) h
        exact_mod_cast hh
      · exact congrArg (fun u:MultiIndex (d+1) m=>u.2) h }
  have hOutside:∀u∉Set.range e,R.basis.repr f u•L (R.basis u)=0:=by
    rintro ⟨⟨j,n0⟩,α⟩ hu
    have hOut : ¬ ((0 : ℤ) ≤ j ∧ n0 = 0):=by
      intro H
      apply hu
      refine ⟨(j.toNat,α),?_⟩
      change (((j.toNat:ℤ),0),α)=((j,n0),α)
      rw [Int.toNat_of_nonneg H.1,H.2]
    rw [show R.basis.repr f ((j,n0),α)=0 from physicalHardyGenerator_coeff_zero R P β j n0 α hOut,zero_smul]
  have hRest:HasSum (fun v:ℕ×Fin m=>R.basis.repr f (e v)•L (R.basis (e v))) (L f):=
    (e.injective.hasSum_iff hOutside).2 hFull
  apply hRest.congr_fun
  rintro ⟨j,α⟩
  symm
  change R.basis.repr f (((j:ℤ),0),α)•actualSpatialAffine A i k (R.basis (((j:ℤ),0),α))=_
  rw [physicalHardyGenerator_coeff R P β j α,R.atom,integer_affine_composition A M hA i j k 0,
    add_zero]
  change _ = (P.coeff j (channelBasis n β) α) • R.basis ((i+(j:ℤ),(integerFreq M)^[j] k),α)
  rw [R.atom ((i+(j:ℤ),(integerFreq M)^[j] k),α)]
end
end R157
