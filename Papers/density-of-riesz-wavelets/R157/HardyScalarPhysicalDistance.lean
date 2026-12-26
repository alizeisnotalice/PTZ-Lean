import R157.HardySourceSquareScope
import R157.HardyScalarPolynomialDensity
import Mathlib.Topology.Algebra.InfiniteSum.Module
namespace R157
open Set Filter Function Metric
open scoped ENNReal lp Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}{A:Aut (d+1)}

def scalarHardyData (a:ScalarHardy):HardyMatrixData 1 1 where
  coeff:=fun j=>a j•(1:VChannel 1→L[ℂ]VChannel 1)
  H2:=by
    have H:‖channelBasis 1 (0:Fin 1)‖=1:=((EuclideanSpace.basisFun (Fin 1) ℂ).orthonormal).norm_eq_one 0
    have hS:Summable (fun j:ℕ=>‖a j‖^2):=lp_scalar_square_summable a
    convert hS using 1
    funext j
    rw [Fin.sum_univ_one,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,H,mul_one]

def scalarHardyDataCoeff (P:HardyMatrixData 1 1):ScalarHardy:=
  ⟨fun j=>P.coeff j (channelBasis 1 0) 0,by
    have hS:=hardyMatrix_column_sq_summable P 0
    have hB:Summable (fun j=>‖P.coeff j (channelBasis 1 0) 0‖^2):=
      Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun j=>pow_le_pow_left₀ (norm_nonneg _)
        (PiLp.norm_apply_le (P.coeff j (channelBasis 1 0)) 0) _) hS
    exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hB)⟩
lemma scalarHardyDataCoeff_apply (P:HardyMatrixData 1 1)(j:ℕ):
    scalarHardyDataCoeff P j=P.coeff j (channelBasis 1 0) 0:=rfl
lemma scalarHardyDataCoeffs (P:HardyMatrixData 1 1):
    scalarHardyData (scalarHardyDataCoeff P)=P:=by
  apply HardyMatrixData_coeff_ext
  funext j
  apply channel_ext_of_basis
  intro β
  have hb:β=0:=Subsingleton.elim _ _
  subst β
  apply WithLp.ofLp_injective;funext α
  have ha:α=0:=Subsingleton.elim _ _
  subst α
  change (scalarHardyDataCoeff P j•channelBasis 1 0) 0=_
  rw [PiLp.smul_apply,channelBasis_coords,if_pos rfl,smul_eq_mul,mul_one,scalarHardyDataCoeff_apply]

lemma scalarHardyData_symbol (a:ScalarHardy){z:ℂ}(hz:‖z‖<1):
    hardySymbol (scalarHardyData a).coeff z=hardyScalarFun a z•(1:VChannel 1→L[ℂ]VChannel 1):=by
  unfold hardySymbol
  simp only [scalarHardyData,smul_smul]
  rw [hardyScalar_tsum]
  have H:=(hardyScalar_actual_summable a hz).tsum_smul_const (1:VChannel 1→L[ℂ]VChannel 1)
  simpa only [mul_comm] using H

def scalarSourceEmbedding (d:ℕ):ℕ↪MultiIndex (d+1) 1 where
  toFun j:=(((j:ℤ),0),0)
  inj':=fun j k h=>by
    have H:(j:ℤ)=(k:ℤ):=congrArg (fun u:MultiIndex (d+1) 1=>u.1.1) h
    exact_mod_cast H
def scalarSourceGenerator (R:SourceReferenceMultiwavelet A 1):ScalarHardy→ₗᵢ[ℂ]FreqL2 (d+1):=
  (plusReferenceFromSource R).basis.repr.symm.toLinearIsometry.comp (lpInsert (scalarSourceEmbedding d))

lemma scalarSourceGenerator_is_data (R:SourceReferenceMultiwavelet A 1)(a:ScalarHardy):
    scalarSourceGenerator R a=sourceHardyGenerator R (scalarHardyData a) 0:=by
  let R0:=plusReferenceFromSource R
  let e:=scalarSourceEmbedding d
  apply R0.basis.repr.injective
  change R0.basis.repr (R0.basis.repr.symm (lpInsert e a))=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext;funext u
  rcases u with ⟨⟨i,k⟩,α⟩
  have ha:α=0:=Subsingleton.elim _ _
  subst α
  by_cases H:0 ≤ i ∧ k=0
  · let j:=i.toNat
    have hJ:(j:ℤ)=i:=Int.toNat_of_nonneg H.1
    have hU:e j=((i,k),0):=by change (((j:ℤ),0),0)=_;rw [hJ,H.2]
    rw [←hU,lpInsert_at]
    change a j=R0.basis.repr (physicalHardyGenerator R0 (scalarHardyData a) 0) (((j:ℤ),0),0)
    rw [physicalHardyGenerator_coeff]
    change a j=(a j•channelBasis 1 0) 0
    rw [PiLp.smul_apply,channelBasis_coords,if_pos rfl,smul_eq_mul,mul_one]
  · have hn:((i,k),(0:Fin 1))∉Set.range e:=by
      rintro ⟨j,hj⟩
      apply H
      have h1:(j:ℤ)=i:=congrArg (fun u:MultiIndex (d+1) 1=>u.1.1) hj
      have h2:(0:ZVec (d+1))=k:=congrArg (fun u:MultiIndex (d+1) 1=>u.1.2) hj
      exact ⟨by omega,h2.symm⟩
    rw [lpInsert_zero _ _ hn]
    change 0=R0.basis.repr (physicalHardyGenerator R0 (scalarHardyData a) 0) ((i,k),0)
    rw [physicalHardyGenerator_coeff_zero _ _ _ _ _ _ H]

lemma scalarSourceGenerator_monomial (R:SourceReferenceMultiwavelet A 1)(j:ℕ):
    scalarSourceGenerator R (hardyMonomial j)=actualSpatialAffine A (j:ℤ) 0 (R.psi 0):=by
  unfold scalarSourceGenerator hardyMonomial
  change (plusReferenceFromSource R).basis.repr.symm (lpInsert (scalarSourceEmbedding d) (lp.single 2 j 1))=_
  rw [lpInsert_single]
  change (plusReferenceFromSource R).basis.repr.symm (lp.single 2 (scalarSourceEmbedding d j) 1)=_
  rw [HilbertBasis.repr_symm_single,(plusReferenceFromSource R).atom]
  rfl

def ScalarSourceHardyRiesz (R:SourceReferenceMultiwavelet A 1)(a:ScalarHardy):Prop:=
  SourceRieszMultiwavelet A (sourceHardyGenerator R (scalarHardyData a))

lemma scalarSourceRiesz_zero_free (R:SourceReferenceMultiwavelet A 1)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    {a:ScalarHardy}(hA':ScalarSourceHardyRiesz R a):HardyZeroFree a:=by
  have H:=actual_source_square_Hardy_criterion R M hA hexp (scalarHardyData a)
  obtain ⟨C,lam,hC,hlam,hNorm,hRow⟩:=H.1.1 (H.2.2 hA')
  intro z hz hz0
  have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
  have h:= (actual_row_lower_iff_positive _ (Real.sqrt_nonneg lam)).2 (by
    rw [Real.sq_sqrt hlam.le]
    exact hRow z hZ)
  have hLower:=h (channelBasis 1 0)
  rw [scalarHardyData_symbol a hZ,hz0] at hLower
  have hZero:(0:ℂ)•(1:VChannel 1→L[ℂ]VChannel 1)=0:=by ext v i; change (0:ℂ)*v i=0; exact zero_mul _
  rw [hZero,map_zero,ContinuousLinearMap.zero_apply,norm_zero] at hLower
  have hV:‖channelBasis 1 (0:Fin 1)‖=1:=((EuclideanSpace.basisFun (Fin 1) ℂ).orthonormal).norm_eq_one 0
  rw [hV,mul_one] at hLower
  exact (not_lt_of_ge hLower) (Real.sqrt_pos.mpr hlam)

lemma scalarSourcePolynomial_Riesz (R:SourceReferenceMultiwavelet A 1)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    {a:ScalarHardy}(ha:HardyPolynomialClosedZeroFree a):ScalarSourceHardyRiesz R a:=by
  obtain ⟨⟨N,hN⟩,hZ⟩:=ha
  have hF:hardyScalarFun a=hardyPolynomial a N:=by
    funext z
    rw [hardyScalar_tsum,hardyPolynomial,tsum_eq_sum (s:=Finset.range N)]
    intro j hj
    rw [hN j (by simpa [Finset.mem_range] using hj),zero_mul]
  have hFc:ContinuousOn (fun z=>‖hardyScalarFun a z‖) (closedBall (0:ℂ) 1):=by
    rw [hF]
    exact (hardyPolynomial_continuous a N).norm.continuousOn
  obtain ⟨z0,hz0,hMin⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hFc
  obtain ⟨z1,hz1,hMax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hFc
  let C:=‖hardyScalarFun a z1‖
  let c:=‖hardyScalarFun a z0‖
  have hc:0<c:=norm_pos_iff.mpr (hZ z0 hz0)
  have H:=actual_source_square_Hardy_criterion R M hA hexp (scalarHardyData a)
  apply H.2.1
  apply H.1.2
  refine ⟨C,c^2,norm_nonneg _,sq_pos_of_pos hc,?_ ,?_⟩
  · intro z hz
    rw [scalarHardyData_symbol a hz,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (hMax (mem_closedBall_zero_iff.mpr hz.le))
  · intro z hz
    apply (actual_row_lower_iff_positive _ hc.le).1
    intro v
    rw [scalarHardyData_symbol a hz,map_smulₛₗ,ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hMin (mem_closedBall_zero_iff.mpr hz.le)) (norm_nonneg _)

/-- Source Corollary6.4 actual physical distance, not merely a
coefficient-space estimate: all scalar one-sided generators, actual
Riesz synthesis class, normalized physical monomial D^jψ_1. -/
theorem actual_source_scalar_Hardy_distance (R:SourceReferenceMultiwavelet A 1)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (j:ℕ)(hj:0<j):
    infDist (actualSpatialAffine A (j:ℤ) 0 (R.psi 0))
      {g:FreqL2 (d+1)|∃P:HardyMatrixData 1 1,g=sourceHardyGenerator R P 0∧
        SourceRieszMultiwavelet A (sourceHardyGenerator R P)}=
      Real.sqrt (1-hardyCoeffSup j^2):=by
  let X:Set ScalarHardy:={a|ScalarSourceHardyRiesz R a}
  have hX:(scalarSourceGenerator R) '' X=
      {g:FreqL2 (d+1)|∃P:HardyMatrixData 1 1,g=sourceHardyGenerator R P 0∧
        SourceRieszMultiwavelet A (sourceHardyGenerator R P)}:=by
    ext g;constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨scalarHardyData a,scalarSourceGenerator_is_data R a,ha⟩
    · rintro ⟨P,rfl,hR⟩
      refine ⟨scalarHardyDataCoeff P,?_ ,?_⟩
      · change SourceRieszMultiwavelet A (sourceHardyGenerator R (scalarHardyData (scalarHardyDataCoeff P)))
        rw [scalarHardyDataCoeffs];exact hR
      · rw [scalarSourceGenerator_is_data,scalarHardyDataCoeffs]
  rw [←hX,←scalarSourceGenerator_monomial R j,infDist_image (scalarSourceGenerator R).isometry]
  let S:Set ScalarHardy:={a|HardyPolynomialClosedZeroFree a}
  let T:Set ScalarHardy:={a|HardyZeroFree a}
  have hST:S⊆X:=fun a ha=>scalarSourcePolynomial_Riesz R M hA hexp ha
  have hXT:X⊆T:=fun a ha=>scalarSourceRiesz_zero_free R M hA hexp ha
  have hS:S.Nonempty:=⟨hardyMonomial 0,by
    refine ⟨⟨1,?_⟩,?_⟩
    · intro k hk;simp [hardyMonomial,lp.single_apply,show k ≠ 0 by omega]
    · intro z hz;simp [hardyMonomial_fun]⟩
  have hXne:X.Nonempty:=hS.mono hST
  have h1:=infDist_le_infDist_of_subset (x:=hardyMonomial j) hST hS
  have h2:=infDist_le_infDist_of_subset (x:=hardyMonomial j) hXT hXne
  exact le_antisymm (h1.trans (actual_scalar_polynomial_distance j hj).le)
    ((actual_zeroFree_Hardy_distance j hj).ge.trans h2)
end
end R157
