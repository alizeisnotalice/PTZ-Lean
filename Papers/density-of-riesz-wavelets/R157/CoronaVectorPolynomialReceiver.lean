import R157.CoronaActualMatrixPolynomialSolve
import R157.HardyConstantSynthesis
import R157.HardyAnalyticRightInverse
namespace R157
open Set Filter Metric Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {m n:ℕ}

def coronaChannelInsertion (i:Fin n):ℂ→L[ℂ]VChannel n:=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (channelBasis n i)
lemma coronaChannelInsertion_apply (i:Fin n)(z:ℂ):
    coronaChannelInsertion i z=z•channelBasis n i:=rfl
lemma coronaChannelInsertion_norm (i:Fin n)(z:ℂ):
    ‖coronaChannelInsertion i z‖=‖z‖:=by
  have H:‖channelBasis n i‖=1:=((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one i
  rw [coronaChannelInsertion_apply,norm_smul,H,mul_one]

def coronaVectorFromScalar (x:Fin n→CoronaHardySeq):HardySeq (VChannel n):=
  ∑i:Fin n,lpPointwiseCLM (coronaChannelInsertion i) (x i)
lemma coronaVectorFromScalar_coord (x:Fin n→CoronaHardySeq)(j:ℕ)(i:Fin n):
    coronaVectorFromScalar x j i=x i j:=by
  classical
  unfold coronaVectorFromScalar
  rw [lp.coeFn_sum,Finset.sum_apply]
  change (∑k:Fin n,lpPointwiseCLM (coronaChannelInsertion k) (x k) j).ofLp i=_
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [lpPointwiseCLM_coord,coronaChannelInsertion_apply,PiLp.smul_apply,
    channelBasis_coords,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hne;simp [hne,Ne.symm hne]
  · exact fun h=> (h (Finset.mem_univ i)).elim
lemma coronaVectorFromScalar_norm (x:Fin n→CoronaHardySeq):
    ‖coronaVectorFromScalar x‖≤∑i:Fin n,‖x i‖:=by
  unfold coronaVectorFromScalar
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact (le_of_eq (lpPointwiseCLM_isometry (coronaChannelInsertion i)
    (coronaChannelInsertion_norm i) (x i)))

def coronaVectorCoeff (y:HardySeq (VChannel m))(i:Fin m):CoronaHardySeq:=
  lpPointwiseCLM (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin m=>ℂ) i) y
lemma coronaVectorCoeff_apply (y:HardySeq (VChannel m))(i:Fin m)(j:ℕ):
    coronaVectorCoeff y i j=y j i:=rfl

def coronaVectorTrunc (y:HardySeq (VChannel m))(N:ℕ):HardySeq (VChannel m):=
  ∑j∈Finset.range N,lp.single 2 j (y j)
lemma coronaVectorTrunc_apply (y:HardySeq (VChannel m))(N j:ℕ):
    coronaVectorTrunc y N j=if j<N then y j else 0:=by
  classical
  unfold coronaVectorTrunc
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases h:j<N
  · rw [if_pos h,Finset.sum_eq_single j]
    · exact lp.single_apply_self 2 j _
    · intro k hk hkne;exact lp.single_apply_ne 2 k _ hkne.symm
    · intro hn;exact (hn (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk;exact lp.single_apply_ne 2 k _ (by have :=Finset.mem_range.mp hk;omega)

lemma coronaVectorCoeff_trunc (y:HardySeq (VChannel m))(i:Fin m)(N:ℕ):
    coronaVectorCoeff (coronaVectorTrunc y N) i=coronaPolynomialSeq (coronaVectorCoeff y i) N:=by
  apply lp.ext;funext j
  rw [coronaVectorCoeff_apply,coronaPolynomialSeq_apply,coronaVectorTrunc_apply]
  by_cases h:j<N
  · simp [h,coronaVectorCoeff_apply]
  · simp [h]

lemma coronaVectorCoeff_norm_le (y:HardySeq (VChannel m))(i:Fin m):
    ‖coronaVectorCoeff y i‖≤‖y‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [hardy_norm_sq,hardy_norm_sq]
  apply (hardy_sq_summable (coronaVectorCoeff y i)).tsum_le_tsum (fun j=>?_) (hardy_sq_summable y)
  rw [coronaVectorCoeff_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2

lemma coronaVector_operator_coord (A:VChannel n→L[ℂ]VChannel m)(v:VChannel n)(t:Fin m):
    A v t=∑s:Fin n,coronaMatrixOfOperator A t s*v s:=by
  have hV:∑s:Fin n,v s•channelBasis n s=v:=by
    exact (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v
  have H: A (∑s:Fin n,v s•channelBasis n s)=A v:=congrArg A hV
  rw [map_sum] at H
  have HE:=congrArg (fun w:VChannel m=>w.ofLp t) H
  change (∑s:Fin n,A (v s•channelBasis n s)).ofLp t=A v t at HE
  rw [WithLp.ofLp_sum,Finset.sum_apply] at HE
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul] at HE
  rw [←HE]
  exact Finset.sum_congr rfl (fun s _=>by rw [coronaMatrixOfOperator_apply,mul_comm])

/-- Pack scalar actual polynomial solutions into the true Hardy vector
preimage without any formal matrix boundary receiver assumption. -/
theorem corona_vector_polynomial_preimage
    (P:HardyMatrixData m n)(C:ℝ)(hC:0≤C)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)
    (y:HardySeq (VChannel m))(N:ℕ)(D:ℝ)(hD:0≤D)
    (x:Fin n→CoronaHardySeq)
    (hEq:∀t k,∑s:Fin n,∑j∈Finset.range (k+1),
      coronaMatrixOfOperator (P.coeff j) t s*x s (k-j)=
      coronaPolynomialSeq (coronaVectorCoeff y t) N k)
    (hB:∀s,‖x s‖≤D*∑t:Fin m,‖coronaPolynomialSeq (coronaVectorCoeff y t) N‖):
    ∃v:HardySeq (VChannel n),
      boundedHardyMultiplier P C hC hP v=coronaVectorTrunc y N∧
      ‖v‖≤((n:ℝ)*(m:ℝ)*D)*‖coronaVectorTrunc y N‖:=by
  let v:=coronaVectorFromScalar x
  refine ⟨v,?_ ,?_⟩
  · apply lp.ext;funext k
    apply WithLp.ofLp_injective;funext t
    change (boundedHardyMultiplier P C hC hP v) k t=
      (coronaVectorTrunc y N) k t
    rw [boundedHardyMultiplier_apply]
    change (∑j∈Finset.range (k+1),P.coeff j (v (k-j))).ofLp t=(coronaVectorTrunc y N) k t
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp_rw [coronaVector_operator_coord,show ∀j s,v j s=x s j from coronaVectorFromScalar_coord x]
    rw [Finset.sum_comm,hEq]
    have hE:=congrArg (fun w:CoronaHardySeq=>w k) (coronaVectorCoeff_trunc y t N)
    exact hE.symm
  · refine (coronaVectorFromScalar_norm x).trans ?_
    have H:∀t:Fin m,‖coronaPolynomialSeq (coronaVectorCoeff y t) N‖≤‖coronaVectorTrunc y N‖:=by
      intro t
      rw [←coronaVectorCoeff_trunc]
      exact coronaVectorCoeff_norm_le _ _
    calc
      _≤∑s:Fin n,D*∑t:Fin m,‖coronaPolynomialSeq (coronaVectorCoeff y t) N‖:=
        Finset.sum_le_sum (fun s _=>hB s)
      _≤∑s:Fin n,D*∑t:Fin m,‖coronaVectorTrunc y N‖:=by
        apply Finset.sum_le_sum
        intro s hs
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _=>H t)) hD
      _=_:=by simp [Finset.sum_const,Finset.card_fin,nsmul_eq_mul];ring
end
end R157
