import R157.CoronaCompactRowFactors
import R157.HardyClosedDiskExpansion
import R157.AnalyticCompactMatrixInverse
import Mathlib.LinearAlgebra.Matrix.Rank
namespace R157
open Set Function Matrix Metric Finset Module
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {m n:ℕ}

/-- Entry matrix to actual Euclidean-space bounded operator, using
the literal coordinate column vectors. -/
def hardyOperatorOfMatrix (P:Matrix (Fin m) (Fin n) ℂ):VChannel n→L[ℂ]VChannel m:=
  finiteRankColumns (fun j=>WithLp.toLp 2 (fun i=>P i j))
lemma hardyOperatorOfMatrix_entry (P:Matrix (Fin m) (Fin n) ℂ)(i:Fin m)(j:Fin n):
    coronaMatrixOfOperator (hardyOperatorOfMatrix P) i j=P i j:=by
  rw [coronaMatrixOfOperator_apply,hardyOperatorOfMatrix,finiteRankColumns_basis]
lemma hardyOperatorOfMatrix_left (P:Matrix (Fin m) (Fin n) ℂ):
    coronaMatrixOfOperator (hardyOperatorOfMatrix P)=P:=by
  ext i j;exact hardyOperatorOfMatrix_entry P i j
lemma hardyOperatorOfMatrix_right (P:VChannel n→L[ℂ]VChannel m):
    hardyOperatorOfMatrix (coronaMatrixOfOperator P)=P:=by
  apply channel_ext_of_basis
  intro j
  apply WithLp.ofLp_injective
  funext i
  rw [hardyOperatorOfMatrix,finiteRankColumns_basis]
  exact coronaMatrixOfOperator_apply P i j
lemma coronaMatrixOfOperator_injective:
    Injective (coronaMatrixOfOperator (m:=m) (n:=n)):=by
  intro A B H
  rw [←hardyOperatorOfMatrix_right A,←hardyOperatorOfMatrix_right B,H]
lemma hardyOperatorOfMatrix_mul {k:ℕ}(A:Matrix (Fin m) (Fin n) ℂ)
    (B:Matrix (Fin n) (Fin k) ℂ):
    hardyOperatorOfMatrix (A*B)=(hardyOperatorOfMatrix A).comp (hardyOperatorOfMatrix B):=by
  apply coronaMatrixOfOperator_injective
  rw [hardyOperatorOfMatrix_left,coronaMatrixOfOperator_comp,hardyOperatorOfMatrix_left,hardyOperatorOfMatrix_left]
lemma hardyOperatorOfMatrix_one:
    hardyOperatorOfMatrix (1:Matrix (Fin m) (Fin m) ℂ)=1:=by
  apply coronaMatrixOfOperator_injective
  rw [hardyOperatorOfMatrix_left,coronaMatrixOfOperator_one]

lemma hardyOperatorOfMatrix_formula (P:Matrix (Fin m) (Fin n) ℂ):
    hardyOperatorOfMatrix P=∑i:Fin m,∑j:Fin n,
      P i j•((PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin n=>ℂ) j).smulRight (channelBasis m i)):=by
  classical
  apply channel_ext_of_basis
  intro k
  apply WithLp.ofLp_injective
  funext l
  simp only [hardyOperatorOfMatrix,finiteRankColumns_basis,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply,PiLp.smul_apply,channelBasis_coords,smul_eq_mul]
  simp [show ∀i:Fin m,(channelBasis m i).ofLp l=if l=i then 1 else 0 from fun i=>channelBasis_coords m l i,Finset.sum_ite_eq',Finset.sum_ite_eq, mul_ite]
lemma hardyOperatorOfMatrix_analytic {K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin n) ℂ}
    (hP:EntryAnalytic K P):AnalyticOnNhd ℂ (fun z=>hardyOperatorOfMatrix (P z)) K:=by
  simp_rw [hardyOperatorOfMatrix_formula]
  apply Finset.analyticOnNhd_fun_sum
  intro i hi
  apply Finset.analyticOnNhd_fun_sum
  intro j hj
  exact (hP i j).smul analyticOnNhd_const

/-- Rank of the entry matrix is precisely the dimension of the
physical channel range; the coordinate map is an actual
invertible linear equivalence, not an assumed rank matching. -/
lemma hardyOperatorOfMatrix_apply (P:Matrix (Fin m) (Fin n) ℂ)(v:VChannel n):
    (hardyOperatorOfMatrix P v).ofLp=P*ᵥv.ofLp:=by
  funext i
  rw [hardyOperatorOfMatrix,finiteRankColumns_apply]
  simp [Matrix.mulVec, dotProduct,PiLp.smul_apply,smul_eq_mul,mul_comm]
lemma hardyOperatorOfMatrix_rank (P:Matrix (Fin m) (Fin n) ℂ):
    Module.finrank ℂ (hardyOperatorOfMatrix P).range=P.rank:=by
  let e:VChannel m≃ₗ[ℂ](Fin m→ℂ):=WithLp.linearEquiv 2 ℂ _
  have hInj:Injective e.toLinearMap:=e.injective
  have hRange:Submodule.map e.toLinearMap (hardyOperatorOfMatrix P).range=P.mulVecLin.range:=by
    ext v
    constructor
    · rintro ⟨u,⟨w,rfl⟩,rfl⟩
      exact ⟨w.ofLp,(hardyOperatorOfMatrix_apply P w).symm⟩
    · rintro ⟨w,rfl⟩
      let u:VChannel n:=WithLp.toLp 2 w
      exact ⟨hardyOperatorOfMatrix P u,⟨u,rfl⟩,hardyOperatorOfMatrix_apply P u⟩
  rw [Matrix.rank,←hRange,←(Submodule.equivMapOfInjective e.toLinearMap hInj _).finrank_eq]
lemma coronaMatrixOfOperator_rank (A:VChannel n→L[ℂ]VChannel m):
    (coronaMatrixOfOperator A).rank=Module.finrank ℂ A.range:=by
  rw [←hardyOperatorOfMatrix_rank,hardyOperatorOfMatrix_right]

lemma hardyOperatorOfMatrix_surjective {P:Matrix (Fin m) (Fin n) ℂ}(h:P.rank=m):
    Surjective (hardyOperatorOfMatrix P):=by
  have hM:Surjective P.mulVec:=Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
  intro y
  obtain ⟨v,hv⟩:=hM y.ofLp
  let v':VChannel n:=WithLp.toLp 2 v
  refine ⟨v',?_⟩
  apply WithLp.ofLp_injective
  rw [hardyOperatorOfMatrix_apply,hv]

/-- Genuine compact-domain uniform adjoint row bound from exact
full numerical row rank at every point. The unit sphere is compact,
including the empty zero-dimensional sphere. -/
theorem actual_compact_Hardy_row_bound
    (P:ℂ→VChannel n→L[ℂ]VChannel m)
    (hP:ContinuousOn P (closedBall 0 1))
    (hRow:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (P z)).rank=m):
    ∃C c:ℝ,0≤C∧0<c∧
      (∀z∈closedBall (0:ℂ) 1,‖P z‖≤C)∧
      (∀z∈closedBall (0:ℂ) 1,∀v:VChannel m,c*‖v‖≤‖(P z).adjoint v‖):=by
  let K:=closedBall (0:ℂ) 1
  let T:=K ×ˢ sphere (0:VChannel m) 1
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hT:IsCompact T:=hK.prod (isCompact_sphere _ _)
  have hC:ContinuousOn (fun p:ℂ×VChannel m=>‖(P p.1).adjoint p.2‖) T:=by
    have hP':ContinuousOn (fun p:ℂ×VChannel m=>P p.1) T:=
      hP.comp continuous_fst.continuousOn (fun p hp=>hp.1)
    have hAdj:ContinuousOn (fun p:ℂ×VChannel m=>(P p.1).adjoint) T:=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn hP'
    exact (hAdj.clm_apply continuous_snd.continuousOn).norm
  have hPos:∀p∈T,0<‖(P p.1).adjoint p.2‖:=by
    intro p hp
    have hs:Surjective (P p.1):=by
      rw [←hardyOperatorOfMatrix_right (P p.1)]
      exact hardyOperatorOfMatrix_surjective (hRow p.1 hp.1)
    have hn:‖p.2‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hp.2
    apply norm_pos_iff.mpr
    intro H
    have hRange:(P p.1).range=⊤:=LinearMap.range_eq_top.mpr hs
    have hKer:p.2∈(P p.1).adjoint.ker:=H
    rw [←ContinuousLinearMap.orthogonal_range,hRange,Submodule.top_orthogonal_eq_bot] at hKer
    have h0:p.2=0:=by simpa using hKer
    rw [h0,norm_zero] at hn
    norm_num at hn
  obtain ⟨c,hc,hLow⟩:=hT.exists_forall_le' hC hPos
  obtain ⟨C,hC0⟩:=hK.exists_bound_of_continuousOn hP
  refine ⟨max 0 C,c,le_max_left _ _,hc,fun z hz=>(hC0 z hz).trans (le_max_right _ _),?_⟩
  intro z hz v
  by_cases h:v=0
  · simp [h]
  · let u:=((‖v‖⁻¹:ℝ):ℂ)•v
    have hv:0<‖v‖:=norm_pos_iff.mpr h
    have hu:‖u‖=1:=by
      unfold u
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),inv_mul_cancel₀ hv.ne']
    have H:=hLow (z,u) ⟨hz,by simpa [Metric.mem_sphere,dist_zero_right] using hu⟩
    change c≤‖(P z).adjoint u‖ at H
    rw [show u=((‖v‖⁻¹:ℝ):ℂ)•v from rfl,map_smul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hv.le),←div_eq_inv_mul] at H
    exact (le_div_iff₀ hv).mp H
end
end R157
