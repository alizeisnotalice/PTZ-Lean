import R157.DiskAnalyticPID
import R157.PIDDiagonalFactor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace R157
open Set Function Metric Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {m n:ℕ}

def diskMatrixLift (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:EntryAnalytic ClosedHardyDisk P):
    Matrix (Fin m) (Fin n) DiskAnalyticRing:=
  fun i j=>diskLift (fun z=>P z i j) (hP i j)
def diskMatrixEval (z:ClosedHardyDisk)(B:Matrix (Fin m) (Fin n) DiskAnalyticRing):
    Matrix (Fin m) (Fin n) ℂ:=B.map (diskEval z)

lemma diskMatrixEval_lift (z:ClosedHardyDisk)
    (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:EntryAnalytic ClosedHardyDisk P):
    diskMatrixEval z (diskMatrixLift P hP)=P z:=rfl
lemma diskMatrixEval_mul {k:ℕ}(z:ClosedHardyDisk)
    (B:Matrix (Fin m) (Fin n) DiskAnalyticRing)
    (C:Matrix (Fin n) (Fin k) DiskAnalyticRing):
    diskMatrixEval z (B*C)=diskMatrixEval z B*diskMatrixEval z C:=by
  ext i j
  simp [diskMatrixEval,Matrix.mul_apply,map_sum,map_mul]
lemma diskMatrixEval_one (z:ClosedHardyDisk):
    diskMatrixEval z (1:Matrix (Fin m) (Fin m) DiskAnalyticRing)=1:=by
  ext i j
  by_cases h:i=j <;> simp [diskMatrixEval,Matrix.one_apply,h]
lemma diskMatrixEval_det (z:ClosedHardyDisk)(B:Matrix (Fin m) (Fin m) DiskAnalyticRing):
    diskEval z B.det=(diskMatrixEval z B).det:=RingHom.map_det _ _

/-- Evaluate actual ring factors as honest analytic matrices.
Each finite entry has an analytic neighborhood representative,
and all exact product identities are preserved on the closed disk. -/
theorem actual_diskMatrix_analytic_repr (B:Matrix (Fin m) (Fin n) DiskAnalyticRing):
    ∃P:ℂ→Matrix (Fin m) (Fin n) ℂ,EntryAnalytic ClosedHardyDisk P ∧
      ∀z:ClosedHardyDisk,P z=diskMatrixEval z B:=by
  classical
  choose f hf hE using fun i j=>(B i j).property
  let P:=fun z:ℂ=>(fun i j=>f i j z:Matrix (Fin m) (Fin n) ℂ)
  refine ⟨P,hf,?_⟩
  intro z;ext i j;exact hE i j z

lemma diskMatrixEval_prefix {r:ℕ}(hm:r≤m)(hn:r≤n)
    (a:Fin r→DiskAnalyticRing)(z:ClosedHardyDisk):
    diskMatrixEval z (prefixDiagonal hm hn a)=prefixDiagonal hm hn (fun i=>diskEval z (a i)):=by
  ext i j
  change diskEval z (prefixDiagonal hm hn a i j)=prefixDiagonal hm hn (fun i=>diskEval z (a i)) i j
  unfold prefixDiagonal
  split <;> rename_i h
  · split <;> simp only [map_zero]
  · simp only [map_zero]

/-- Full source analytic diagonal reduction (no imposed Smith result),
with both invertible analytic factors and all inverse identities.
The diagonal need not have dividing invariant factors. -/
theorem actual_disk_analytic_diagonal_factor (P:ℂ→Matrix (Fin m) (Fin n) ℂ)
    (hP:EntryAnalytic ClosedHardyDisk P):
    ∃r:ℕ,∃hm:r≤m,∃hn:r≤n,
      ∃a:Fin r→ℂ→ℂ,(∀j,AnalyticOnNhd ℂ (a j) ClosedHardyDisk) ∧
      (∀j,∃z∈ClosedHardyDisk,a j z≠0) ∧
      ∃U U':ℂ→Matrix (Fin m) (Fin m) ℂ,∃V V':ℂ→Matrix (Fin n) (Fin n) ℂ,
      EntryAnalytic ClosedHardyDisk U ∧ EntryAnalytic ClosedHardyDisk U' ∧
      EntryAnalytic ClosedHardyDisk V ∧ EntryAnalytic ClosedHardyDisk V' ∧
      (∀z∈ClosedHardyDisk,U z*U' z=1 ∧ U' z*U z=1 ∧ V z*V' z=1 ∧ V' z*V z=1) ∧
      (∀z∈ClosedHardyDisk,P z=U z*prefixDiagonal hm hn (fun j=>a j z)*V z):=by
  classical
  obtain ⟨r,hm,hn,a,ha,U,U',V,V',hU,hU',hV,hV',hP'⟩:=
    actual_PID_diagonal_factor (diskMatrixLift P hP)
  obtain ⟨F,hF,hFU⟩:=actual_diskMatrix_analytic_repr U
  obtain ⟨F',hF',hFU'⟩:=actual_diskMatrix_analytic_repr U'
  obtain ⟨G,hG,hGV⟩:=actual_diskMatrix_analytic_repr V
  obtain ⟨G',hG',hGV'⟩:=actual_diskMatrix_analytic_repr V'
  choose b hb hE using fun j=>(a j).property
  have hNon:∀j,∃z∈ClosedHardyDisk,b j z≠0:=by
    intro j
    by_contra! H
    apply ha j
    apply diskAnalytic_ext
    intro z
    change (a j).1 z=0
    rw [←hE j z]
    exact H z z.property
  refine ⟨r,hm,hn,b,hb,hNon,F,F',G,G',hF,hF',hG,hG',?_ ,?_⟩
  · intro z hz
    let w:ClosedHardyDisk:=⟨z,hz⟩
    rw [hFU w,hFU' w,hGV w,hGV' w]
    simp only [←diskMatrixEval_mul,hU,hU',hV,hV',diskMatrixEval_one,and_self]
  · intro z hz
    let w:ClosedHardyDisk:=⟨z,hz⟩
    have H:=congrArg (diskMatrixEval w) hP'
    rw [diskMatrixEval_lift,diskMatrixEval_mul,diskMatrixEval_mul,diskMatrixEval_prefix,
      ←hFU w,←hGV w] at H
    have hbE:(fun j=>diskEval w (a j))=(fun j=>b j z):=by funext j;exact (hE j w).symm
    rw [hbE] at H
    exact H
end
end R157
