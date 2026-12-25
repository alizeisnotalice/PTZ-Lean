import R163.ActualAlgebraic
import Mathlib.Topology.Algebra.MvPolynomial

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

def realLineParam {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (t:ℝ) : RealCoords (n+1) :=
    Fin.cons (c 0*t) (fun i=>z i+c i.succ*t)

def realLineBase {n:ℕ} (c:RealCoords (n+1)) (x:RealCoords (n+1)) : RealCoords n :=
    fun i=>x i.succ-c i.succ/c 0*x 0

theorem realLineParam_reconstruct {n:ℕ} (c:RealCoords (n+1)) (hc:c 0≠0)
    (x:RealCoords (n+1)) :
    realLineParam c (realLineBase c x) (x 0/c 0)=x := by
  funext i
  cases i using Fin.cases
  · simp [realLineParam]; field_simp [hc]
  · simp [realLineParam,realLineBase];ring

theorem realLineParam_continuous {n:ℕ} (c:RealCoords (n+1)) :
    Continuous (fun w:RealCoords n×ℝ=>realLineParam c w.1 w.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simpa [realLineParam] using continuous_const.mul (continuous_snd (X:=RealCoords n) (Y:=ℝ))
  · simpa [realLineParam] using ((continuous_apply _).comp continuous_fst).add (continuous_const.mul (continuous_snd (X:=RealCoords n) (Y:=ℝ)))

end
end R163.Actual
