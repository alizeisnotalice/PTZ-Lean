import R157.HardyOrdinaryCompletion
import Mathlib.Data.Finset.Max
namespace R157
open Metric Set Matrix Finset
open scoped lp
noncomputable section
variable {d m n:ℕ}{A:Aut (d+1)}
/-- The integer-valued defects on the actual closed disk have a
maximum, attained at a literal point of the disk. No continuity of
the rank function is required: its range is finite. -/
lemma actual_Hardy_max_defect (P:HardyMatrixData m n):
    ∃z0∈closedBall (0:ℂ) 1,∀z∈closedBall (0:ℂ) 1,
      m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank ≤
      m-(coronaMatrixOfOperator (hardySymbol P.coeff z0)).rank:=by
  classical
  let f:=fun z:ℂ=>m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank
  let S:Finset ℕ:=(Finset.range (m+1)).filter (fun k=>∃z∈closedBall (0:ℂ) 1,k=f z)
  have hMem:∀z∈closedBall (0:ℂ) 1,f z∈S:=by
    intro z hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by unfold f;omega),z,hz,rfl⟩
  have hNe:S.Nonempty:=⟨f 0,hMem 0 (mem_closedBall_self zero_le_one)⟩
  obtain ⟨_,z0,hz0,hVal⟩:=Finset.mem_filter.mp (Finset.max'_mem S hNe)
  refine ⟨z0,hz0,?_⟩
  intro z hz
  have h:=Finset.le_max' S (f z) (hMem z hz)
  change f z≤f z0
  rwa [hVal] at h

/-- Exact literal max formula and attainment of the ordinary
completion minimum. The added columns may simultaneously be
polynomial and arbitrarily small in the actual Hilbert tuple norm. -/
theorem actual_source_Hardy_completion_minimum (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)
    (hP:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1)):
    ∃z0∈closedBall (0:ℂ) 1,
      let k:=m-(coronaMatrixOfOperator (hardySymbol P.coeff z0)).rank
      (∀z∈closedBall (0:ℂ) 1,m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank≤k) ∧
      (∀q:ℕ,(∃Q:HardyMatrixData m q,SourceHardyFrame R (appendHardyData P Q))↔k≤q) ∧
      (∀η:ℝ,0<η→∃Q:HardyMatrixData m k,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
        ‖hardyDataToLp Q‖<η∧SourceHardyFrame R (appendHardyData P Q)):=by
  obtain ⟨z0,hz0,hM⟩:=actual_Hardy_max_defect P
  refine ⟨z0,hz0,hM,?_ ,?_⟩
  · intro q
    rw [actual_source_Hardy_completion_iff R M hA hexp P hP]
    exact ⟨fun h=>h z0 hz0,fun h z hz=>(hM z hz).trans h⟩
  · intro η hη
    exact actual_source_Hardy_completion_small_polynomial R M hA hexp P hP hM hη
end
end R157
