import Caloric.ActualSelectionPhysicalStageLaw
import Caloric.ActualSelectionDisplacement
import Caloric.ActualSelectionGauge

/-! Literal same-trajectory closeness of stage and infinite physical
contact points, in the parabolic metric. For the actual continuation
time at most H², a failed R/8 distance test is contained in the actual
post-stop spatial maximum event. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1200000

def selectionElapsed (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j:ℕ)(v:RenewalListSample):ℝ:=
  (renewalInfiniteRunTime B a C v).toReal-(renewalListRunTime B a C j v).toReal

lemma selectionElapsed_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(j:ℕ):Measurable (selectionElapsed B a C j):=
  (ENNReal.measurable_toReal.comp (renewalInfiniteRunTime_measurable hB ha hC)).sub
    (ENNReal.measurable_toReal.comp (renewalListRunTime_joint_measurable hB ha hC j))

lemma selectionElapsed_nonneg {B:ℕ}{a:ℝ≥0}{C:Set (Spatial 1)}(hC:IsClosed C)
    (j:ℕ)(v:RenewalListSample)(hf:renewalInfiniteRunTime B a C v≠⊤):
    0≤selectionElapsed B a C j v:=by
  have hle:renewalListRunTime B a C j v≤renewalInfiniteRunTime B a C v:=by
    rw [renewalInfiniteRunTime,renewalInfiniteExit_eq hC .forward]
    exact le_iSup (fun k:ℕ=>exitTime .forward (renewalListDomain B a v.1 C k) v.2.1 v.2.2) j
  exact sub_nonneg.mpr (ENNReal.toReal_mono hf hle)

lemma physical_spatial_one_norm (x:Spatial 1):‖x‖=|x 0|:=by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

/-- Exact same-path relation after finite stopping. -/
theorem actual_selection_close_path {B:ℕ}{a:ℝ≥0}{C:Set (Spatial 1)}
    (hC:IsClosed C)(j:ℕ)(v:RenewalListSample)(hf:renewalInfiniteRunTime B a C v≠⊤)
    {H R:ℝ}(hH:0<H)(hR:8*H≤R)
    (hd:selectionElapsed B a C j v≤H^2)
    (hS:spatialPathShift (renewalListRunTime B a C j v).toNNReal v.2.2∉
      selectionDisplacementBad ⟨H^2,sq_nonneg H⟩ (R/8)):
    dist (selectionLimitRecord B a C v) (selectionStageRecord B a C j v)≤R/8:=by
  let t:ℝ≥0:=(renewalListRunTime B a C j v).toNNReal
  let T:ℝ≥0:=(renewalInfiniteRunTime B a C v).toNNReal
  have hT0:0≤selectionElapsed B a C j v:=selectionElapsed_nonneg hC j v hf
  have hEq:((T:ℝ)-(t:ℝ))=selectionElapsed B a C j v:=rfl
  have htT:t≤T:=by exact_mod_cast (sub_nonneg.mp (hEq.trans_ge hT0))
  let u:=T-t
  have heu:(u:ℝ)=selectionElapsed B a C j v:=by rw [NNReal.coe_sub htT,hEq]
  have hu:u≤(⟨H^2,sq_nonneg H⟩:ℝ≥0):=by exact_mod_cast (heu.trans_le hd)
  have hTheta: t+u=T:=add_tsub_cancel_of_le htT
  have hSP:|(physicalPos (0:Spatial 1) u (spatialPathShift t v.2.2)) 0|≤R/8:=by
    by_contra! h
    exact hS ⟨u,hu,h⟩
  rw [parabolic_dist]
  apply max_le
  · rw [physical_spatial_one_norm]
    have he:((selectionLimitRecord B a C v).1-(selectionStageRecord B a C j v).1) 0=
        (physicalPos (0:Spatial 1) u (spatialPathShift t v.2.2)) 0:=by
      unfold selectionStageRecord selectionLimitRecord
      change ((v.2.1.1+√(2:ℝ) • v.2.2 T)-(v.2.1.1+√(2:ℝ) • v.2.2 t)) 0=_
      simp [physicalPos,spatialPathShift,hTheta,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
      ring
    rw [he];exact hSP
  · have he:timeValue (selectionLimitRecord B a C v).2-timeValue (selectionStageRecord B a C j v).2=
        selectionElapsed B a C j v:=by
      change (timeValue v.2.1.2+(T:ℝ))-(timeValue v.2.1.2+(t:ℝ))=_
      rw [←hEq];ring
    rw [he,abs_of_nonneg hT0]
    exact (sqrt_le_sqrt hd).trans (by rw [sqrt_sq hH.le];linarith)

end Caloric.Actual
