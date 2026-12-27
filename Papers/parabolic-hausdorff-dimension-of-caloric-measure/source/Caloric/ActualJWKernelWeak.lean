import Caloric.ActualJWLogEnergy
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic

/-! Genuine lower semicontinuity of the extended normalized logarithmic
energy under weak probability convergence. The diagonal infinity is
included by increasing continuous truncated kernels. Probability
product continuity is Mathlib's actual theorem; monotone convergence
and Fubini connect the exact original double integral to this weak
topology. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

section Kernel
variable {X:Type*} [MetricSpace X]

def jwLogTruncated (m:ℕ) (z:X×X) : ℝ≥0 :=
  Real.toNNReal (-Real.log (max (dist z.1 z.2) (Real.exp (-(m:ℝ)))))

theorem jwLogTruncated_continuous (m:ℕ) : Continuous (jwLogTruncated (X:=X) m) := by
  have h : Continuous (fun z:X×X=>max (dist z.1 z.2) (Real.exp (-(m:ℝ)))) :=
    (continuous_fst.dist continuous_snd).max continuous_const
  exact continuous_real_toNNReal.comp (h.log (fun z=>(lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne')).neg

theorem jwLogTruncated_mono : Monotone (fun m:ℕ=>(jwLogTruncated (X:=X) m)) := by
  intro m n h z
  unfold jwLogTruncated
  apply Real.toNNReal_mono
  apply neg_le_neg
  apply Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
  apply max_le_max le_rfl
  exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h : (m:ℝ)≤n))

theorem jwLogTruncated_diag (m:ℕ) (x:X) :
    (jwLogTruncated m (x,x):ℝ≥0∞)=(m:ℝ≥0∞) := by
  simp [jwLogTruncated,max_eq_right (Real.exp_pos (-(m:ℝ))).le,Real.log_exp]

theorem jwLogKernel_eq_iSup_truncated (z:X×X) :
    jwLogKernel z.1 z.2=⨆m:ℕ,(jwLogTruncated m z:ℝ≥0∞) := by
  rcases z with ⟨x,y⟩
  by_cases hxy:x=y
  · subst y
    simp [jwLogKernel,jwLogTruncated_diag,ENNReal.iSup_natCast]
  have hd:0<dist x y:=dist_pos.mpr hxy
  rw [jwLogKernel,if_neg hxy]
  apply le_antisymm
  · have ht:Tendsto (fun m:ℕ=>Real.exp (-(m:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    obtain ⟨m,hm⟩:=(ht.eventually (Iio_mem_nhds hd)).exists
    refine le_iSup_of_le m ?_
    simp [jwLogTruncated,max_eq_left hm.le,ENNReal.ofNNReal_toNNReal,ENNReal.ofReal_max]
  · apply iSup_le
    intro m
    have hlog:=Real.log_le_log hd (le_max_left (dist x y) (Real.exp (-(m:ℝ))))
    unfold jwLogTruncated
    rw [ENNReal.ofNNReal_toNNReal]
    exact ENNReal.ofReal_le_ofReal ((neg_le_neg hlog).trans (le_max_right _ _))

end Kernel

section Measure
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem jwLogKernel_joint_measurable :
    Measurable (fun z:X×X=>jwLogKernel z.1 z.2) := by
  simp_rw [jwLogKernel_eq_iSup_truncated]
  exact Measurable.iSup fun m=>(jwLogTruncated_continuous (X:=X) m).measurable.coe_nnreal_ennreal

theorem jwLogEnergy_prod (μ:Measure X) [IsFiniteMeasure μ] :
    jwLogEnergy μ=∫⁻ z,jwLogKernel z.1 z.2 ∂μ.prod μ := by
  unfold jwLogEnergy jwLogPotential
  exact (lintegral_prod _ jwLogKernel_joint_measurable.aemeasurable).symm

theorem jwLogEnergy_iSup (μ:Measure X) [IsFiniteMeasure μ] :
    jwLogEnergy μ=⨆m:ℕ,∫⁻z,(jwLogTruncated m z:ℝ≥0∞)∂μ.prod μ := by
  rw [jwLogEnergy_prod]
  simp_rw [jwLogKernel_eq_iSup_truncated]
  rw [lintegral_iSup
    (fun m=>(jwLogTruncated_continuous (X:=X) m).measurable.coe_nnreal_ennreal)]
  intro m n h z
  exact ENNReal.coe_le_coe.mpr (jwLogTruncated_mono h z)

theorem jwLogEnergy_probability_lsc [CompactSpace X] :
    LowerSemicontinuous (fun μ:ProbabilityMeasure X=>jwLogEnergy (μ:Measure X)) := by
  simp_rw [jwLogEnergy_iSup]
  apply lowerSemicontinuous_iSup
  intro m
  let f : C(X×X,ℝ≥0) := ⟨jwLogTruncated m,jwLogTruncated_continuous m⟩
  have h:=ProbabilityMeasure.continuous_lintegral_continuousMap f
  have hprod : Continuous (fun μ:ProbabilityMeasure X=>μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (h.comp hprod).lowerSemicontinuous

end Measure

#print axioms jwLogKernel_eq_iSup_truncated
#print axioms jwLogEnergy_prod
#print axioms jwLogEnergy_probability_lsc
end Caloric.Actual
