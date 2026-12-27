import Caloric.ActualHeatCutIBP

/-! Actual fundamental distribution for the zero-extended physical
Gaussian: (Δ−∂t)W=−δ₀. Proof via positive-time smooth cutoff, the
verified Brownian heat trace, and dominated convergence. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory ENNReal NNReal
namespace Caloric.Actual
open Set Filter Real MeasureTheory

theorem physicalKernel_cut_trace {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ε : ℝ} (hε : 0<ε) :
    (∫ z,physicalKernel z*φ z*deriv (positiveTimeCut ε) z.2)=
      ∫ t,deriv (positiveTimeCut ε) t*actualHeatTrace φ (Real.toNNReal t) := by
  have hdχ : Continuous (deriv (positiveTimeCut ε)) :=
    (positiveTimeCut_contDiff.of_le (show (1:WithTop ℕ∞)≤↑(⊤:ℕ∞) by norm_num)).continuous_deriv
      (by norm_num)
  let q (z : OrdinaryST n) := φ z*deriv (positiveTimeCut ε) z.2
  have hq : Continuous q := hφ.mul (hdχ.comp continuous_snd)
  have hqc : HasCompactSupport q := hφc.mul_right
  let f (z : OrdinaryST n) := physicalKernel z*φ z*deriv (positiveTimeCut ε) z.2
  have hf : Integrable f := by
    convert physical_heat_compact_integrable ((0,0):OrdinaryST n) hq hqc using 1
    funext z;simp [f,q,physicalKernel,shiftedPhysicalHeat,mul_assoc]
  change (∫ z,f z ∂(volume : Measure (Spatial n)).prod (volume : Measure ℝ))=_
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    by_cases ht:0<t
    · let u : ℝ≥0 := ⟨t,ht.le⟩
      have hu : 0<u := ht
      have he : (Real.toNNReal t)=u := NNReal.eq (Real.coe_toNNReal t ht.le)
      change (∫ x : Spatial n,f (x,t))=deriv (positiveTimeCut ε) t*actualHeatTrace φ (Real.toNNReal t)
      rw [he,actualHeatTrace_eq_integral φ hφ.measurable hu]
      have h' : (u:ℝ)=t := rfl
      rw [h']
      change (∫ x : Spatial n,heatKernel x t*φ (x,t)*deriv (positiveTimeCut ε) t)=_
      rw [integral_mul_const,mul_comm]
    · have hcut := positiveTimeCut_deriv_off hε (t:=t) (fun h=>ht (hε.trans_le h.1))
      simp [f,hcut])

theorem physicalKernel_cut_adjoint_limit {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun j : ℕ=>∫ z,physicalKernel z*physAdjoint φ z*
      positiveTimeCut (actualTimeSequence j) z.2)
      atTop (𝓝 (∫ z,physicalKernel z*physAdjoint φ z)) := by
  have hi : Integrable (fun z=>physicalKernel z*physAdjoint φ z) := by
    convert physical_heat_compact_integrable ((0,0):OrdinaryST n)
      (physAdjoint_continuous hφ) (physAdjoint_compact hφc) using 1
    funext z;simp [physicalKernel,shiftedPhysicalHeat]
  apply tendsto_integral_filter_of_dominated_convergence (fun z=>‖physicalKernel z*physAdjoint φ z‖)
  · exact Eventually.of_forall (fun j=>by
      have hW : Measurable (@physicalKernel n) := heatKernel_measurable
      exact ((hW.mul (physAdjoint_continuous hφ).measurable).mul
        ((positiveTimeGraph_contDiff n (actualTimeSequence j)).continuous.measurable)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun j=>ae_of_all _ (fun z=>by
      rw [norm_mul,Real.norm_of_nonneg (positiveTimeCut_range _ _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (positiveTimeCut_range _ _).2))
  · exact hi.norm
  · exact ae_of_all _ (fun z=>by
      by_cases ht:0<z.2
      · have hεev : ∀ᶠ j : ℕ in atTop,actualTimeSequence j<z.2/2 :=
          actualTimeSequence_tendsto.eventually_lt_const (by positivity)
        have he : (fun j : ℕ=>physicalKernel z*physAdjoint φ z*
            positiveTimeCut (actualTimeSequence j) z.2)=ᶠ[atTop]
          (fun _=>physicalKernel z*physAdjoint φ z) := by
          filter_upwards [hεev] with j hj
          rw [positiveTimeCut_one (actualTimeSequence_pos j) (by linarith),mul_one]
        exact tendsto_const_nhds.congr' he.symm
      · have hW : physicalKernel z=0 := by simp [physicalKernel,heatKernel,ht]
        simp [hW])

/-- Literal fundamental solution distribution, on all true C²
compactly supported physical test functions. -/
theorem actual_heat_fundamental {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ z,physicalKernel z*physAdjoint φ z)=-φ 0 := by
  have hL := physicalKernel_cut_adjoint_limit hφ hφc
  have hR := (actual_heat_trace_cut_limit hφ.continuous hφc).neg
  have he : (fun j : ℕ=>∫ z,physicalKernel z*physAdjoint φ z*
      positiveTimeCut (actualTimeSequence j) z.2)=
      (fun j : ℕ=>-(∫ t,deriv (positiveTimeCut (actualTimeSequence j)) t*
        actualHeatTrace φ (Real.toNNReal t))) := by
    funext j
    rw [positiveHeat_cutoff_identity hφ hφc (actualTimeSequence_pos j),
      physicalKernel_cut_trace hφ.continuous hφc (actualTimeSequence_pos j)]
  rw [he] at hL
  exact tendsto_nhds_unique hL hR

end Caloric.Actual
