import R466.ActualSigns
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Lemma 3.1 (actual measure-theoretic random-sign localization).
First all analytic inequalities in the genuine real integrals, then
the geometric mass estimate, with arbitrary finite families. -/
namespace R466
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def kernelAmplitude {ι X:Type*} (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X) : ℝ := ‖v i x‖^q

def amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>kernelAmplitude q v i x)

def amplitudeSum {ι X:Type*} [Fintype ι] (q:ℝ) (v:ι→X→ℂ) (x:X):ℝ :=
  ∑ i:ι,kernelAmplitude q v i x

theorem amplitude_nonneg {ι X:Type*} (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X):0≤kernelAmplitude q v i x:=
  Real.rpow_nonneg (norm_nonneg _) _

theorem amplitude_le_max {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X):
    kernelAmplitude q v i x≤amplitudeMax q v x :=
  Finset.le_sup' (fun j=>kernelAmplitude q v j x) (Finset.mem_univ i)

theorem amplitudeMax_nonneg {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):
    0≤amplitudeMax q v x:=
  (amplitude_nonneg q v (Classical.arbitrary ι) x).trans (amplitude_le_max q v _ x)

theorem amplitudeMax_le_sum {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):
    amplitudeMax q v x≤amplitudeSum q v x := by
  unfold amplitudeMax amplitudeSum
  apply Finset.sup'_le
  intro i hi
  exact Finset.single_le_sum (fun j _=>amplitude_nonneg q v j x) hi

theorem actual_pointwise_localization {ι X:Type*} [Fintype ι] [Nonempty ι]
    (v:ι→X→ℂ) {q:ℝ} (hq:0<q) (hq2:q<2) (x:X) :
    signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q) ≤
      (amplitudeMax q v x)^(1-q/2)*(amplitudeSum q v x)^(q/2) := by
  let M:=amplitudeMax q v x
  let W:=amplitudeSum q v x
  have hM:0≤M:=amplitudeMax_nonneg q v x
  have hW:0≤W:=hM.trans (amplitudeMax_le_sum q v x)
  have hq2p:0<q/2:=by positivity
  have hβ:0<1-q/2:=by linarith
  have hγ:0≤2/q-1:=by rw [sub_nonneg,le_div_iff₀ hq,one_mul];linarith
  have hsum: ∑ i:ι,‖v i x‖^2≤M^(2/q-1)*W := by
    unfold W amplitudeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let u:=kernelAmplitude q v i x
    have hu:0≤u:=amplitude_nonneg q v i x
    have hle:u≤M:=amplitude_le_max q v i x
    have he:‖v i x‖^2=u^(2/q) := by
      unfold u kernelAmplitude
      rw [←Real.rpow_mul (norm_nonneg _),←Real.rpow_natCast]
      congr 1
      field_simp
    rw [he,show 2/q=(2/q-1)+1 by ring,Real.rpow_add_one' hu (by linarith)]
    rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu hle hγ) hu
  calc
    _≤(∑ i:ι,‖v i x‖^2)^(q/2):=signAverage_subquadratic _ hq hq2.le
    _≤(M^(2/q-1)*W)^(q/2):=Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) hsum hq2p.le
    _=M^(1-q/2)*W^(q/2):=by
      rw [Real.mul_rpow (Real.rpow_nonneg hM _) hW,←Real.rpow_mul hM]
      congr 2
      field_simp

theorem measurable_amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (q:ℝ) (v:ι→X→ℂ) (hv:∀ i,Measurable (v i)) : Measurable (amplitudeMax q v) := by
  convert Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
    (f:=kernelAmplitude q v) (fun i _=>(hv i).norm.pow_const q) using 1
  funext x
  exact (Finset.sup'_apply _ _ _).symm

theorem integrable_amplitudeSum {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (q:ℝ) (v:ι→X→ℂ) (hv:∀ i,Integrable (kernelAmplitude q v i) μ) :
    Integrable (amplitudeSum q v) μ :=
  integrable_finset_sum _ (fun i _=>hv i)

theorem integrable_amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (q:ℝ) (v:ι→X→ℂ)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,Integrable (kernelAmplitude q v i) μ) :
    Integrable (amplitudeMax q v) μ := by
  apply (integrable_amplitudeSum μ q v hv).mono' (measurable_amplitudeMax q v hm).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (amplitudeMax_nonneg q v x)];exact amplitudeMax_le_sum q v x)

/-- Genuine mixed-power Hölder bound for nonnegative integrable functions.
No finite ambient total mass assumption. -/
theorem actual_mixed_power_integral {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (M W:X→ℝ) (hM:Integrable M μ) (hW:Integrable W μ)
    (hMn:∀ x,0≤M x) (hWn:∀ x,0≤W x)
    {α β:ℝ} (ha:0<α) (hb:0<β) (hab:α+β=1) :
    Integrable (fun x=>M x^β * W x^α) μ ∧
    (∫ x,M x^β*W x^α ∂μ)≤(∫ x,M x ∂μ)^β*(∫ x,W x ∂μ)^α := by
  have ha1:α<1:=by linarith
  have hb1:β<1:=by linarith
  have hbr: (1/β : ℝ).HolderConjugate (1/α) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hb).mpr hb1,?_⟩
    field_simp
    linarith
  have hMp:MemLp (fun x=>M x^β) (ENNReal.ofReal (1/β)) μ:=by
    apply (integrable_norm_rpow_iff ((hM.aestronglyMeasurable.aemeasurable.pow_const β).aestronglyMeasurable)
      (show ENNReal.ofReal (1/β)≠0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    convert hM using 1
    funext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hMn x) _),←Real.rpow_mul (hMn x),show β*(1/β)=1 by field_simp,Real.rpow_one]
  have hWp:MemLp (fun x=>W x^α) (ENNReal.ofReal (1/α)) μ:=by
    apply (integrable_norm_rpow_iff ((hW.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable)
      (show ENNReal.ofReal (1/α)≠0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    convert hW using 1
    funext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hWn x) _),←Real.rpow_mul (hWn x),show α*(1/α)=1 by field_simp,Real.rpow_one]
  have hI:Integrable (fun x=>M x^β * W x^α) μ:=by
    apply ((hM.const_mul β).add (hW.const_mul α)).mono' (hMp.1.mul hWp.1)
    exact ae_of_all _ (fun x=>by
      change ‖M x^β * W x^α‖≤β*M x+α*W x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hMn x) _) (Real.rpow_nonneg (hWn x) _))]
      exact Real.geom_mean_le_arith_mean2_weighted hb.le ha.le (hMn x) (hWn x) (by linarith))
  refine ⟨hI,?_⟩
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg hbr (ae_of_all _ (fun x=>Real.rpow_nonneg (hMn x) β))
    (ae_of_all _ (fun x=>Real.rpow_nonneg (hWn x) α)) hMp hWp
  have heM:∀ x,(M x^β)^(1/β)=M x:=by intro x;rw [←Real.rpow_mul (hMn x),show β*(1/β)=1 by field_simp,Real.rpow_one]
  have heW:∀ x,(W x^α)^(1/α)=W x:=by intro x;rw [←Real.rpow_mul (hWn x),show α*(1/α)=1 by field_simp,Real.rpow_one]
  simpa only [heM,heW,one_div_div,div_one] using H

end
end R466
