import R407.ActualLocalCompression
import R407.ActualGeneralCompression
import R407.ActualTracePowerCycle
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma normalized_local_sum_le_trace {I:Type*}[Fintype I] (ι:I↪Γ)
    (A:OrbitOp (Γ:=Γ) D)(hA:0≤A)(hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal *
      ∑i:I,Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),A (normalizedOrbitLocalBasis D hD E hE hEf (ι i))⟫_ℂ)
      ≤localizedTraceWeight D hD A := by
  let S:localizedE d:=⟨E,hE,hEf⟩
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD E hE hEf A hE0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E hE hEf t,A (orbitLocalBasis D hD E hE hEf t)⟫_ℂ)
  change (∑i:I,f (ι i))≤_
  rw [←Finset.sum_map Finset.univ ι f]
  change localTraceSum D hD A S (Finset.univ.map ι)≤_
  exact (le_iSup (localTraceSum D hD A S) _).trans (le_iSup (fun S=>⨆F,localTraceSum D hD A S F) S)

/-- Actual all-p≥1 finite average compression bound, for ALL bounded
operators in the true spatial VN. Both nonselfadjoint sides are genuine
CFC trace powers; equality follows from the proved trace cycle. -/
theorem actual_local_compression_trace_budget {I:Type*}[Fintype I] (ι:I↪Γ)
    (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p)≤
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let v:=fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  let a:= (volume (D∩E)).toReal*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p
  let b:= (volume (D∩E)).toReal*∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ
  let c:= (volume (D∩E)).toReal*∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ
  have ha:0≤a:=mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
  have hb:0≤b:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad B hB _))
  have hc:0≤c:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad C hC _))
  have h:=actual_general_compression_budget v (normalizedOrbitLocalBasis_orthonormal D hD E hE hEf ι hE0) T hp
  change 2*(finiteSchatten p (localAverageCompression D hD E hE hEf ι T))^p≤
    (∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ)+(∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ) at h
  have h2:2*a≤b+c:=by
    have he:=mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a:=volume (D∩E)))
    unfold a b c
    linarith only [he]
  have h3:(2:ℝ≥0∞)*ENNReal.ofReal a≤localizedTraceWeight D hD B+localizedTraceWeight D hD C := by
    have ht:=ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add hb hc] at ht
    exact ht.trans (add_le_add (normalized_local_sum_le_trace D hD E hE hEf ι B hB hE0)
      (normalized_local_sum_le_trace D hD E hE hEf ι C hC hE0))
  have h4:localizedTraceWeight D hD B=localizedTraceWeight D hD C :=
    localizedTraceWeight_power_cycle D hD T hT (show 0<p/2 by linarith)
  rw [←h4,←two_mul] at h3
  exact (ENNReal.mul_le_mul_left (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠∞)).mp h3
end
end R407
