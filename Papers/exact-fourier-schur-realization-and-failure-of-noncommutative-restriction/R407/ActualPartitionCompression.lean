import R407.ActualTracePartition
import R407.ActualSimpleBlockPGeneral
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable {I:Type*}[Fintype I](ι:I↪Γ)

lemma normalized_local_sum_eq_traceSum (A:OrbitOp (Γ:=Γ) D)(hA:0≤A)(S:localizedE d)
    (hS0:volume (D∩S.val)≠0):
    ENNReal.ofReal ((volume (D∩S.val)).toReal*∑i:I,
      Complex.re ⟪normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i),
      A (normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i))⟫_ℂ)=
      localTraceSum D hD A S (Finset.univ.map ι) := by
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD S.val S.property.1 S.property.2 A hS0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
    A (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)
  change (∑i:I,f (ι i))=∑t∈Finset.univ.map ι,f t
  rw [Finset.sum_map]

/-- Local trace budget for general finite matrix compression, using the
actual cell trace sum rather than the whole global trace twice. -/
theorem localAverage_double_budget (T:OrbitOp (Γ:=Γ) D)(S:localizedE d)
    (hS0:volume (D∩S.val)≠0){p:ℝ}(hp:1≤p):
    (2:ℝ≥0∞)*ENNReal.ofReal ((volume (D∩S.val)).toReal*
      (finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p)≤
      localTraceSum D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) S (Finset.univ.map ι)+
      localTraceSum D hD (cfc (fun t:ℝ=>t^(p/2)) (T*star T)) S (Finset.univ.map ι) := by
  let v:=fun i=>normalizedOrbitLocalBasis D hD S.val S.property.1 S.property.2 (ι i)
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  let a:= (volume (D∩S.val)).toReal*(finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p
  let b:= (volume (D∩S.val)).toReal*∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ
  let c:= (volume (D∩S.val)).toReal*∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ
  have hb:0≤b:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad B hB _))
  have hc:0≤c:=mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun i _=>actual_positive_quad C hC _))
  have hh:=actual_general_compression_budget v (normalizedOrbitLocalBasis_orthonormal D hD _ _ _ ι hS0) T hp
  change 2*(finiteSchatten p (localAverageCompression D hD S.val S.property.1 S.property.2 ι T))^p≤
    (∑i:I,Complex.re ⟪v i,C (v i)⟫_ℂ)+(∑i:I,Complex.re ⟪v i,B (v i)⟫_ℂ) at hh
  have h2:2*a≤b+c:=by
    have he:=mul_le_mul_of_nonneg_left hh (ENNReal.toReal_nonneg (a:=volume (D∩S.val)))
    unfold a b c
    linarith only [he]
  have ht:=ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add hb hc] at ht
  change (2:ℝ≥0∞)*ENNReal.ofReal a≤ENNReal.ofReal b+ENNReal.ofReal c at ht
  rw [show ENNReal.ofReal b=localTraceSum D hD B S (Finset.univ.map ι) from normalized_local_sum_eq_traceSum D hD ι B hB S hS0,
    show ENNReal.ofReal c=localTraceSum D hD C S (Finset.univ.map ι) from normalized_local_sum_eq_traceSum D hD ι C hC S hS0] at ht
  exact ht

/-- Complete p-power budget for any actual averaging matrix field on
finitely many disjoint physical cells. Null cells can carry arbitrary
matrices, since their true measure contribution is zero. -/
theorem partitionAverage_trace_budget {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))(hSD:∀k,(S k).val⊆D)
    (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (A:K→Matrix I I ℂ)
    (hA:∀k∈J,volume (S k).val≠0→A k=localAverageCompression D hD (S k).val (S k).property.1 (S k).property.2 ι T)
    {p:ℝ}(hp:1≤p):
    (∑k∈J,volume (S k).val*ENNReal.ofReal ((finiteSchatten p (A k))^p))≤
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let B:=cfc (fun t:ℝ=>t^(p/2)) (star T*T)
  let C:=cfc (fun t:ℝ=>t^(p/2)) (T*star T)
  have hB:0≤B:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht) _)
  have hC:0≤C:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg (mul_star_self_nonneg T) ht) _)
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT)
      (IsSelfAdjoint.star_mul_self T) _ (Real.continuous_rpow_const (by linarith))
  have hCm:C∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT))
      (IsSelfAdjoint.mul_star_self T) _ (Real.continuous_rpow_const (by linarith))
  let f k:=volume (S k).val*ENNReal.ofReal ((finiteSchatten p (A k))^p)
  have h1:∀k∈J,(2:ℝ≥0∞)*f k≤localTraceSum D hD B (S k) (Finset.univ.map ι)+
      localTraceSum D hD C (S k) (Finset.univ.map ι) := by
    intro k hk
    by_cases h0:volume (S k).val=0
    · unfold f
      rw [h0,zero_mul,mul_zero]
      exact zero_le _
    · have he:D∩(S k).val=(S k).val:=inter_eq_right.mpr (hSD k)
      have hh:=localAverage_double_budget D hD ι T (S k) (by rwa [he]) hp
      rw [he,←hA k hk h0,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (S k).property.2.ne] at hh
      exact hh
  have h2:(2:ℝ≥0∞)*(∑k∈J,f k)≤localizedTraceWeight D hD B+localizedTraceWeight D hD C := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum h1).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (localTraceSum_partition_le D hD J S hS B hBm hB _)
      (localTraceSum_partition_le D hD J S hS C hCm hC _)
  have h3:localizedTraceWeight D hD B=localizedTraceWeight D hD C:=
    localizedTraceWeight_power_cycle D hD T hT (show 0<p/2 by linarith)
  rw [←h3,←two_mul] at h2
  exact (ENNReal.mul_le_mul_left (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠∞)).mp h2
end
end R407
