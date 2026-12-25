import R407.ActualSimpleBlockP
import R407.ActualBlockTracePGeneral
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable {I K:Type*} [Fintype I] [Fintype K] (ι:I↪Γ)
variable (S:K→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))
variable (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
include hS in
/-- The full actual operator trace norm on every finite disjoint simple
matrix field, all p>0, equals the integrated Schatten expression. -/
theorem actual_simpleBlock_pnorm_general (A:K→Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    finiteOrbitTracePNorm D hD p (simpleBlockOp D hD ι S hm A)=
      actualSimpleSchatten (volume:Measure (RealMat d)) S A p := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let B:K→Matrix I I ℂ:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have hB(k:K):IsSelfAdjoint (B k):=IsSelfAdjoint.star_mul_self (A k)
  have hφB:φ B=star (φ A)*φ A:=by rw [show B=star A*A from rfl,map_mul,map_star]
  have he:cfc f (star (φ A)*φ A)=∑k:K,cfc f
      (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k)) := by
    rw [←hφB]
    change cfc f (simpleBlockOp D hD ι S hm B)=_
    rw [←simpleBlockOp_cfc D hD ι S hm hS B hB f hf hf0]
    unfold simpleBlockOp
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteBlockOp_cfc D hD (S k) (hm k) ι (B k) (hB k) f hf hf0]
    change cfc f (finiteBlockOp D hD (S k) (hm k) ι (star (A k)*A k))=_
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  let V:=fun k:K=>cfc f (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k))
  have hVMem(k:K):V k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    have hM:=finiteBlockOp_mem D hD (S k) (hm k) ι (A k)
    apply tensor_cfc_mem_of_bicommutant
    · exact actual_bicomm_mul _ (tensorVN_star_mem_general D hD _ hM) hM
    · exact IsSelfAdjoint.star_mul_self _
    · exact hf
  have hVPos(k:K):0≤V k := by
    apply cfc_nonneg
    intro x hx
    exact Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) hx) _
  change ((localizedTraceWeight D hD (cfc f (star (φ A)*φ A))).toReal)^(1/p)=_
  rw [he,actual_trace_nonnegative_sum D hD Finset.univ V (fun k _=>hVMem k)
    (fun k _ v=>actual_positive_quad (V k) (hVPos k) v)]
  simp_rw [V,show f=(fun t:ℝ=>t^(p/2)) from rfl,finiteBlock_actual_trace_pow_general D hD _ _ ι _ hp (hSD _) (hSf _)]
  rw [actualSimpleSchatten_eq volume S A hp hS hm hSf]
  congr 1
  rw [ENNReal.toReal_sum (fun k hk=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSf k).ne)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.toReal_mul]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self (A k)).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self (A k)).eigenvalues_nonneg i) _)
  change (ENNReal.ofReal w).toReal*(volume (S k)).toReal=(volume (S k)).toReal*(w^(1/p))^p
  rw [ENNReal.toReal_ofReal hw,←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one,mul_comm]


end
end R407
