import R407.ActualAmplifiedOrbit
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {Γ K:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
variable {N:Type*} [Fintype N] {n l:ℕ}
variable (ι:Fin n↪Γ) (κ:Fin l↪K) (S:N→Set (RealMat d))
variable (hm:∀k,MeasurableSet (S k))

def amplifiedSimpleOp (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) :
    ampHilbert (Γ:=Γ) (K:=K) D→L[ℂ]ampHilbert (Γ:=Γ) (K:=K) D :=
  conjugateOperator (ampCoordinateIso (Γ:=Γ) (K:=K) D hD).symm
    (simpleBlockOp D hD (ι.prodMap κ) S hm A)

def amplifiedSimpleTraceNorm (p:ℝ) (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) : ℝ :=
  finiteOrbitTracePNorm (Γ:=Γ×K) D hD p
    (conjugateOperator (ampCoordinateIso (Γ:=Γ) (K:=K) D hD) (amplifiedSimpleOp D hD ι κ S hm A))

/-- The preceding actual product-label representation is, after true
measure-preserving Hilbert coordinate rearrangement, exactly the ordinary
finite matrix amplification with an untouched multiplicity label. Its
unnormalized actual trace norm on finite fields is therefore precisely
the amplified Schatten integral, with no multiplicity factor. -/
theorem amplifiedSimpleTraceNorm_eq (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    {p:ℝ}(hp:0<p) (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    amplifiedSimpleTraceNorm D hD ι κ S hm p A=actualSimpleSchatten volume S A p := by
  unfold amplifiedSimpleTraceNorm amplifiedSimpleOp
  rw [conjugate_symm]
  exact actual_simpleBlock_pnorm_general D hD (ι.prodMap κ) S hm hS A hp hSD hSf

theorem actual_amplified_simple_schur_bound (m:Γ→ℂ) {p C:ℝ} (hp:0<p) (hC:0≤C)
    (hSchur:∀(A:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤C*finiteSchatten p A)
    (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    (hS:Pairwise (fun a b=>Disjoint (S a) (S b))) (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    amplifiedSimpleTraceNorm D hD ι κ S hm p (fun k=>schurAmplify m ι (A k))≤
      C*amplifiedSimpleTraceNorm D hD ι κ S hm p A := by
  rw [amplifiedSimpleTraceNorm_eq D hD ι κ S hm _ hp hS hSD hSf,
    amplifiedSimpleTraceNorm_eq D hD ι κ S hm _ hp hS hSD hSf]
  rw [actualSimpleSchatten_eq volume S _ hp hS hm hSf,actualSimpleSchatten_eq volume S _ hp hS hm hSf]
  have hpow : ∑k,(volume (S k)).toReal*(finiteSchatten p (schurAmplify m ι (A k)))^p ≤
      C^p * ∑k,(volume (S k)).toReal*(finiteSchatten p (A k))^p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have h1:=Real.rpow_le_rpow (finiteSchatten_nonneg p _) (hSchur (A k)) hp.le
    rw [Real.mul_rpow hC (finiteSchatten_nonneg p _)] at h1
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
  have hsum:0≤∑k,(volume (S k)).toReal*(finiteSchatten p (A k))^p :=
    Finset.sum_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))
  have h0:0≤∑k,(volume (S k)).toReal*(finiteSchatten p (schurAmplify m ι (A k)))^p :=
    Finset.sum_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))
  have h2:=Real.rpow_le_rpow h0 hpow (by positivity :0≤1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum,←Real.rpow_mul hC,
    show p*(1/p)=1 by field_simp,Real.rpow_one] at h2
  exact h2

end
end R407
