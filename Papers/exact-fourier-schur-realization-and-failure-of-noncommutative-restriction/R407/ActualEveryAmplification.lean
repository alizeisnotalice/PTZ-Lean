import R407.ActualAmplifiedNorm
import Mathlib.Data.ZMod.Basic
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable {N:Type*} [Fintype N] {n l:ℕ} [NeZero l]
variable (ι:Fin n↪Γ) (S:N→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))

abbrev AmpCyclic (l:ℕ) := Multiplicative (ZMod l)
local instance : MeasurableSpace (AmpCyclic l) := ⊤
local instance : MeasurableSingletonClass (AmpCyclic l) := ⟨fun _=>trivial⟩
local instance : TopologicalSpace (AmpCyclic l) := ⊥
local instance : DiscreteTopology (AmpCyclic l) := ⟨rfl⟩
local instance : BorelSpace (AmpCyclic l) := ⟨borel_eq_top_of_discrete.symm⟩

def ampCyclicEquiv : Fin l≃AmpCyclic l := (ZMod.finEquiv l).toEquiv.trans Multiplicative.ofAdd

/-- Literal actual operator norm in each positive finite matrix dimension.
The cyclic labeling is only a bookkeeping permutation of its l indices. -/
def everyAmplifiedSimplePNorm (p:ℝ) (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ) : ℝ :=
  amplifiedSimpleTraceNorm D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm p A

theorem everyAmplifiedSimplePNorm_eq (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    {p:ℝ}(hp:0<p) (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    everyAmplifiedSimplePNorm D hD ι S hm p A=actualSimpleSchatten volume S A p :=
  amplifiedSimpleTraceNorm_eq D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm A hp hS hSD hSf

theorem everyAmplifiedSimplePNorm_schur (m:Γ→ℂ) {p C:ℝ}(hp:0<p)(hC:0≤C)
    (hSchur:∀A:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ,
      finiteSchatten p (schurAmplify m ι A)≤C*finiteSchatten p A)
    (A:N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ)
    (hS:Pairwise (fun a b=>Disjoint (S a) (S b))) (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    everyAmplifiedSimplePNorm D hD ι S hm p (fun k=>schurAmplify m ι (A k))≤
      C*everyAmplifiedSimplePNorm D hD ι S hm p A :=
  actual_amplified_simple_schur_bound D hD ι (ampCyclicEquiv (l:=l)).toEmbedding S hm m hp hC hSchur A hS hSD hSf

end
end R407
