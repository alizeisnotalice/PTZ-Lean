import Caloric.ActualRenewalStaticBaseRay
import Caloric.ActualRenewalComparisonSupport

/-! Concrete physical source child group geometry. The canonical
conditional location kernels below must use the actual group,
not the ambient preimage of a total label selector (which can
contain points outside the Cantor carrier). All geometric
requirements for actual continuation and L7/L8 support are now
explicit. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 900000

def renewalLiteralGroup {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Set ℝ:=
  renewalScalarCarrier (renewalPhysicalCantorGroup ρ e)

def renewalLiteralRep {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):ℝ:=
  cantorPrefix ((1/2:ℝ)^18) ρ e

theorem renewalLiteralGroup_measurable {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool):
    MeasurableSet (renewalLiteralGroup ρ e):=
  renewalScalarCarrier_measurable (renewalPhysicalCantorGroup_compact hρ.le hρ1 e).isClosed.measurableSet

theorem renewalLiteralGroup_subset {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):
    renewalLiteralGroup ρ e⊆renewalScalarCarrier (renewalPhysicalCantor ρ):=by
  intro x hx
  change renewalScalarPoint x∈renewalPhysicalCantorGroup ρ e at hx
  change renewalScalarPoint x∈renewalPhysicalCantor ρ
  rw [renewalPhysicalCantor_partition (k:=k)]
  exact mem_iUnion.mpr ⟨e,hx⟩

theorem renewalLiteralGroup_cover {k:ℕ}(ρ:ℝ):
    renewalScalarCarrier (renewalPhysicalCantor ρ)=⋃e:Fin k→Bool,renewalLiteralGroup ρ e:=by
  ext x
  change renewalScalarPoint x∈renewalPhysicalCantor ρ↔_
  rw [renewalPhysicalCantor_partition (k:=k),mem_iUnion,mem_iUnion]
  rfl

theorem renewalLiteralGroup_disjoint {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1)):Pairwise (Disjoint on renewalLiteralGroup (k:=k) ρ):=by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp (renewalPhysicalCantorGroup_pairwise_disjoint hρ hρ3 hd hij) hx hy

theorem renewalLiteralRep_mem {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool):
    renewalLiteralRep ρ e∈renewalLiteralGroup ρ e:=by
  change renewalScalarPoint (renewalLiteralRep ρ e)∈renewalPhysicalCantorGroup ρ e
  rw [renewalPhysicalCantorGroup,renewalScalarPoint_image_coord,renewalScalarPoint_coordinate]
  exact actualCantorPrefix_mem hρ.le hρ1 _ e

theorem renewalLiteralGroup_normalized {k:ℕ}{ρ:ℝ}(hρ:0<ρ)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))(e:Fin k→Bool){x:ℝ}(hx:x∈renewalLiteralGroup ρ e):
    (√(d:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ e:=by
  have hS:√(d:ℝ)≠0:=by rw [hd]; exact (pow_pos hρ _).ne'
  rw [←renewalNormalizedCarrier_group_eq hρ hd e]
  change √(d:ℝ)•((√(d:ℝ))⁻¹•renewalScalarPoint x)∈renewalPhysicalCantorGroup ρ e
  rw [smul_smul,mul_inv_cancel₀ hS,one_smul]
  exact hx

/-- The actual group is an exact fiber of the normalized total
label map only RELATIVE to the original spatial carrier. -/
theorem renewalLiteralGroup_label_relative {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))(e:Fin k→Bool):
    renewalLiteralGroup ρ e=renewalScalarCarrier (renewalPhysicalCantor ρ)∩
      (renewalPhysicalCantorLabel (k:=k) ρ d) ⁻¹' {e}:=by
  ext x
  constructor
  · intro hx
    exact ⟨renewalLiteralGroup_subset ρ e hx,
      renewalPhysicalCantorLabel_eq hρ hρ3 hd e hx⟩
  · rintro ⟨hx,hLabel⟩
    rw [renewalLiteralGroup_cover (k:=k)] at hx
    obtain ⟨f,hf⟩:=mem_iUnion.mp hx
    have he:renewalPhysicalCantorLabel ρ d x=f:=renewalPhysicalCantorLabel_eq hρ hρ3 hd f hf
    have hEq:f=e:=he.symm.trans hLabel
    rwa [hEq] at hf

theorem renewalLiteralGroup_parent {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    renewalLiteralGroup ρ e⊆renewalLiteralGroup ρ (fun j:Fin k=>e j.castSucc):=by
  intro x hx
  change renewalScalarPoint x∈renewalPhysicalCantorGroup ρ e at hx
  change renewalScalarPoint x∈renewalPhysicalCantorGroup ρ (fun j:Fin k=>e j.castSucc)
  rw [renewalPhysicalCantorGroup,renewalScalarPoint_image_coord,renewalScalarPoint_coordinate] at hx ⊢
  obtain ⟨u,hu,hx⟩:=hx
  exact ⟨u,fun j=>hu j.castSucc,hx⟩

/-- True physical group labels coarsen by dropping the last
digit, on the whole carrier; no assumption outside it. -/
theorem renewalPhysicalCantorLabel_parent {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d D:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))(hD:√(D:ℝ)=ρ^k)
    {x:ℝ}(hx:x∈renewalScalarCarrier (renewalPhysicalCantor ρ)):
    renewalPhysicalCantorLabel (k:=k) ρ d x=
      fun j:Fin k=>(renewalPhysicalCantorLabel (k:=k+1) ρ D x) j.castSucc:=by
  rw [renewalLiteralGroup_cover (k:=k+1)] at hx
  obtain ⟨e,he⟩:=mem_iUnion.mp hx
  rw [renewalPhysicalCantorLabel_eq hρ hρ3 hD e he,
    renewalPhysicalCantorLabel_eq hρ hρ3 hd (fun j:Fin k=>e j.castSucc) (renewalLiteralGroup_parent ρ e he)]

end Caloric.Actual
