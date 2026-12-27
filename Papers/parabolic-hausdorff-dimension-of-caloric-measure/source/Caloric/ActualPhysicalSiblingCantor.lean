import Caloric.ActualPhysicalSiblingScale
import Caloric.ActualRenewalPhysicalCantor
import Caloric.ActualBinaryParentEnergy

/-! The two normalized physical points are LITERALLY the source
right endpoints of the two child pieces (not arbitrary points
with only the same distance). Parent word e and final bit i
give the exact signed separation, the center midpoint and the
source physical time scale d=ρ^(2k).
Requires primary Cantor geometry to be actually compiled first.
Source-only pending that exact dependency. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Finset
set_option maxHeartbeats 850000

def actualCantorChild {k:ℕ}(e:Fin k→Bool)(i:Bool):Fin (k+1)→Bool:=
  (actualBinaryWordSplit k).symm (e,i)

theorem actualCantorChild_prefix {k:ℕ}(b ρ:ℝ)(e:Fin k→Bool)(i:Bool):
    cantorPrefix b ρ (actualCantorChild e i)=cantorPrefix b ρ e-b*digit i*ρ^k:=by
  unfold cantorPrefix
  rw [Fin.sum_univ_castSucc]
  have hcast(j:Fin k):actualCantorChild e i j.castSucc=e j:=by
    simp [actualCantorChild,actualBinaryWordSplit]
  have hlast:actualCantorChild e i (Fin.last k)=i:=by
    simp [actualCantorChild,actualBinaryWordSplit]
  simp_rw [hcast]
  rw [hlast]
  simp only [Fin.val_castSucc,Fin.val_last]
  ring

def actualCantorSiblingCenter {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Spatial 1:=
  renewalScalarPoint (cantorPrefix pairWidth ρ e-pairWidth*ρ^k/2)

def actualCantorPhysicalRep {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Spatial 1:=
  renewalScalarPoint (cantorPrefix pairWidth ρ e)

theorem actualCantorPhysicalSibling_eq {k:ℕ}{ρ:ℝ}{d:ℝ≥0}
    (hS:√(d:ℝ)=ρ^k)(e:Fin k→Bool)(i:Bool):
    physicalSiblingPoint d (actualCantorSiblingCenter ρ e) i=
      actualCantorPhysicalRep ρ (actualCantorChild e i):=by
  let L:Spatial 1:=physicalSiblingPoint d (actualCantorSiblingCenter ρ e) i
  let R:Spatial 1:=actualCantorPhysicalRep ρ (actualCantorChild e i)
  change L=R
  rw [←renewalScalarPoint_coord_inverse L,←renewalScalarPoint_coord_inverse R]
  congr 1
  change √(d:ℝ)*pairPoint i 0+(actualCantorSiblingCenter ρ e) 0=
    cantorPrefix pairWidth ρ (actualCantorChild e i)
  rw [hS,pairPoint_coord,actualCantorChild_prefix]
  change ρ^k*pairPointCoord i+(cantorPrefix pairWidth ρ e-pairWidth*ρ^k/2)=_
  cases i <;> simp [pairPointCoord,pairRightPoint,pairLeftPoint,digit] <;> ring

theorem actualCantorPhysicalSibling_carrier {k:ℕ}{ρ:ℝ}{d:ℝ≥0}
    (hS:√(d:ℝ)=ρ^k)(e:Fin k→Bool):
    physicalSiblingCarrier d (actualCantorSiblingCenter ρ e)=
      {actualCantorPhysicalRep ρ (actualCantorChild e false),
        actualCantorPhysicalRep ρ (actualCantorChild e true)}:=by
  unfold physicalSiblingCarrier
  rw [actualCantorPhysicalSibling_eq hS e false,actualCantorPhysicalSibling_eq hS e true]

/-- Actual scale uses manuscript M, λ_{k+1}=2^{-Mk}. -/
theorem actualCantorPhysicalSibling_source (M k:ℕ)(e:Fin k→Bool)(i:Bool):
    physicalSiblingPoint (renewalYoungestLength (2^(2*M)) 1 k)
      (actualCantorSiblingCenter (((2:ℝ)⁻¹)^M) e) i=
      actualCantorPhysicalRep (((2:ℝ)⁻¹)^M) (actualCantorChild e i):=
  actualCantorPhysicalSibling_eq (renewalSourceYoungestSqrt M k) e i

end Caloric.Actual
