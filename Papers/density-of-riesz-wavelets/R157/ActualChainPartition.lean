import R157.ChainPartition
import R157.ActualTorusErgodicity
namespace R157
open Function Set
noncomputable section
variable {d:ℕ}
theorem integerFreq_injective (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M):Injective (integerFreq M):=by
  intro x y h
  apply latticeVec_injective
  apply A.injective
  rw [←integerFreq_lattice A M hA,←integerFreq_lattice A M hA,h]
lemma integerFreq_zero (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ):integerFreq M 0=0:=by
  funext i;simp [integerFreq]

/-- The chain partition of the actual affine scale/translation index for
every expansive integer matrix. -/
def actualIntegerChainEquiv (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A):ChainCoordinates (integerFreq M)≃ℤ×ZVec (d+1):=
  actualChainEquiv (integerFreq M) (integerFreq_injective A M hA) (integerFreq_zero M)
    (fun k hk=>integerFreq_eventually_not_range A M hA hexp hk)
end
end R157
