import Caloric.ActualJWStoppingState
import Caloric.ActualJWGridInclusion
import Caloric.ActualJWCapacityScaledContent
/-! Genuine compact disk configurations and actual capacity
normalization in Euclidean coordinates. The physical minimum mesh
is built into the affine chart, and the normalized half-square
has diameter at most one. Thus the disk radius chosen from the
actual compact logarithmic capacity is strictly inside the selected
ownership square. Source-only. -/
noncomputable section
open scoped Classical NNReal ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

theorem actualDisk_isCompact (Q:JWGridSquare N)(r:ℝ):IsCompact (Q.actualDisk r):=by
  let e:PlaneParam 2≃ₜ (Fin 2→ℝ):=PiLp.homeomorph 2 (fun _:Fin 2=>ℝ)
  have h:Q.actualDisk r=e '' closedBall (WithLp.toLp 2 Q.center) r:=by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 x,?_ ,rfl⟩
      rw [mem_closedBall,dist_eq_norm]
      exact hx
    · rintro ⟨z,hz,rfl⟩
      rw [mem_closedBall,dist_eq_norm] at hz
      exact hz
  rw [h]
  exact (isCompact_closedBall (WithLp.toLp 2 Q.center) r).image e.continuous

theorem closedSquare_isCompact (Q:JWGridSquare N)(k:ℕ):
    IsCompact (Q.closedSquare k):=by
  have h:Q.closedSquare k=Icc (Q.lower k) (Q.upper k):=by
    ext x
    rw [mem_closedSquare_iff,mem_Icc]
    change (∀i:Fin 2,Q.lower k i≤x i∧x i≤Q.upper k i)↔
      (∀i:Fin 2,Q.lower k i≤x i)∧∀i:Fin 2,x i≤Q.upper k i
    exact forall_and
  rw [h]
  exact isCompact_Icc

theorem obstacle_isCompact (S:Finset (JWGridSquare N))(r:JWGridSquare N→ℝ):
    IsCompact (obstacle S r):=by
  unfold obstacle
  exact S.finite_toSet.isCompact_biUnion (fun Q _=>Q.actualDisk_isCompact (r Q))

/-- Euclidean physical coordinates for the minimum grid chart. -/
def physicalPoint (N:ℕ)(x:Fin 2→ℝ):PlaneParam 2:=
  physicalMesh N • WithLp.toLp 2 x

/-- Divide by twice the ownership side: the compact cell becomes
a true Euclidean half-coordinate unit square. -/
def normalizedPoint (Q:JWGridSquare N)(x:Fin 2→ℝ):PlaneParam 2:=
  (1/(2*(Q.unitSide:ℝ))) • WithLp.toLp 2 (x-Q.lower 0)

theorem physicalPoint_continuous (N:ℕ):Continuous (physicalPoint N):=by
  exact (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).const_smul (physicalMesh N : ℝ)

theorem normalizedPoint_continuous (Q:JWGridSquare N):Continuous Q.normalizedPoint:=by
  exact ((PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp
    (continuous_id.sub continuous_const)).const_smul (1/(2*(Q.unitSide:ℝ)):ℝ)

theorem normalizedPoint_in_half_square (Q:JWGridSquare N){x:Fin 2→ℝ}
    (hx:x∈Q.closedSquare 0):
    ∀i:Fin 2,0≤Q.normalizedPoint x i∧Q.normalizedPoint x i≤1/2:=by
  intro i
  have hh:=(mem_closedSquare_iff Q 0 x).mp hx i
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hD:0<2*(Q.unitSide:ℝ):=by positivity
  have hUpper:x i-Q.lower 0 i≤Q.unitSide:=by
    unfold lower upper at hh
    unfold lower
    push_cast at hh ⊢
    nlinarith [hh.2]
  change 0≤1/(2*(Q.unitSide:ℝ))*(x i-Q.lower 0 i)∧
    1/(2*(Q.unitSide:ℝ))*(x i-Q.lower 0 i)≤1/2
  constructor
  · exact mul_nonneg (div_nonneg zero_le_one hD.le) (sub_nonneg.mpr hh.1)
  · rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hD).mpr (by nlinarith)

theorem physicalPoint_eq_rescaled_normalized (Q:JWGridSquare N)(x:Fin 2→ℝ):
    physicalPoint N x=(2*Q.side) • Q.normalizedPoint x+
      physicalPoint N (Q.lower 0):=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  ext i
  unfold physicalPoint normalizedPoint side
  change physicalMesh N*x i=
    (2*((Q.unitSide:ℝ)*physicalMesh N))*(1/(2*(Q.unitSide:ℝ))*
      (x i-Q.lower 0 i))+physicalMesh N*Q.lower 0 i
  field_simp
  <;> ring

def normalizedCompact (Q:JWGridSquare N)(K:Set (Fin 2→ℝ)):Set (PlaneParam 2):=
  Q.normalizedPoint '' (K∩Q.closedSquare 0)

def physicalCompact (Q:JWGridSquare N)(K:Set (Fin 2→ℝ)):Set (PlaneParam 2):=
  physicalPoint N '' (K∩Q.closedSquare 0)

theorem normalizedCompact_isCompact (Q:JWGridSquare N){K:Set (Fin 2→ℝ)}
    (hK:IsCompact K):IsCompact (Q.normalizedCompact K):=
  (hK.inter_right (Q.closedSquare_isCompact 0).isClosed).image Q.normalizedPoint_continuous

theorem normalizedCompact_half (Q:JWGridSquare N)(K:Set (Fin 2→ℝ)):
    ∀z∈Q.normalizedCompact K,∀i:Fin 2,0≤z i∧z i≤1/2:=by
  rintro z ⟨x,hx,rfl⟩
  exact normalizedPoint_in_half_square Q hx.2

theorem physicalCompact_eq_affine_normalized
    (Q:JWGridSquare N)(K:Set (Fin 2→ℝ)):
    Q.physicalCompact K=
      jwAffineHomeomorph (2*Q.side) (physicalPoint N (Q.lower 0))
        (mul_ne_zero (by norm_num) Q.side_pos.ne') '' Q.normalizedCompact K:=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Q.normalizedPoint x,⟨x,hx,rfl⟩,(physicalPoint_eq_rescaled_normalized Q x).symm⟩
  · rintro ⟨w,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,physicalPoint_eq_rescaled_normalized Q x⟩

theorem physicalCompact_capacity_scale (Q:JWGridSquare N){K:Set (Fin 2→ℝ)}
    (hK:IsCompact K)(hNe:(K∩Q.closedSquare 0).Nonempty)
    (hSmall:2*Q.side≤1):
    jwLogCapacity (Q.physicalCompact K)=
      2*Q.side*jwLogCapacity (Q.normalizedCompact K):=by
  rw [physicalCompact_eq_affine_normalized]
  exact jwLogCapacity_affine_contraction _ (Q.normalizedCompact_isCompact hK)
    (hNe.image Q.normalizedPoint)
    (jw_half_square_diameter (Q.normalizedCompact_half K)) _ _
    (mul_pos (by norm_num) Q.side_pos) hSmall

/-- The genuine chosen capacity disk radius in minimum-grid
coordinates. Physical radius is its product with the mesh. -/
def capacityRadius (Q:JWGridSquare N)(K:Set (Fin 2→ℝ))(A:ℝ):ℝ:=
  jwReplacementRadius (Q.unitSide:ℝ) (jwLogCapacity (Q.normalizedCompact K)) A

theorem capacityRadius_pos_small (Q:JWGridSquare N)(K:Set (Fin 2→ℝ)){A:ℝ}
    (hA:0≤A)(hC:0<jwLogCapacity (Q.normalizedCompact K)):
    0<Q.capacityRadius K A∧Q.capacityRadius K A<(Q.unitSide:ℝ)/2:=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hUp:=jwReplacementRadius_small hs hC.le
    (jwLogCapacity_le_one' (Q.normalizedCompact K)) hA
  exact ⟨jwReplacementRadius_pos hs hC,hUp.trans_lt (by linarith)⟩

end JWGridSquare
#print axioms JWGridSquare.actualDisk_isCompact
#print axioms JWGridSquare.normalizedPoint_in_half_square
#print axioms JWGridSquare.physicalCompact_capacity_scale
#print axioms JWGridSquare.capacityRadius_pos_small
end Caloric.Actual
