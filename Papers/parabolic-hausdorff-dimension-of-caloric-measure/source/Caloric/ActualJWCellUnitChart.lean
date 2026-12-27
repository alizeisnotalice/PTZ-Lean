import Caloric.ActualJWStateObstacle
import Caloric.ActualJWLocalUniformParameters
/-! Genuine physical normalization of any compact cell piece to the
actual killed unit disk. Exact affine logarithmic-capacity scaling
and exact chosen disk image, with no assumptions of equality of
capacities or radii in the final receiver. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

def unitCellMap (Q:JWGridSquare N)(R:ℝ)(x:Fin 2→ℝ):PlaneParam 2:=
  (1/(R*Q.side)) • (physicalPoint N x-physicalPoint N Q.center)

theorem unitCellMap_eq (Q:JWGridSquare N){R:ℝ}(hR:0<R)(x:Fin 2→ℝ):
    Q.unitCellMap R x=(1/(R*(Q.unitSide:ℝ))) • WithLp.toLp 2 (x-Q.center):=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hm:=physicalMesh_pos N
  ext i
  unfold unitCellMap physicalPoint side
  change (1/(R*((Q.unitSide:ℝ)*physicalMesh N)))*
    (physicalMesh N*x i-physicalMesh N*Q.center i)=
      (1/(R*(Q.unitSide:ℝ)))*(x i-Q.center i)
  field_simp
  <;> ring

theorem unitCellMap_affine_normalized (Q:JWGridSquare N){R:ℝ}
    (hR:0<R)(x:Fin 2→ℝ):
    Q.unitCellMap R x=(2/R) • Q.normalizedPoint x+
      Q.unitCellMap R (Q.lower 0):=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  simp only [unitCellMap_eq Q hR]
  ext i
  unfold normalizedPoint
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,WithLp.ofLp_toLp,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  <;> ring

theorem unitCellMap_continuous (Q:JWGridSquare N)(R:ℝ):
    Continuous (Q.unitCellMap R):=by
  unfold unitCellMap
  exact ((physicalPoint_continuous N).sub
    (continuous_const : Continuous (fun _:Fin 2→ℝ=>physicalPoint N Q.center))).const_smul
      (1/(R*Q.side):ℝ)

theorem unitCellMap_compact_capacity (Q:JWGridSquare N){R:ℝ}
    (hR:2≤R){H:Set (Fin 2→ℝ)}(hH:IsCompact H)
    (hHN:H.Nonempty)(hSub:H⊆Q.closedSquare 0):
    jwLogCapacity (Q.unitCellMap R '' H)=
      (2/R)*jwLogCapacity (Q.normalizedPoint '' H):=by
  have hp:0<R:=by linarith
  have ha:0<2/R:=div_pos (by norm_num) hp
  have hE:Q.unitCellMap R '' H=
      jwAffineHomeomorph (2/R) (Q.unitCellMap R (Q.lower 0)) ha.ne' ''
        (Q.normalizedPoint '' H):=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨Q.normalizedPoint y,⟨y,hy,rfl⟩,?_⟩
      exact (unitCellMap_affine_normalized Q hp y).symm
    · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,unitCellMap_affine_normalized Q hp y⟩
  rw [hE]
  apply jwLogCapacity_affine_contraction _
    (hH.image Q.normalizedPoint_continuous) (hHN.image _)
  · apply jw_half_square_diameter
    rintro x ⟨y,hy,rfl⟩
    exact normalizedPoint_in_half_square Q (hSub hy)
  · exact ha
  · have hh:(2:ℝ)/R≤1:=(div_le_iff₀ hp).mpr (by simpa only [one_mul] using hR)
    exact hh

theorem unitCellMap_small (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    {x:Fin 2→ℝ}(hx:x∈Q.closedSquare 0):
    Q.unitCellMap R x∈closedBall (0:PlaneParam 2) (1/R):=by
  have hSide:=Q.side_pos
  have h:=Metric.mem_ball.mp (Q.closed_square_physical_inside hx)
  rw [dist_eq_norm] at h
  rw [unitCellMap,mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hh:=mul_le_mul_of_nonneg_left h.le (by positivity:0≤1/(R*Q.side))
  have hE:1/(R*Q.side)*Q.side=1/R:=by field_simp
  exact hh.trans_eq hE

theorem unitCellMap_far (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    {k:ℕ}(hRk:R≤k){x:Fin 2→ℝ}(hx:x∉Q.expanded k):
    Q.unitCellMap R x∈(closedBall (0:PlaneParam 2) 1)ᶜ:=by
  have hSide:=Q.side_pos
  have h:=Q.outside_expanded_physical_far k hx
  rw [dist_eq_norm] at h
  have hStrict:R*Q.side<‖physicalPoint N x-physicalPoint N Q.center‖:=by
    have hh: R< (k:ℝ)+1/2:=by linarith
    exact (mul_lt_mul_of_pos_right hh hSide).trans_le h
  rw [mem_compl_iff,mem_closedBall,dist_zero_right,unitCellMap,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  intro hNo
  have H: (1/(R*Q.side))*(R*Q.side)=1:=by field_simp
  have hlt:1<(1/(R*Q.side))*‖physicalPoint N x-physicalPoint N Q.center‖:=by
    calc
      1=(1/(R*Q.side))*(R*Q.side):=H.symm
      _<_:=mul_lt_mul_of_pos_left hStrict (by positivity:0<1/(R*Q.side))
  linarith

theorem unitCellMap_actualDisk (Q:JWGridSquare N){R r:ℝ}
    (hR:0<R):
    Q.unitCellMap R '' Q.actualDisk r=
      closedBall (0:PlaneParam 2) (r/(R*(Q.unitSide:ℝ))):=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hD:0<R*(Q.unitSide:ℝ):=by positivity
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [unitCellMap_eq Q hR,mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    change ‖WithLp.toLp 2 (x-Q.center)‖≤r at hx
    simp only [one_div,←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hx hD.le
  · intro hz
    let x:Fin 2→ℝ:=WithLp.ofLp ((R*(Q.unitSide:ℝ)) • z)+Q.center
    have hx:WithLp.toLp 2 (x-Q.center)=(R*(Q.unitSide:ℝ)) • z:=by
      unfold x
      simp
    refine ⟨x,?_,?_⟩
    · change ‖WithLp.toLp 2 (x-Q.center)‖≤r
      rw [hx,norm_smul,Real.norm_of_nonneg hD.le]
      rw [mem_closedBall,dist_zero_right] at hz
      have h:= (le_div_iff₀ hD).mp hz
      simpa [mul_comm] using h
    · rw [unitCellMap_eq Q hR,hx,smul_smul]
      have h:(1/(R*(Q.unitSide:ℝ)))*(R*(Q.unitSide:ℝ))=1:=by field_simp
      rw [h,one_smul]

theorem unitCellMap_capacityDisk (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    (K:Set (Fin 2→ℝ))(A:ℝ):
    Q.unitCellMap R '' Q.actualDisk (Q.capacityRadius K A)=
      closedBall (0:PlaneParam 2)
        ((jwLogCapacity (Q.normalizedCompact K))^A/(4*R)):=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  rw [unitCellMap_actualDisk Q hR,capacityRadius,jwReplacementRadius]
  congr 1
  field_simp
  <;> ring

end JWGridSquare
#print axioms JWGridSquare.unitCellMap_compact_capacity
#print axioms JWGridSquare.unitCellMap_small
#print axioms JWGridSquare.unitCellMap_far
#print axioms JWGridSquare.unitCellMap_capacityDisk
end Caloric.Actual
