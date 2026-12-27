import Caloric.ActualJWPhysicalColorBudget
import Caloric.ActualJWCellCapacity

/-! Exact crosswalk between the complex origin-centered padded
chart and the existing genuine Euclidean minimum-grid stopping
objects. Physical differences coincide, up to a single fixed
translation of the entire configuration. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jwMesh_physicalMesh (N:ℕ):jwMesh N=JWGridSquare.physicalMesh N:=by
  simp [jwMesh,JWGridSquare.physicalMesh,one_div,inv_pow]

theorem jwPhysicalPoint_complex_formula (N:ℕ)(x:Fin 2→ℝ):
    diskCoordinate (JWGridSquare.physicalPoint N x)=
      ((JWGridSquare.physicalMesh N*x 0:ℝ):ℂ)+
        ((JWGridSquare.physicalMesh N*x 1:ℝ):ℂ)*I:=by
  unfold diskCoordinate
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  rfl

theorem jwPhysicalPoint_grid_uncenter (N:ℕ)(x:Fin 2→ℝ):
    diskCoordinate (JWGridSquare.physicalPoint N x)=
      jwGridUnchart (jwMesh N) x+
        diskCoordinate (JWGridSquare.physicalPoint N (JWGridSquare.anchor N).center):=by
  rw [jwMesh_physicalMesh,jwPhysicalPoint_complex_formula,jwPhysicalPoint_complex_formula,
    JWGridSquare.anchor_center,JWGridSquare.anchor_center]
  apply Complex.ext <;> simp [jwGridUnchart] <;> ring

theorem jwPhysicalSet_grid_uncenter (N:ℕ)(E:Set (Fin 2→ℝ)):
    diskCoordinate '' (JWGridSquare.physicalPoint N '' E)=
      (fun z:ℂ=>z+diskCoordinate (JWGridSquare.physicalPoint N (JWGridSquare.anchor N).center)) ''
        (jwGridUnchart (jwMesh N) '' E):=by
  rw [Set.image_image,Set.image_image]
  congr 1
  funext x
  exact jwPhysicalPoint_grid_uncenter N x

theorem jwPhysicalClosedSquare_ediam {ρ:ℝ}(hρ:0<ρ){N:ℕ}
    (Q:JWGridSquare N)(k:ℕ):
    ediam (jwGridUnchart ρ '' Q.closedSquare k)≤
      ENNReal.ofReal (2*ρ*((2:ℝ)*k+1)*(Q.unitSide:ℝ)):=by
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hD(i:Fin 2):|x i-y i|≤((2:ℝ)*k+1)*(Q.unitSide:ℝ):=by
    have hhx:=hx i
    have hhy:=hy i
    push_cast at hhx hhy
    apply abs_le.mpr
    constructor <;> nlinarith only [hhx.1,hhx.2,hhy.1,hhy.2]
  rw [dist_eq_norm]
  have hRe:(jwGridUnchart ρ x-jwGridUnchart ρ y).re=ρ*(x 0-y 0):=by
    simp [jwGridUnchart];ring
  have hIm:(jwGridUnchart ρ x-jwGridUnchart ρ y).im=ρ*(x 1-y 1):=by
    simp [jwGridUnchart];ring
  have H:=Complex.norm_le_abs_re_add_abs_im (jwGridUnchart ρ x-jwGridUnchart ρ y)
  rw [hRe,hIm,abs_mul,abs_mul,abs_of_pos hρ] at H
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left (hD 0) hρ.le,
    mul_le_mul_of_nonneg_left (hD 1) hρ.le])

end Caloric.Actual
