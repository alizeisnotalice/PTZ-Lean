import Caloric.ActualJWPhysicalGridCrosswalk
import Caloric.JWTreeEuclideanContent

/-! Genuine Hausdorff content preservation under the exact Euclidean
isometric coordinate and physical translation crosswalk. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Caloric.JWFrostman

theorem jw_content_isometry_image_le {X Y:Type*}[EMetricSpace X][EMetricSpace Y]
    {f:X→Y}(hf:Isometry f){s:ℝ}(hs:0≤s)(A:Set X):
    jwHausdorffContent s (f '' A)≤jwHausdorffContent s A:=by
  simpa using (jwHausdorffContent_lipschitz (L:=1) (by norm_num) hf.lipschitzWith s hs A)

theorem jw_content_isometric_inverse {X Y:Type*}[EMetricSpace X][EMetricSpace Y]
    {f:X→Y}{g:Y→X}(hf:Isometry f)(hg:Isometry g)(hi:Function.LeftInverse g f)
    {s:ℝ}(hs:0≤s)(A:Set X):
    jwHausdorffContent s (f '' A)=jwHausdorffContent s A:=by
  apply le_antisymm (jw_content_isometry_image_le hf hs A)
  have hG:=jw_content_isometry_image_le hg hs (f '' A)
  have he:g '' (f '' A)=A:=by
    rw [Set.image_image,show (fun x=>g (f x))=id from funext hi,image_id]
  rwa [he] at hG

theorem jw_content_diskCoordinate {s:ℝ}(hs:0≤s)(A:Set (Spatial 2)):
    jwHausdorffContent s (diskCoordinate '' A)=jwHausdorffContent s A:=
  jw_content_isometric_inverse diskCoordinate.isometry diskCoordinate.symm.isometry
    diskCoordinate.left_inv hs A

theorem jw_content_translate_complex {s:ℝ}(hs:0≤s)(a:ℂ)(A:Set ℂ):
    jwHausdorffContent s ((fun z:ℂ=>z+a) '' A)=jwHausdorffContent s A:=by
  have hi:Isometry (fun z:ℂ=>z+a):=by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm]
    congr 1
    ring
  have hj:Isometry (fun z:ℂ=>z-a):=by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm]
    congr 1
    ring
  exact jw_content_isometric_inverse hi hj (fun z=>by simp) hs A

theorem jw_content_physical_grid_crosswalk (N:ℕ){s:ℝ}(hs:0≤s)(E:Set (Fin 2→ℝ)):
    jwHausdorffContent s (jwGridUnchart (jwMesh N) '' E)=
      jwHausdorffContent s (JWGridSquare.physicalPoint N '' E):=by
  have h:=jw_content_diskCoordinate hs (JWGridSquare.physicalPoint N '' E)
  rw [jwPhysicalSet_grid_uncenter,jw_content_translate_complex hs] at h
  exact h

end Caloric.Actual
