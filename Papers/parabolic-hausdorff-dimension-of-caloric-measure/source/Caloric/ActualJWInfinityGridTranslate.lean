import Caloric.ActualJWContentPhysicalIsometry
import Caloric.ActualJWGridInfinityLaw

/-! Exact whole actual infinity-law and content crosswalk between
the shifted complex padded-grid geometry and the uncentered
Euclidean grid state. This is translation of the actual chart law,
not an identification of model weights. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Caloric.JWFrostman
open JWGridSquare
set_option maxHeartbeats 1500000

theorem jwShiftCompact_translate (K:Set ℂ)(a b:ℂ):
    jwShiftCompact ((fun z:ℂ=>z+b) '' K) (a+b)=jwShiftCompact K a:=by
  ext w
  change (a+b)+w∈(fun z:ℂ=>z+b) '' K ↔ a+w∈K
  constructor
  · rintro ⟨z,hz,he⟩
    change z+b=(a+b)+w at he
    have he':z=a+w:=by
      calc
        z=(z+b)-b:=by ring
        _=((a+b)+w)-b:=by rw [he]
        _=a+w:=by ring
    rwa [←he']
  · intro hw
    exact ⟨a+w,hw,by ring⟩

theorem jwInfinityLawAt_translate (K:Set ℂ)(a b:ℂ):
    jwInfinityLawAt ((fun z:ℂ=>z+b) '' K) (a+b)=
      Measure.map (fun z:ℂ=>z+b) (jwInfinityLawAt K a):=by
  unfold jwInfinityLawAt
  have hT:Measurable (fun z:ℂ=>z+b):=by fun_prop
  have hS:Measurable (fun z:ℂ=>a+z):=by fun_prop
  rw [jwShiftCompact_translate,Measure.map_map hT hS]
  congr 1
  funext w
  change a+b+w=a+w+b
  ring

theorem jwInfinityLawAt_zero (K:Set ℂ):jwInfinityLawAt K 0=jwInfinityChartLaw K:=by
  unfold jwInfinityLawAt
  have hK:jwShiftCompact K 0=K:=by ext x; simp [jwShiftCompact]
  rw [hK,show (fun w:ℂ=>0+w)=id by funext w;simp,Measure.map_id]

def jwGridCentered (N:ℕ):(Fin 2→ℝ)≃ₜ ℂ where
  toFun:=jwGridUnchart (jwMesh N)
  invFun:=jwGridChart (jwMesh N)
  left_inv:=jwGridChart_unchart (jwMesh_pos N).ne'
  right_inv:=jwGridUnchart_chart (jwMesh_pos N).ne'
  continuous_toFun:=jwGridUnchart_continuous _
  continuous_invFun:=jwGridChart_continuous _

def jwGridShift (N:ℕ):ℂ:=diskCoordinate (physicalPoint N (anchor N).center)

theorem jwGridComplexHomeomorph_uncenter (N:ℕ)(x:Fin 2→ℝ):
    gridComplexHomeomorph N x=jwGridCentered N x+jwGridShift N:=by
  rw [gridComplexHomeomorph_apply]
  exact jwPhysicalPoint_grid_uncenter N x

theorem jwGridComplexImage_uncenter (N:ℕ)(P:Set (Fin 2→ℝ)):
    gridComplexHomeomorph N '' P=(fun z:ℂ=>z+jwGridShift N) '' (jwGridCentered N '' P):=by
  rw [Set.image_image]
  congr 1
  funext x
  exact jwGridComplexHomeomorph_uncenter N x

theorem jwGridCenteredImage_closedBall (N:ℕ){F:Set (Fin 2→ℝ)}{r:ℝ}
    (hInner:ball (0:ℂ) r⊆jwGridCentered N '' F):
    ball (jwGridShift N) r⊆gridComplexHomeomorph N '' F:=by
  rw [jwGridComplexImage_uncenter]
  intro z hz
  refine ⟨z-jwGridShift N,hInner ?_,sub_add_cancel _ _⟩
  simpa [mem_ball,dist_eq_norm] using hz

theorem jw_gridInfinityLaw_centered {N:ℕ}{F:Set (Fin 2→ℝ)}(hF:IsCompact F)
    {r:ℝ}(hr:0<r)(hInner:ball (0:ℂ) r⊆jwGridCentered N '' F):
    Measure.map (jwGridCentered N) (gridInfinityLaw N F)=
      jwInfinityChartLaw (jwGridCentered N '' F):=by
  let C:=jwGridCentered N
  let b:=jwGridShift N
  let T:ℂ→ℂ:=fun z=>z+b
  let K:=C '' F
  rw [gridInfinityAt_eq_law hF hr (jwGridCenteredImage_closedBall N hInner)]
  unfold gridInfinityAt
  rw [jwGridComplexImage_uncenter]
  have hLaw:jwInfinityLawAt (T '' K) b=
      Measure.map T (jwInfinityChartLaw K):=by
    simpa only [T,zero_add,jwInfinityLawAt_zero] using jwInfinityLawAt_translate K 0 b
  rw [hLaw]
  have hT:Measurable T:=by dsimp [T];fun_prop
  rw [Measure.map_map C.continuous.measurable (gridComplexHomeomorph N).symm.continuous.measurable,
    Measure.map_map ((C.continuous.comp (gridComplexHomeomorph N).symm.continuous).measurable) hT]
  have he: (C∘(gridComplexHomeomorph N).symm)∘T=id:=by
    funext z
    change C ((gridComplexHomeomorph N).symm (z+b))=z
    have hh:=jwGridComplexHomeomorph_uncenter N (C.symm z)
    change gridComplexHomeomorph N (C.symm z)=C (C.symm z)+b at hh
    rw [C.apply_symm_apply] at hh
    rw [←hh,(gridComplexHomeomorph N).symm_apply_apply,C.apply_symm_apply]
  rw [he,Measure.map_id]

theorem jw_gridInfinityLaw_centered_apply {N:ℕ}{F E:Set (Fin 2→ℝ)}(hF:IsCompact F)
    {r:ℝ}(hr:0<r)(hInner:ball (0:ℂ) r⊆jwGridCentered N '' F)
    (hE:MeasurableSet E):
    jwInfinityChartLaw (jwGridCentered N '' F) (jwGridCentered N '' E)=gridInfinityLaw N F E:=by
  rw [←jw_gridInfinityLaw_centered hF hr hInner]
  let f:=jwGridCentered N
  have hImg:MeasurableSet (f '' E):=f.toMeasurableEquiv.measurableSet_image.mpr hE
  change (Measure.map f (gridInfinityLaw N F)) (f '' E)=gridInfinityLaw N F E
  rw [Measure.map_apply f.continuous.measurable hImg]
  rw [Set.preimage_image_eq _ f.injective]

theorem jw_grid_centered_candidate {N:ℕ}{F E:Set (Fin 2→ℝ)}(hF:IsCompact F)
    {r:ℝ}(hr:0<r)(hInner:ball (0:ℂ) r⊆jwGridCentered N '' F)
    (hE:MeasurableSet E){s:ℝ}(hs:0≤s):
    MeasurableSet (jwGridCentered N '' E)∧
      jwInfinityChartLaw (jwGridCentered N '' F) (jwGridCentered N '' E)ᶜ=
        gridInfinityLaw N F Eᶜ∧
      jwHausdorffContent s (jwGridCentered N '' E)=jwHausdorffContent s (physicalPoint N '' E):=by
  let f:=jwGridCentered N
  refine ⟨f.toMeasurableEquiv.measurableSet_image.mpr hE,?_,jw_content_physical_grid_crosswalk N hs E⟩
  rw [←Set.image_compl_eq f.bijective (s:=E)]
  exact jw_gridInfinityLaw_centered_apply hF hr hInner hE.compl

end Caloric.Actual
