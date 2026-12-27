import Caloric.ActualBadScaleProductDimension
import Caloric.ActualTimeCutDimension
import Caloric.ActualCoordinatePeriodicScale

/-! Exact countable/affine closure for source exceptional plane carriers
with an explicitly bounded transverse Euclidean product. This avoids
any Hausdorff dimension product assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1200000

def ActualPlaneProductBound (s:ℝ)(E:Set (SpaceTime 1)):Prop:=
  ∀n N:ℕ,dimH (E×ˢactualBoundedTransverse n N)≤ENNReal.ofReal ((n:ℝ)+s)

theorem actualPlaneProductBound_mono {s:ℝ}{E F:Set (SpaceTime 1)}
    (h:E⊆F)(hF:ActualPlaneProductBound s F):ActualPlaneProductBound s E:=
  fun n N=>(dimH_mono (prod_mono h Subset.rfl)).trans (hF n N)

theorem actualPlaneProductBound_iUnion {ι:Type*}[Countable ι]
    {s:ℝ}(E:ι→Set (SpaceTime 1))(h:∀j,ActualPlaneProductBound s (E j)):
    ActualPlaneProductBound s (⋃j,E j):=by
  intro n N
  have he:(⋃j,E j)×ˢactualBoundedTransverse n N=
      ⋃j,E j×ˢactualBoundedTransverse n N:=by
    ext x
    simp only [mem_prod,mem_iUnion]
    constructor
    · rintro ⟨⟨j,hj⟩,hx⟩;exact ⟨j,hj,hx⟩
    · rintro ⟨j,hj,hx⟩;exact ⟨⟨j,hj⟩,hx⟩
  rw [he,dimH_iUnion]
  exact iSup_le fun j=>h j n N

theorem actualPlaneProductBound_union {s:ℝ}{E F:Set (SpaceTime 1)}
    (hE:ActualPlaneProductBound s E)(hF:ActualPlaneProductBound s F):
    ActualPlaneProductBound s (E∪F):=by
  intro n N
  have he:(E∪F)×ˢactualBoundedTransverse n N=
      E×ˢactualBoundedTransverse n N∪F×ˢactualBoundedTransverse n N:=by
    ext x
    simp only [mem_prod,mem_union]
    tauto
  rw [he,dimH_union]
  exact max_le (hE n N) (hF n N)

theorem actualPlaneProductBound_isometry {s:ℝ}{E:Set (SpaceTime 1)}
    {g:SpaceTime 1→SpaceTime 1}(hg:Isometry g)(hE:ActualPlaneProductBound s E):
    ActualPlaneProductBound s (g '' E):=by
  intro n N
  let f:=Prod.map g (id:Spatial n→Spatial n)
  have hf:Isometry f:=hg.prodMap isometry_id
  have he:(g '' E)×ˢactualBoundedTransverse n N=
      f '' (E×ˢactualBoundedTransverse n N):=by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact ⟨(y,x.2),⟨hy,hx⟩,Prod.ext he rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y.1,hy.1,rfl⟩,hy.2⟩
  rw [he]
  exact (hf.lipschitzWith.dimH_image_le _).trans (hE n N)

theorem actualPlaneProductBound_periodic {s:ℝ}{E:Set (SpaceTime 1)}
    (hE:ActualPlaneProductBound s E):
    ActualPlaneProductBound s (actualPeriodicObstacle E):=by
  unfold actualPeriodicObstacle actualPeriodicCopy
  apply actualPlaneProductBound_iUnion
  intro i
  apply actualPlaneProductBound_isometry (actualBlockTranslate_isometry _ _)
  cases h:i.2.2
  · simpa [actualPeriodicBase,h] using hE
  · simpa [actualPeriodicBase,h] using
      (actualPlaneProductBound_isometry (actualBlockReflect_isometry 15) hE)

theorem actualCoordinate_preimage_product_cover {n:ℕ}(i:Fin (n+1))(E:Set (SpaceTime 1)):
    actualCoordinateProject i ⁻¹' E=
      ⋃N:ℕ,actualCoordinateMerge i '' (E×ˢactualBoundedTransverse n N):=by
  ext z
  constructor
  · intro hz
    obtain ⟨N,hN⟩:=exists_nat_ge ‖z.1‖
    refine mem_iUnion.2 ⟨N,(actualCoordinateProject i z,actualCoordinateDrop i z.1),⟨hz,?_⟩,
      actualCoordinateMerge_split i z⟩
    intro j
    change |z.1 (i.succAbove j)|≤(N:ℝ)
    have h:|z.1 (i.succAbove j)|≤‖z.1‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 (i.succAbove j)
    exact h.trans hN
  · intro hz
    obtain ⟨N,y,hy,rfl⟩:=mem_iUnion.mp hz
    change actualCoordinateProject i (actualCoordinateMerge i y)∈E
    rw [actualCoordinateProject_merge]
    exact hy.1

theorem actualPlaneProductBound_project {n:ℕ}{s:ℝ}{E:Set (SpaceTime 1)}
    (hE:ActualPlaneProductBound s E)(i:Fin (n+1)):
    dimH (actualCoordinateProject i ⁻¹' E)≤ENNReal.ofReal ((n:ℝ)+s):=by
  rw [actualCoordinate_preimage_product_cover,dimH_iUnion]
  exact iSup_le fun N=>((actualCoordinateMerge_lipschitz i).dimH_image_le _).trans (hE n N)

def actualScaledPlanePreimage {n:ℕ}(i:Fin (n+1))(d:ℝ≥0)(a:ℝ)(E:Set (SpaceTime 1)):
    Set (SpaceTime (n+1)):=
  actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 ⁻¹'
    (actualParabolicNormalize d ⁻¹' (actualCoordinateProject i ⁻¹' E))

theorem actualScaledPlanePreimage_eq {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)(E:Set (SpaceTime 1)):
    actualScaledPlanePreimage i d a E=
      actualBlockTranslate (actualPeriodicAxisShift i a) 0 ''
        (actualParabolicDenormalize d '' (actualCoordinateProject i ⁻¹' E)):=by
  have he:actualParabolicNormalize d ⁻¹' (actualCoordinateProject i ⁻¹' E)=
      actualParabolicDenormalize d '' (actualCoordinateProject i ⁻¹' E):=by
    ext z
    constructor
    · intro hz
      exact ⟨actualParabolicNormalize d z,hz,actualParabolicDenormalize_normalize hd z⟩
    · rintro ⟨y,hy,rfl⟩
      change actualParabolicNormalize d (actualParabolicDenormalize d y)∈actualCoordinateProject i ⁻¹' E
      rwa [actualParabolicNormalize_denormalize hd]
  unfold actualScaledPlanePreimage
  rw [he,actualBlockTranslate_image,neg_zero]

theorem actualPlaneProductBound_scaled {n:ℕ}{s:ℝ}{E:Set (SpaceTime 1)}
    (hE:ActualPlaneProductBound s E)(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ):
    dimH (actualScaledPlanePreimage i d a E)≤ENNReal.ofReal ((n:ℝ)+s):=by
  rw [actualScaledPlanePreimage_eq i hd]
  exact ((actualBlockTranslate_isometry _ _).lipschitzWith.dimH_image_le _).trans
    (((Dilation.lipschitzWith (actualParabolicDilation (n:=n+1) hd)).dimH_image_le _).trans
      (actualPlaneProductBound_project hE i))

theorem actualPlaneProductBound_scaledPeriodic {n:ℕ}{s:ℝ}{E:Set (SpaceTime 1)}
    (hE:ActualPlaneProductBound s E)(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ):
    dimH (actualSourceScaledPeriodic i d a E)≤ENNReal.ofReal ((n:ℝ)+s):=
  actualPlaneProductBound_scaled (actualPlaneProductBound_periodic hE) i hd a

theorem actual_bad_plane_product_bound {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)
    (L U:ℝ)(m0:ℕ):
    ActualPlaneProductBound (2/(M:ℝ)) (sourceBadCarrier M u L U m0):=
  fun n N=>by
    simpa using actual_source_bad_product_dim hM u hSep L U m0 n N

theorem actual_timecut_plane_product_bound {M:ℕ}(hM:19≤M)(T:ℝ):
    ActualPlaneProductBound (2/(M:ℝ))
      (renewalPhysicalCantor (contractRho M)×ˢ{timeMake T}):=by
  intro n N
  apply (actual_source_timecut_product_dim hM T n N).trans
  apply ENNReal.ofReal_le_ofReal
  have hMp:0<(M:ℝ):=by exact_mod_cast(show 0<M by omega)
  have h:1/(M:ℝ)≤2/(M:ℝ):=div_le_div_of_nonneg_right (by norm_num) hMp.le
  linarith

end Caloric.Actual
