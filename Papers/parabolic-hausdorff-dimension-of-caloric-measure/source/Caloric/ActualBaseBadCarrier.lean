import Caloric.ActualBadCarrierClosure
import Caloric.ActualGoodScaleReturn

/-! Actual all-scale exceptional spatial Cantor/time carrier, in
both time directions with the reflected window right endpoints. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1500000

def sourceBaseBadPlane (M:ℕ)(u:ℕ→ℤ→ℝ):Set (SpaceTime 1):=
  ((⋃m:ℕ,sourceBadCarrier M u 0 7 m)∪
    timeReflect '' (⋃m:ℕ,sourceBadCarrier M
      (actualOrientedOnsets .backward (2*sourceListK M) u) (-7) 0 m))∪
    ((renewalPhysicalCantor (contractRho M)×ˢ{timeMake 0})∪
      (renewalPhysicalCantor (contractRho M)×ˢ{timeMake 7}))

theorem actual_source_base_bad_product_bound {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j):
    ActualPlaneProductBound (2/(M:ℝ)) (sourceBaseBadPlane M u):=by
  unfold sourceBaseBadPlane
  apply actualPlaneProductBound_union
  · apply actualPlaneProductBound_union
    · exact actualPlaneProductBound_iUnion _ (fun m=>actual_bad_plane_product_bound hM u hSep 0 7 m)
    · apply actualPlaneProductBound_isometry timeReflect_isometry
      exact actualPlaneProductBound_iUnion _
        (fun m=>actual_bad_plane_product_bound hM _ (actual_oriented_onset_sep hSep .backward) (-7) 0 m)
  · exact actualPlaneProductBound_union
      (actual_timecut_plane_product_bound hM 0) (actual_timecut_plane_product_bound hM 7)

theorem actual_source_base_bad_compl_good {M:ℕ}(u:ℕ→ℤ→ℝ)
    (c:Clock)(x:Spatial 1)(T:ℝ)
    (hx:x∈renewalPhysicalCantor (contractRho M))(hT:0≤T∧T≤7)
    (hz:(x,timeMake T)∉sourceBaseBadPlane M u):
    (0<T∧T<7)∧∀N:ℕ,∃m≥N,actualGoodScale c (2*sourceListK M) u m T:=by
  have hStrict:0<T∧T<7:=by
    constructor
    · by_contra! h
      have he:T=0:=le_antisymm h hT.1
      apply hz
      exact Or.inr (Or.inl ⟨hx,by simp [he]⟩)
    · by_contra! h
      have he:T=7:=le_antisymm hT.2 h
      apply hz
      exact Or.inr (Or.inr ⟨hx,by simp [he]⟩)
  refine ⟨hStrict,?_⟩
  intro N
  by_contra! hn
  have hb:∀m≥N,onsetBad (actualOrientedOnsets c (2*sourceListK M) u)
      (sourceGoodHorizon M) m (actualOrientedTime c T):=by
    intro m hm
    exact not_not.mp (fun h=>hn m hm ((actual_good_scale_iff_not_bad (M:=M) c u m T).2 h))
  apply hz
  cases c
  · apply Or.inl
    apply Or.inr
    refine ⟨(x,timeMake (-T)),mem_iUnion.2 ⟨N,hx,?_⟩,?_⟩
    · exact ⟨-T,⟨⟨by linarith [hT.2],by linarith [hT.1]⟩,hb⟩,rfl⟩
    · simp [timeReflect]
  · exact Or.inl (Or.inl (mem_iUnion.2 ⟨N,hx,T,⟨hT,hb⟩,rfl⟩))

theorem actual_source_base_bad_compl_immediate {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)
    (c:Clock)(z:SpaceTime 1)
    (hz:z∈actualSourceBlock (renewalPhysicalCantor (contractRho M)) (2*sourceListK M) u)
    (hGood:z∉sourceBaseBadPlane M u):
    wienerMeasure 1 (actualImmediateReturn c
      (actualSourceBlock (renewalPhysicalCantor (contractRho M)) (2*sourceListK M) u)ᶜ z)=1:=by
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  have hC:=renewalPhysicalCantor_compact hρ.le hρ1
  obtain ⟨hT,hFine⟩:=actual_source_base_bad_compl_good u c z.1 (timeValue z.2)
    hz.1.1 hz.2 (by simpa using hGood)
  simpa using actual_good_scales_immediate (sourceListK_ge16 hM) hC u hSep c z.1 (timeValue z.2)
    (by simpa using hz) hT hFine

end Caloric.Actual
