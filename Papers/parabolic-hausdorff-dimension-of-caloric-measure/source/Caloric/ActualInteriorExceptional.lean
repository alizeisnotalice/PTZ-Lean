import Caloric.ActualPeriodicImmediate
import Caloric.ActualBoundedStripCover

/-! The precise exceptional set of the source boundary proof:
countably many transformed bad plane carriers plus actual temporal
seams. The spatial seams are absent by the separately checked literal
half-integer geometry. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1600000

def sourceLiteralBlock (M:ℕ)(u:ℕ→ℤ→ℝ):Set (SpaceTime 1):=
  actualSourceBlock (renewalPhysicalCantor (contractRho M)) (2*sourceListK M) u

theorem actualPhysicalCantor_quarter_bound {ρ:ℝ}(hρ:0≤ρ)(hρ3:ρ≤1/3):
    ∀x∈renewalPhysicalCantor ρ,x 0∈Icc (-1/4:ℝ) 0:=by
  have hρ1:ρ<1:=by linarith
  intro x hx
  refine ⟨?_,renewalPhysicalCantor_nonpositive hρ hx⟩
  rw [renewalPhysicalCantor,renewalScalarPoint_image_coord] at hx
  obtain ⟨e,he⟩:=hx
  rw [←he]
  unfold cantorValue
  have hTail:=cantor_tail_bounds hρ hρ1 e 0
  simp only [Nat.add_zero,pow_zero] at hTail
  have hB:(1/2:ℝ)^18/(1-ρ)≤1/4:=by
    apply (div_le_iff₀ (sub_pos.2 hρ1)).2
    norm_num
    linarith
  have h:=mul_le_mul_of_nonneg_left hTail.2 (by norm_num:0≤(1/2:ℝ)^18)
  rw [←mul_div_assoc,mul_one] at h
  linarith

theorem sourceLiteralBlock_geometry {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ):
    IsCompact (sourceLiteralBlock M u)∧
      (∀z∈sourceLiteralBlock M u,z.1 0∈Icc (-1/4:ℝ) 0)∧
      (∀z∈sourceLiteralBlock M u,0≤timeValue z.2∧timeValue z.2≤7):=by
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ3:contractRho M≤1/3:=(sourceListRho_bounds hM).2.1.trans (by norm_num)
  refine ⟨actualSourceBlock_compact (renewalPhysicalCantor_compact hρ.le (by linarith)) _ _,?_,?_⟩
  · exact fun z hz=>actualPhysicalCantor_quarter_bound hρ.le hρ3 z.1 hz.1.1
  · exact fun z hz=>hz.2

theorem sourceLiteralBlock_unit_bound {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ):
    ∀z∈sourceLiteralBlock M u,|z.1 0|≤1:=by
  intro z hz
  have h:=(sourceLiteralBlock_geometry hM u).2.1 z hz
  exact abs_le.mpr ⟨(by norm_num :(-1:ℝ)≤ -1/4).trans h.1,h.2.trans (by norm_num)⟩

def sourcePeriodicTimeCut (M:ℕ)(T:ℝ):Set (SpaceTime 1):=
  ⋃j:ℤ,actualBlockTranslate (renewalScalarPoint (j:ℝ)) 0 ''
    (renewalPhysicalCantor (contractRho M)×ˢ{timeMake T})

theorem actual_source_periodicTimeCut_product_bound {M:ℕ}(hM:19≤M)(T:ℝ):
    ActualPlaneProductBound (2/(M:ℝ)) (sourcePeriodicTimeCut M T):=
  actualPlaneProductBound_iUnion _
    (fun j=>actualPlaneProductBound_isometry (actualBlockTranslate_isometry _ _)
      (actual_timecut_plane_product_bound hM T))

theorem actual_source_periodic_slice_sub {M:ℕ}(u:ℕ→ℤ→ℝ){z:SpaceTime 1}
    (hz:z∈actualPeriodicObstacle (sourceLiteralBlock M u)):
    z∈sourcePeriodicTimeCut M (timeValue z.2):=by
  obtain ⟨⟨j,m,b⟩,y,hy,rfl⟩:=mem_iUnion.mp hz
  have hyC:y.1∈renewalPhysicalCantor (contractRho M):=by
    cases b
    · exact (show y∈sourceLiteralBlock M u by simpa [actualPeriodicBase] using hy).1.1
    · obtain ⟨v,hv,rfl⟩:y∈actualBlockReflect 15 '' sourceLiteralBlock M u:=by
        simpa [actualPeriodicBase] using hy
      exact hv.1.1
  refine mem_iUnion.2 ⟨j,(y.1,(actualPeriodicTranslation j m y).2),⟨hyC,?_⟩,?_⟩
  · simp
  · apply Prod.ext
    · rfl
    · simp [actualBlockTranslate]

theorem actual_source_timeSeam_dimension {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (n:ℕ)(J:Bool×ℕ×Bool):
    dimH (sourceTimeStripSeam (n:=n) (sourceLiteralBlock M u) J)≤
      ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=by
  let I:SourceStripIndex n:=(J.1,J.2.1,none)
  let d:ℝ≥0:=sourceStripLength I^2
  have hd:0<d:=pow_pos (sourceStripLength_pos I) _
  let a:=sourceStripShift I
  let i:=sourceStripAxis I
  let T:ℝ:=(if J.2.2 then sourceStripUpper J.1 J.2.1 else sourceStripLower J.1 J.2.1)/(d:ℝ)
  apply (dimH_mono (t:=actualScaledPlanePreimage i d a (sourcePeriodicTimeCut M T)) ?_).trans
    (actualPlaneProductBound_scaled (actual_source_periodicTimeCut_product_bound hM T) i hd a)
  intro z hz
  let P:=actualCoordinateProject i (actualParabolicNormalize d
    (actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 z))
  have hP:P∈actualPeriodicObstacle (sourceLiteralBlock M u):=hz.1
  have hTime:timeValue P.2=T:=by
    change (timeValue z.2+0)/(d:ℝ)=T
    rw [add_zero]
    exact congrArg (fun t:ℝ=>t/(d:ℝ)) hz.2
  change P∈sourcePeriodicTimeCut M T
  rw [←hTime]
  exact actual_source_periodic_slice_sub u hP

def sourceInteriorExceptional (M n:ℕ)(u:ℕ→ℤ→ℝ):Set (SpaceTime (n+1)):=
  (⋃I:SourceStripIndex n,sourceFullStripObstacle (sourceBaseBadPlane M u) I)∪
    ⋃J:Bool×ℕ×Bool,sourceTimeStripSeam (sourceLiteralBlock M u) J

theorem actual_source_interior_exceptional_dim {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)(n:ℕ):
    dimH (sourceInteriorExceptional M n u)≤ENNReal.ofReal ((n:ℝ)+2/(M:ℝ)):=by
  unfold sourceInteriorExceptional
  rw [dimH_union,dimH_iUnion,dimH_iUnion]
  apply max_le
  · exact iSup_le fun I=>actualPlaneProductBound_scaledPeriodic
      (actual_source_base_bad_product_bound hM u hSep)
      (sourceStripAxis I) (pow_pos (sourceStripLength_pos I) 2) (sourceStripShift I)
  · exact iSup_le fun J=>actual_source_timeSeam_dimension hM u n J

end Caloric.Actual
