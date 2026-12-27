import Caloric.PackingStageSurvival
import Caloric.ActualHeatPolarAC
import Caloric.ActualPotentialContactZero

/-! Actual positive-lag heat exit bound on physical copies.
Use the already proved exited-heat convolution mass comparison:
the genuine exit law at every positive time center has r^n bound.
No independent box-visit assumption. The actual finite meeting box
count then gives sparse-scale mass for every translated copy.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function Finset
set_option maxHeartbeats 1800000

def packCopyMap {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(x:SpaceTime n):SpaceTime n:=
  packStageMap k (actualBlockTranslate (packLatticeShift b) 0 x)

theorem packCopyMap_continuous {n:ℕ}(k:ℕ)(b:PackLatticeIndex n):
    Continuous (packCopyMap k b):=
  (packStageMap_continuous k).comp (actualBlockTranslate_continuous _ _)

theorem packStageCopy_eq_image {n:ℕ}(k:ℕ)(b:PackLatticeIndex n):
    packStageCopy k b=packCopyMap k b '' packSet n:=by
  rw [packStageCopy,packLatticeCopy,Set.image_image]
  rfl

theorem packCopyMap_dist {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(x y:SpaceTime n):
    dist (packCopyMap k b x) (packCopyMap k b y)=(packStageRadius k:ℝ)*dist x y:=by
  unfold packCopyMap
  rw [packStageMap_dist,(actualBlockTranslate_isometry (packLatticeShift b) 0).dist_eq]

theorem packCopyMap_time {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(x:SpaceTime n):
    timeValue (packCopyMap k b x).2=packStageStart k+(packStageScale k:ℝ)*timeValue x.2:=by
  rw [packCopyMap,packStageMap_time]
  simp [actualBlockTranslate]

def packExitVolumeC (n k:ℕ):ℝ:=
  actualPolarPrefactor n (packStageScale k:ℝ)/actualPolarKernelC n

theorem packExitVolumeC_pos(n k:ℕ):0<packExitVolumeC n k:=by
  unfold packExitVolumeC
  have hD:0<(packStageScale k:ℝ):=packStageScale_pos k
  exact div_pos (by unfold actualPolarPrefactor;positivity) (actualPolarKernelC_pos n)

theorem packRepeatedLaw_ball_bound {n:ℕ}(k:ℕ)(w:SpaceTime n)
    (hw:(packStageScale k:ℝ)≤timeValue w.2){r:ℝ}(hr:0<r):
    packRepeatedLaw n (ball w r)≤ENNReal.ofReal (packExitVolumeC n k*r^n):=by
  have h:=actual_elapsed_exit_ball_power (c:=.forward) (packRepeatedDomain_open n)
    (packRepeatedDomain_compl_nonempty n) (packRepeatedDomain_origin n)
    (packStageScale k:ℝ) (show 0<(packStageScale k:ℝ) from packStageScale_pos k) w hw hr
  rw [elapsedExitMeasure_origin_identity _ (packRepeatedDomain_open n)] at h
  exact h

theorem packCopyBox_in_ball {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(j:ℕ)(ω:PackPath n):
    packCopyMap k b '' packBox ω j⊆
      ball (packCopyMap k b (packCenter ω j))
        ((packStageRadius k:ℝ)*((n:ℝ)+2)*packR n j):=by
  rintro y ⟨x,hx,rfl⟩
  have hCenter:packCenter ω j∈packBox ω j:=
    packRect_center_mem _ (packR_pos n j).le
  change dist (packCopyMap k b x) (packCopyMap k b (packCenter ω j))<_
  rw [packCopyMap_dist]
  have hD:=packRect_dist_le (packR_pos n j).le hx hCenter
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  have hL:dist x (packCenter ω j)<((n:ℝ)+2)*packR n j:=by
    linarith [packR_pos n j]
  change (packStageRadius k:ℝ)*dist x (packCenter ω j)<(packStageRadius k:ℝ)*((n:ℝ)+2)*packR n j
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left hL hR

theorem packCopyBox_center_time {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(j:ℕ)(ω:PackPath n):
    (packStageScale k:ℝ)≤timeValue (packCopyMap k b (packCenter ω j)).2:=by
  have hm:packCenter ω j∈packBox ω j:=packRect_center_mem _ (packR_pos n j).le
  have hm0:packCenter ω j∈packBox ω 0:=(packBox_antitone ω (Nat.zero_le j)) hm
  have hT:= (packBox_zero_bounds hm0).2.1
  have hS:0≤packStageStart k:=by rw [←packStageStart_zero];exact packStageStart_mono (Nat.zero_le _)
  rw [packCopyMap_time]
  nlinarith [mul_le_mul_of_nonneg_left hT (packStageScale k).2]

def packCopyMassC (n k:ℕ):ℝ :=
  packExitVolumeC n k * ((packStageRadius k:ℝ)*((n:ℝ)+2))^n

theorem packCopyMassC_pos(n k:ℕ):0<packCopyMassC n k:=by
  unfold packCopyMassC
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  exact mul_pos (packExitVolumeC_pos n k) (pow_pos (by positivity) _)

theorem packCopyBox_exit_mass {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(j:ℕ)(ω:PackPath n):
    packRepeatedLaw n (packCopyMap k b '' packBox ω j)≤
      ENNReal.ofReal (packCopyMassC n k*(packR n j)^n):=by
  refine (measure_mono (packCopyBox_in_ball k b j ω)).trans ?_
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  have hRj:=packR_pos n j
  have hBound:=packRepeatedLaw_ball_bound k _ (packCopyBox_center_time k b j ω)
    (r:=(packStageRadius k:ℝ)*((n:ℝ)+2)*packR n j) (by positivity)
  refine hBound.trans_eq ?_
  unfold packCopyMassC
  rw [mul_pow]
  congr 1
  ring

def packSparseMassC (n k:ℕ):ℝ:=(5:ℝ)^(n+2)*packCopyMassC n k

theorem packSparseMassC_pos(n k:ℕ):0<packSparseMassC n k:=by
  unfold packSparseMassC
  exact mul_pos (by positivity) (packCopyMassC_pos n k)

theorem packCopy_meeting_cover {n:ℕ}(k:ℕ)(b:PackLatticeIndex n)(j:ℕ)(x:SpaceTime n):
    packStageCopy k b∩ball (packCopyMap k b x) ((packStageRadius k:ℝ)*packV n j)⊆
      ⋃ e∈packMeetingWords j x (packV n j),packCopyMap k b '' packBox (packExtend e) (j+1):=by
  intro w hw
  obtain ⟨hS,hB⟩:=hw
  rw [packStageCopy_eq_image] at hS
  obtain ⟨y,hy,rfl⟩:=hS
  have hD:dist (packCopyMap k b y) (packCopyMap k b x)<(packStageRadius k:ℝ)*packV n j:=hB
  rw [packCopyMap_dist] at hD
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  have hyB:y∈ball x (packV n j):=lt_of_mul_lt_mul_left hD hR.le
  obtain ⟨e,he,hBox⟩:=mem_iUnion₂.mp (packMeetingWords_cover j x (packV n j) ⟨hy,hyB⟩)
  exact mem_iUnion₂.mpr ⟨e,he,y,hBox,rfl⟩

theorem packCopy_sparse_exit_mass {n:ℕ}(hn:0<n)(k:ℕ)(b:PackLatticeIndex n)
    (j:ℕ){w:SpaceTime n}(hw:w∈packStageCopy k b):
    (packRepeatedLaw n).restrict (packStageCopy k b)
      (ball w ((packStageRadius k:ℝ)*packV n j))≤
      ENNReal.ofReal (packSparseMassC n k*(packR n (j+1))^n):=by
  rw [packStageCopy_eq_image] at hw
  obtain ⟨x,hx,rfl⟩:=hw
  rw [Measure.restrict_apply' (packStageCopy_compact k b).measurableSet,inter_comm]
  let A:=packMeetingWords j x (packV n j)
  have hCard:=packMeetingWords_card hn j x (packV_pos n j)
  have hV:=packV_pos n j
  rw [show 4*packV n j/packV n j+1=5 by field_simp [hV.ne'] <;> ring] at hCard
  calc
    _≤packRepeatedLaw n (⋃e∈A,packCopyMap k b '' packBox (packExtend e) (j+1)):=
      measure_mono (packCopy_meeting_cover k b j x)
    _≤∑e∈A,packRepeatedLaw n (packCopyMap k b '' packBox (packExtend e) (j+1)):=
      measure_biUnion_finset_le _ _
    _≤∑e∈A,ENNReal.ofReal (packCopyMassC n k*(packR n (j+1))^n):=
      Finset.sum_le_sum (fun e _=>packCopyBox_exit_mass k b _ _)
    _=ENNReal.ofReal ((A.card:ℝ)*(packCopyMassC n k*(packR n (j+1))^n)):=by
      simp [nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      unfold packSparseMassC
      have hc:0≤packCopyMassC n k*(packR n (j+1))^n:=by
        exact mul_nonneg (packCopyMassC_pos n k).le (pow_nonneg (packR_pos _ _).le _)
      exact (mul_le_mul_of_nonneg_right hCard hc).trans_eq (by ring)

end Caloric.Actual
