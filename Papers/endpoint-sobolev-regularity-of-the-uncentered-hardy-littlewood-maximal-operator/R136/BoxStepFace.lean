import R136.StepSubball
import R136.BVAxialLeftProfile
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def faceBoxLower {n:ℕ} (i:Fin (n+1)) : Fin (n+1)→ℝ:=fun j=>if j=i then 0 else -1
def faceBoxData {n:ℕ} (i:Fin (n+1)):BVSpace (n+1)→ℝ:=boxIndicator (faceBoxLower i) (fun _=>1)
def faceDisk {n:ℕ} (i:Fin (n+1)):Set (BVSpace (n+1)):={x|x i=0 ∧ ‖x‖<1/2}

lemma faceBoxData_BV {n:ℕ} (i:Fin (n+1)):ActualBV (faceBoxData i):=by
  apply actual_box_BV
  intro j
  unfold faceBoxLower
  split_ifs <;> norm_num
lemma faceBoxData_measurable {n:ℕ} (i:Fin (n+1)):Measurable (faceBoxData i):=boxIndicator_measurable _ _
lemma faceBoxData_nonneg {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)):0≤faceBoxData i x:=bvBox_nonneg _ _ x

lemma faceDisk_high_iff {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    (y:BVSpace (n+1)):
    y∈highHalf x (EuclideanSpace.single i (1:ℝ))↔0<y i:=by
  change 0<@inner ℝ _ _ (y-x) (EuclideanSpace.single i (1:ℝ))↔0<y i
  simp [EuclideanSpace.inner_single_right,hx.1]

lemma faceBoxData_le_step {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    (y:BVSpace (n+1)):
    ENNReal.ofReal (faceBoxData i y)≤stepData 0 1 x (EuclideanSpace.single i 1) y:=by
  have hS:=stepData_eq_ofReal (a:=0) (b:=1) (by norm_num) (by norm_num) x (EuclideanSpace.single i 1) y
  rw [ENNReal.ofReal_zero,ENNReal.ofReal_one] at hS
  rw [hS]
  apply ENNReal.ofReal_le_ofReal
  unfold faceBoxData boxIndicator
  by_cases hy:y∈bvBox (faceBoxLower i) (fun _=>1)
  · have hyi:0<y i:=by simpa [faceBoxLower] using (hy i).1
    rw [indicator_of_mem hy,if_pos ((faceDisk_high_iff i hx y).mpr hyi)]
  · rw [indicator_of_notMem hy]
    split_ifs <;> norm_num

lemma faceBoxData_local_step {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    {y:BVSpace (n+1)} (hy:y∈ball x (1/2:ℝ)):
    faceBoxData i y=(if y∈highHalf x (EuclideanSpace.single i 1) then 1 else 0):=by
  have hY:‖y‖<1:=by
    have H:=norm_add_le (y-x) x
    rw [sub_add_cancel] at H
    have hD:‖y-x‖<1/2:=by simpa [mem_ball,dist_eq_norm] using hy
    linarith [hx.2]
  have hC(j:Fin (n+1)): |y j|<1:=(PiLp.norm_apply_le y j).trans_lt hY
  rw [faceDisk_high_iff i hx y]
  unfold faceBoxData boxIndicator
  by_cases hyi:0<y i
  · rw [if_pos hyi,indicator_of_mem]
    intro j
    have H:=abs_lt.mp (hC j)
    have hb: y j<(1:ℝ):=H.2
    refine ⟨?_,hb⟩
    by_cases hj:j=i
    · subst j
      simpa [faceBoxLower] using hyi
    · simpa [faceBoxLower,hj] using H.1
  · rw [if_neg hyi,indicator_of_notMem]
    intro h
    exact hyi (by simpa [faceBoxLower] using (h i).1)

lemma faceBoxData_step_model {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i):
    Tendsto (fun r:ℝ=>posBallAvg (stepError (faceBoxData i) 0 1 x (EuclideanSpace.single i 1)) x r)
      (𝓝[>] 0) (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<(1/2:ℝ) by norm_num)] with r hr
  symm
  unfold posBallAvg
  have hE: (∫⁻ y in ball x r,stepError (faceBoxData i) 0 1 x (EuclideanSpace.single i 1) y)=0:=by
    rw [←lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=x) (ε:=r))] with y hy
    unfold stepError
    rw [faceBoxData_local_step i hx (ball_subset_ball hr.2.le hy)]
    split_ifs <;> norm_num
  rw [hE,ENNReal.zero_div]

lemma faceBoxData_max_exact {n:ℕ} (i:Fin (n+1)) {α:ℝ} (hα:0≤α)
    {x:BVSpace (n+1)} (hx:x∈faceDisk i):
    posMax α (fun y=>ENNReal.ofReal (faceBoxData i y)) x=capRate α (EuclideanSpace.single i 1):=by
  let e:=EuclideanSpace.single i (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  apply le_antisymm
  · unfold posMax posApertureAvg
    apply iSup_le;intro r;apply iSup_le;intro z
    split_ifs with hz
    · refine (posBallAvg_mono z r (faceBoxData_le_step i hx)).trans ?_
      have H:=step_average_low_bound (0:ℝ≥0∞) 1 x x z e he hz.1 (by simp) hz.2
      simpa using H
    · exact bot_le
  · have H:=step_model_contact_lower hα (a:=0) (b:=1) (by norm_num) (by norm_num)
      (faceBoxData_measurable i) (faceBoxData_nonneg i) x e he (faceBoxData_step_model i hx)
    simpa using H

lemma faceDisk_volume_null {n:ℕ} (i:Fin (n+1)):volume (faceDisk i)=0:=by
  let e:=EuclideanSpace.single i (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  have H:=axial_hyperplane_null e he 0
  apply measure_mono_null _ H
  intro x hx
  change @inner ℝ _ _ e x=0
  rw [real_inner_comm]
  simpa [e,EuclideanSpace.inner_single_right] using hx.1

lemma faceDisk_Hausdorff_positive {n:ℕ} (i:Fin (n+1)):0<μH[(n:ℝ)] (faceDisk i):=by
  by_contra! h
  have h0:μH[(n:ℝ)] (faceDisk i)=0:=le_antisymm h (zero_le _)
  have H:=dropCoord_Hausdorff_null i h0
  have hsub:ball (0:BVSpace n) (1/2:ℝ)⊆dropCoord i '' faceDisk i:=by
    intro z hz
    let y:=coordinateLine i ((EuclideanSpace.measurableEquiv (Fin n)) z) 0
    have hyi:y i=0:=coordinateLine_same _ _ _
    have hyz:dropCoord i y=z:=by
      ext j
      unfold y
      rw [dropCoord_apply,coordinateLine_other]
      rfl
    have hyNorm:‖y‖=‖z‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succAbove]
      rw [hyi,norm_zero,zero_pow (by norm_num:2≠0),zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [←dropCoord_apply i y j,hyz]
    refine ⟨y,⟨hyi,?_⟩,hyz⟩
    rw [hyNorm]
    simpa only [mem_ball,dist_zero_right] using hz
  exact (measure_ball_pos volume (0:BVSpace n) (by norm_num:0<(1/2:ℝ))).ne'
    (measure_mono_null hsub H)

end
end R136
