import R210.ActualShearNormalize
import R210.ActualFineCenters
import R210.ActualSmoothDiskProfiles
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def fineBump : ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
def verticalBump : ContDiffBump (0:ℝ):=⟨3000000,3000001,by norm_num,by norm_num⟩

def groupSlope {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):ℝ:=
  if H:(groupActive m k).Nonempty then
    -(fineCenter m H.choose)/R210.upperArc (fineCenter m H.choose) else 0

lemma groupSlope_bound {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):|groupSlope m k|≤10:=by
  unfold groupSlope
  split_ifs with H
  · exact arcSlope_bound H.choose_spec.1.2
  · norm_num

lemma groupSlope_error {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (hi:i∈groupActive m k):
    |groupSlope m k+fineCenter m i/R210.upperArc (fineCenter m i)|≤1010*dyadicD m*coarseH j:=by
  have H:(groupActive m k).Nonempty:=⟨i,hi⟩
  unfold groupSlope
  rw [dif_pos H]
  have HH:=slope_lipschitz hi.1.2 H.choose_spec.1.2
  rw [show -fineCenter m H.choose/R210.upperArc (fineCenter m H.choose)+fineCenter m i/R210.upperArc (fineCenter m i)=
    fineCenter m i/R210.upperArc (fineCenter m i)-fineCenter m H.choose/R210.upperArc (fineCenter m H.choose) by ring]
  refine HH.trans ?_
  have h1:=same_block_center_close m i H.choose hi.1.1 H.choose_spec.1.1 (hi.2.trans H.choose_spec.2.symm)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)

def groupShear {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):Plane≃ₗ[ℝ]Plane:=
  shearEquiv (fineH m) ((coarseH j)^2) (groupSlope m k) (fineH_pos m) (sq_pos_of_pos (coarseH_pos j))

def packetCenter {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Plane:=!₂[fineCenter m i,R210.upperArc (fineCenter m i)]

lemma fine_active_param_bound {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (hi:i∈groupActive m k):
    ∀ a:Fin 12,|fineParameters (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k) a|≤10000:=by
  apply fine_parameter_bound (hi.1.2.trans (by norm_num)) (fineH_pos m) (coarseH_pos j) (coarseH_le_one j)
    _ (dyadicD_pos m) _ (groupSlope_bound m k) (groupSlope_error m k i hi)
    (lt_of_lt_of_le (by norm_num) (upperArc_large hi.1.2)) upperArc_le_one
  · rw [fineH_eq];exact (div_le_self (coarseH_pos j).le (dyadicD_one m))
  · rw [fineH_eq];exact div_mul_cancel₀ _ (dyadicD_pos m).ne'

def fineBase (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j):𝓢(Plane,ℂ):=
  if i∈groupActive m k then normalizedPacketSchwartz bandProfile Q bandProfile_smooth hQ fineBump verticalBump
    (fineParameters (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)) else 0

lemma fineBase_support (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    tsupport (⇑(fineBase Q hQ m k i))⊆packetBox fineBump verticalBump:=by
  unfold fineBase
  split_ifs
  · exact normalizedPacketSchwartz_tsupp _ _ _ _ _ _ _
  · change closure (Function.support (fun _ :Plane=>(0:ℂ)))⊆_
    simp

lemma fineBase_compact (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    HasCompactSupport (⇑(fineBase Q hQ m k i)):=
  (packetBox_compact _ _).of_isClosed_subset isClosed_closure (fineBase_support Q hQ m k i)

def finePacket (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j):Spectrum:=
  spectrumOfSchwartz (pullSchwartz (groupShear m k)
    (translateCompactSchwartz (fineBase Q hQ m k i) (fineBase_compact Q hQ m k i)
      (groupShear m k (packetCenter m i))))

lemma finePacket_fn (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j) (ξ:Plane):
    finePacket Q hQ m k i ξ=
      if i∈groupActive m k then
      (↑(bandFn j ξ*Q ξ*fineBump ((ξ 0-fineCenter m i)/fineH m)*
        verticalBump ((ξ 1-R210.upperArc (fineCenter m i)-groupSlope m k*(ξ 0-fineCenter m i))/(coarseH j)^2)):ℂ)
      else 0:=by
  unfold finePacket
  change pullSchwartz (groupShear m k) (translateCompactSchwartz _ _ _) ξ=_
  rw [pullSchwartz_apply,translateCompactSchwartz_apply]
  unfold fineBase
  split_ifs with H
  · rw [normalizedPacketSchwartz_apply]
    unfold normalizedPacketFamily
    have H1:=fine_normalizedPoly (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)
      (fineH_pos m) (coarseH_pos j) (H.1.2.trans (by norm_num)) ξ
    have H2:=fine_normalizedAffine (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)
      (fineH_pos m) (coarseH_pos j) ξ
    change normalizedPoly _ (groupShear m k ξ-groupShear m k (packetCenter m i))=_ at H1
    change normalizedAffine _ (groupShear m k ξ-groupShear m k (packetCenter m i))=_ at H2
    dsimp only
    rw [H1,H2]
    have H3:groupShear m k ξ-groupShear m k (packetCenter m i)=groupShear m k (ξ-packetCenter m i):=by rw [map_sub]
    rw [H3]
    unfold groupShear
    rw [shearEquiv_apply]
    simp [packetCenter,PiLp.sub_apply,bandFn,radialDeficit]
  · rfl

lemma finePacket_bound (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (ξ:Plane):
    ‖finePacket Q hQ m k i ξ‖≤1:=by
  rw [finePacket_fn]
  split_ifs
  · rw [Complex.norm_real]
    simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg fineBump.nonneg,abs_of_nonneg verticalBump.nonneg]
    have H0:=mul_le_mul (bandProfile_bound (radialDeficit ξ/(coarseH j)^2)) (hQb ξ) (abs_nonneg _) (by norm_num:0≤(1:ℝ))
    have H1':|bandFn j ξ| * |Q ξ|≤1:=by simpa [bandFn] using H0
    have H2': |bandFn j ξ| * |Q ξ| * fineBump ((ξ 0-fineCenter m i)/fineH m)≤1:=by
      simpa using mul_le_mul H1' fineBump.le_one fineBump.nonneg (by norm_num:0≤(1:ℝ))
    exact (mul_le_mul H2' verticalBump.le_one verticalBump.nonneg (by norm_num:0≤(1:ℝ))).trans_eq (by ring)

  · simp

lemma finePacket_nonzero (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j) (ξ:Plane) (h:finePacket Q hQ m k i ξ≠0):
    i∈groupActive m k ∧ bandFn j ξ≠0∧ |ξ 0-fineCenter m i|≤2*fineH m:=by
  rw [finePacket_fn] at h
  split_ifs at h with H
  · refine ⟨H,?_,?_⟩
    · intro hh;rw [hh,zero_mul,zero_mul,zero_mul,Complex.ofReal_zero] at h;exact h rfl
    · by_contra hn
      have hW:fineBump ((ξ 0-fineCenter m i)/fineH m)=0:=fineBump.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (fineH_pos m)]
        exact (le_div_iff₀ (fineH_pos m)).mpr (le_of_not_ge hn))
      simp [hW] at h
  · exact (h rfl).elim

end
end R210.Actual
