import R210.ActualNormalizedPackets
import R210.ActualDyadicAnnulus
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def radialDeficit (x:Plane):ℝ:=1-(x 0)^2-(x 1)^2

lemma radialDeficit_norm (x:Plane):radialDeficit x=1-‖x‖^2:=by
  unfold radialDeficit
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp [Real.norm_eq_abs,sq_abs]
  ring

lemma coarseH_eq (j:ℕ):coarseH j=((2:ℝ)^j)⁻¹:=by
  unfold coarseH
  rw [pow_succ]
  field_simp <;> ring

lemma coarseH_le_one (j:ℕ):coarseH j≤1:=by
  rw [coarseH_eq,←one_div]
  apply (div_le_iff₀ (pow_pos (by norm_num:0<(2:ℝ)) _)).mpr
  simpa using (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j))

lemma coarseH_succ (j:ℕ):coarseH (j+1)=coarseH j/2:=by
  simp [coarseH_eq,pow_succ,div_eq_mul_inv] <;> ring

def discStep (t:ℝ):ℝ:=Real.smoothTransition (t-16)
def bandProfile (t:ℝ):ℝ:=discStep t-discStep (t/4)
def boundaryProfile (t:ℝ):ℝ:=(1-discStep t)*Real.smoothTransition (t+1)

lemma discStep_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) discStep:=Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
lemma bandProfile_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) bandProfile:=
  discStep_smooth.sub (discStep_smooth.comp (contDiff_id.div_const _))
lemma boundaryProfile_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) boundaryProfile:=
  (contDiff_const.sub discStep_smooth).mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

lemma discStep_bounds (t:ℝ):discStep t∈Icc (0:ℝ) 1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma bandProfile_bound (t:ℝ):|bandProfile t|≤1:=by
  unfold bandProfile;exact abs_le.mpr ⟨by linarith [(discStep_bounds t).1,(discStep_bounds (t/4)).2],by linarith [(discStep_bounds t).2,(discStep_bounds (t/4)).1]⟩
lemma boundaryProfile_bound (t:ℝ):|boundaryProfile t|≤1:=by
  unfold boundaryProfile
  rw [abs_mul,abs_of_nonneg (by linarith [(discStep_bounds t).2]),abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul (by linarith [(discStep_bounds t).1] :1-discStep t≤1) (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by norm_num)).trans_eq (by ring)

lemma discStep_zero {t:ℝ} (h:t≤16):discStep t=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
lemma discStep_one {t:ℝ} (h:17≤t):discStep t=1:=Real.smoothTransition.one_of_one_le (by linarith)
lemma bandProfile_support {t:ℝ} (h:bandProfile t≠0):16<t∧t<68:=by
  constructor
  · by_contra! hn;apply h;unfold bandProfile;rw [discStep_zero hn,discStep_zero (by linarith),sub_self]
  · by_contra! hn;apply h;unfold bandProfile;rw [discStep_one (by linarith),discStep_one (by linarith),sub_self]
lemma boundaryProfile_support {t:ℝ} (h:boundaryProfile t≠0): -1<t∧t<17:=by
  constructor
  · by_contra! hn;apply h;unfold boundaryProfile;rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  · by_contra! hn;apply h;unfold boundaryProfile;rw [discStep_one hn,sub_self,zero_mul]
lemma boundaryProfile_inside {t:ℝ} (ht:0≤t):boundaryProfile t=1-discStep t:=by
  unfold boundaryProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

def smoothDiskFn (j:ℕ) (x:Plane):ℂ:=↑(discStep (radialDeficit x/(coarseH j)^2))
def bandFn (j:ℕ) (x:Plane):ℝ:=bandProfile (radialDeficit x/(coarseH j)^2)
def boundaryFn (j:ℕ) (x:Plane):ℝ:=boundaryProfile (radialDeficit x/(coarseH j)^2)

lemma band_telescoping (j:ℕ) (x:Plane):
    smoothDiskFn (j+1) x-smoothDiskFn j x=(bandFn (j+1) x:ℂ):=by
  unfold smoothDiskFn bandFn bandProfile
  rw [Complex.ofReal_sub]
  congr 1
  congr 1
  rw [coarseH_succ]
  field_simp [(coarseH_pos j).ne']
  ring

lemma smoothDiskFn_smooth (j:ℕ):ContDiff ℝ (↑(⊤:ℕ∞)) (smoothDiskFn j):=by
  unfold smoothDiskFn
  apply Complex.ofRealCLM.contDiff.comp
  exact discStep_smooth.comp (by unfold radialDeficit;fun_prop)

lemma smoothDiskFn_support (j:ℕ) (x:Plane) (h:x∉closedBall (0:Plane) 1):smoothDiskFn j x=0:=by
  unfold smoothDiskFn
  rw [radialDeficit_norm,discStep_zero,Complex.ofReal_zero]
  have hx:1<‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using h
  apply div_le_iff₀ (sq_pos_of_pos (coarseH_pos j)) |>.mpr
  nlinarith [sq_nonneg (coarseH j)]

def smoothDiskSchwartz (j:ℕ):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (smoothDiskFn j) (smoothDiskFn_smooth j)
    (HasCompactSupport.intro (isCompact_closedBall _ _) (smoothDiskFn_support j))

lemma smoothDiskSchwartz_apply (j:ℕ) (x:Plane):smoothDiskSchwartz j x=smoothDiskFn j x:=rfl

lemma band_actual_support {j:ℕ} {x:Plane} (h:bandFn j x≠0):
    ‖x‖≤1∧16*(coarseH j)^2<radialDeficit x∧radialDeficit x<68*(coarseH j)^2:=by
  have H:=bandProfile_support h
  have hD:=sq_pos_of_pos (coarseH_pos j)
  have H1:16*(coarseH j)^2<radialDeficit x:=(lt_div_iff₀ hD).mp H.1
  have H2:radialDeficit x<68*(coarseH j)^2:=(div_lt_iff₀ hD).mp H.2
  exact ⟨by rw [radialDeficit_norm] at H1;nlinarith [norm_nonneg x],H1,H2⟩

lemma band_scale_overlap {j k:ℕ} {x:Plane} (hj:bandFn j x≠0) (hk:bandFn k x≠0):j≤k+2∧k≤j+2:=by
  have H1:=band_actual_support hj
  have H2:=band_actual_support hk
  have H (j k:ℕ) (h:k+2<j) :68*(coarseH j)^2≤16*(coarseH k)^2:=by
    have hP:(2:ℝ)^k*8≤2^j:=by
      rw [←show (2:ℝ)^3=8 by norm_num,←pow_add]
      exact pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega)
    have Hpos:0<(2:ℝ)^k:=pow_pos (by norm_num) _
    have Hpos':0<(2:ℝ)^j:=pow_pos (by norm_num) _
    have HH:coarseH j≤coarseH k/8:=by
      rw [coarseH_eq,coarseH_eq]
      rw [←one_div,←one_div]
      rw [div_div]
      exact (div_le_div_iff₀ Hpos' (mul_pos Hpos (by norm_num))).mpr (by simpa using hP)
    have Hsq:=pow_le_pow_left₀ (coarseH_pos j).le HH 2
    rw [div_pow] at Hsq
    nlinarith [sq_nonneg (coarseH k)]
  constructor
  · apply le_of_not_gt
    intro hh
    linarith [H j k hh,H1.2.2,H2.2.1]
  · apply le_of_not_gt
    intro hh
    linarith [H k j hh,H2.2.2,H1.2.1]

end
end R210.Actual
