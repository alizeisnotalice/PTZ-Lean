import R248.ActualFiniteDimEndpoint
import R248.ActualBoundedExtension

/-! The actual compact bounded scalar exterior-shell test of §5. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def shellFrequency (b:GeometricBasis) (k:ℕ):ℝ:=
  (match b with | .ball=>1 | .cube=>Real.pi)*(8:ℝ)^(k+1)

def shellInterval (wfreq:ℝ):Set ℝ:=Icc (1+ (1/1000:ℝ)/wfreq^2) (1+(2/1000:ℝ)/wfreq^2)

def shellTest {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):ℂ:=
  ∑ k∈range K, (shellInterval (shellFrequency b k)).indicator
    (fun _=> (Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)) (‖x‖/r₀)

theorem shellFrequency_pos (b:GeometricBasis) (k:ℕ):0<shellFrequency b k:=by
  unfold shellFrequency
  cases b <;> positivity

theorem shellFrequency_ge_one (b:GeometricBasis) (k:ℕ):1≤shellFrequency b k:=by
  unfold shellFrequency
  have H:1≤(8:ℝ)^(k+1):=one_le_pow₀ (by norm_num)
  cases b
  · simpa using H
  · exact (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) H)

theorem shellIntervals_disjoint (b:GeometricBasis) {k j:ℕ} (hkj:k<j):
    Disjoint (shellInterval (shellFrequency b k)) (shellInterval (shellFrequency b j)):=by
  have hF:8*shellFrequency b k≤shellFrequency b j:=by
    unfold shellFrequency
    let c:ℝ:=match b with | .ball=>1 | .cube=>Real.pi
    have hc:0≤c:=by cases b <;> positivity
    calc
      8*(c*8^(k+1))=c*8^(k+2):=by rw [show k+2=k+1+1 by omega,pow_succ];ring
      _≤c*8^(j+1):=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc
  have hK:=shellFrequency_pos b k
  have hJ:=shellFrequency_pos b j
  have H: (2/1000:ℝ)/(shellFrequency b j)^2 < (1/1000:ℝ)/(shellFrequency b k)^2:=by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hSq:=pow_le_pow_left₀ (by positivity : 0≤8*shellFrequency b k) hF 2
    nlinarith
  apply Set.disjoint_left.mpr
  intro t ht hs
  exact (not_lt_of_ge (ht.1.trans hs.2)) (by linarith)

theorem shellTest_measurable {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ):
    Measurable (shellTest (n:=n) b r₀ K):=by
  unfold shellTest
  apply Finset.measurable_sum
  intro k hk
  let P:Space (n+1)→ℂ:=fun x=>(Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)
  have hP:Measurable P:=Complex.continuous_ofReal.measurable.comp
    (Real.continuous_cos.measurable.comp ((measurable_const.mul (EuclideanSpace.proj (0:Fin (n+1))).continuous.measurable).div continuous_norm.measurable))
  have hR:Measurable (fun x:Space (n+1)=>‖x‖/r₀):=continuous_norm.measurable.div_const _
  have hS:MeasurableSet ((fun x:Space (n+1)=>‖x‖/r₀)⁻¹' shellInterval (shellFrequency b k)):=hR (show MeasurableSet (shellInterval _) from measurableSet_Icc)
  exact hP.indicator hS

theorem shellTest_bounded {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    ‖shellTest b r₀ K x‖≤1:=by
  classical
  let H:=‖x‖/r₀
  by_cases h:∃ k∈Finset.range K,H∈shellInterval (shellFrequency b k)
  · obtain ⟨k,hk,hI⟩:=h
    unfold shellTest
    rw [Finset.sum_eq_single k]
    · rw [indicator_of_mem hI,Complex.norm_real,Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · intro j hj hjk
      apply indicator_of_notMem
      intro hJ
      rcases lt_or_gt_of_ne hjk with hlt|hgt
      · exact Set.disjoint_left.mp (shellIntervals_disjoint b hlt) hJ hI
      · exact Set.disjoint_left.mp (shellIntervals_disjoint b hgt) hI hJ
    · exact fun h=>False.elim (h hk)
  · unfold shellTest
    have he:∀ k∈range K,(shellInterval (shellFrequency b k)).indicator
        (fun _=>(Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)) H=0:=by
      intro k hk
      exact indicator_of_notMem (fun ht=>h ⟨k,hk,ht⟩) _
    rw [Finset.sum_eq_zero he,norm_zero]
    norm_num

theorem shellTest_even {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    shellTest b r₀ K (-x)=shellTest b r₀ K x:=by
  unfold shellTest
  simp only [norm_neg,PiLp.neg_apply,mul_neg,neg_div,Real.cos_neg]

theorem shellTest_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀)
    (x:Space (n+1)) (hx:2*r₀<‖x‖):
    shellTest b r₀ K x=0:=by
  unfold shellTest
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  intro h
  have hK:=shellFrequency_ge_one b k
  have hSq:1≤(shellFrequency b k)^2:=one_le_pow₀ hK
  have hU: (2/1000:ℝ)/(shellFrequency b k)^2 ≤ 2/1000:=
    div_le_self (by norm_num) hSq
  have hR:2<‖x‖/r₀:=(lt_div_iff₀ hr).mpr hx
  linarith [h.2]

theorem shellTest_lower_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀)
    {L:ℝ} (hL:0<L) (hfreq:∀ k∈range K,shellFrequency b k≤L)
    (x:Space (n+1)) (hx:‖x‖<r₀*(1+(1/1000:ℝ)/L^2)):
    shellTest b r₀ K x=0:=by
  unfold shellTest
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  intro h
  have hf:=shellFrequency_pos b k
  have hD: (1/1000:ℝ)/L^2≤(1/1000:ℝ)/(shellFrequency b k)^2:=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hf.le (hfreq k hk) 2)
  have hR:‖x‖/r₀<1+(1/1000:ℝ)/L^2:=(div_lt_iff₀ hr).2 (by nlinarith)
  linarith [h.1]

theorem shellTest_memLp {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀):
    MemLp (shellTest (n:=n) b r₀ K) 2 volume:=by
  have hf:=shellTest_measurable (n:=n) b r₀ K
  have hB:=shellTest_bounded (n:=n) b r₀ K
  have H:=cutoff_memLp (2*r₀) hf hB 2
  apply (memLp_congr_ae ?_).mp H
  exact Eventually.of_forall fun x=>by
    unfold cutoff
    by_cases hx:‖x‖≤2*r₀
    · exact indicator_of_mem (show x∈cutoffRegion (2*r₀) from hx) _
    · rw [indicator_of_notMem (show x∉cutoffRegion (2*r₀) from hx),shellTest_support b K hr x (lt_of_not_ge hx)]

def shellInput {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀):L2Space (n+1):=
  (shellTest_memLp (n:=n) b K hr).toLp _

theorem shellInput_bounded {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀):
    shellInput (n:=n) b K hr∈boundedL2Inputs (n+1):=by
  filter_upwards [(shellTest_memLp (n:=n) b K hr).coeFn_toLp] with x hx
  unfold shellInput
  rw [hx]
  exact shellTest_bounded b r₀ K x

theorem shellInput_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀):
    ∀ᵐ x ∂volume,2*r₀<‖x‖→shellInput (n:=n) b K hr x=0:=by
  filter_upwards [(shellTest_memLp (n:=n) b K hr).coeFn_toLp] with x hx h
  unfold shellInput
  rw [hx]
  exact shellTest_support b K hr x h

theorem shellTest_integrable {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀):
    Integrable (shellTest (n:=n) b r₀ K):=by
  have H:=cutoff_memLp (2*r₀) (shellTest_measurable (n:=n) b r₀ K) (shellTest_bounded b r₀ K) 1
  apply (memLp_one_iff_integrable.mp H).congr
  exact Eventually.of_forall fun x=>by
    unfold cutoff
    by_cases hx:‖x‖≤2*r₀
    · exact indicator_of_mem (show x∈cutoffRegion (2*r₀) from hx) _
    · rw [indicator_of_notMem (show x∉cutoffRegion (2*r₀) from hx),shellTest_support b K hr x (lt_of_not_ge hx)]

theorem shellInput_off_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0<r₀)
    {L:ℝ} (hL:0<L) (hfreq:∀ k∈range K,shellFrequency b k≤L) {S:ℝ}
    (hsep:S<1+(1/1000:ℝ)/L^2):
    ∀ᵐ x∂volume,‖x‖/r₀≤S → riesz (0:Fin (n+1)) (shellInput b K hr) x=
      convolution (classicalKernel (0:Fin (n+1))) (shellTest b r₀ K) x:=by
  have H:=riesz_ae_classical_off_support (0:Fin (n+1)) (shellTest_integrable (n:=n) b K hr)
    (shellTest_measurable b r₀ K) (shellTest_memLp b K hr)
  let δ:=r₀*(1+(1/1000:ℝ)/L^2-S)
  have hδ:0<δ:=mul_pos hr (sub_pos.mpr hsep)
  filter_upwards [H] with x hx hS
  apply hx
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hY:r₀*(1+(1/1000:ℝ)/L^2)≤‖y‖:=le_of_not_gt fun h=>hy (shellTest_lower_support b K hr hL hfreq y h)
  have hX:‖x‖≤r₀*S:=(div_le_iff₀ hr).mp hS |>.trans_eq (mul_comm _ _)
  have H:=norm_sub_norm_le y x
  rw [norm_sub_rev] at H
  unfold δ
  nlinarith

end
end R248.Actual
