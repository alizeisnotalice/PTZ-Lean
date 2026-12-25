import R263.ActualNormFinite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma radius_eq_zero {d:ℕ} (x:Space d):radius x=0 ↔ x=0 := by
  let e:=EuclideanSpace.measurableEquiv (Fin d)
  have h:radius x=‖e.symm x‖:=by rw [← radius_eq_euclidean,e.apply_symm_apply]
  rw [h,norm_eq_zero]
  constructor
  · intro h
    have H:=congrArg e h
    simpa using H
  · rintro rfl
    rfl

lemma poissonKernel_section_integrable {d:ℕ} {t:ℝ} (ht:0<t) (x:Space d):
    Integrable (poissonKernel d t x) volume := by
  refine ⟨(poissonKernel_measurable.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [← ofReal_norm,Real.norm_of_nonneg (poissonKernel_pos ht x _).le]
  change (∫⁻ z,poissonDensity t x z)<⊤
  rw [poissonDensity_mass ht]
  norm_num

lemma poissonKernel_uniform_bound {d:ℕ} {t:ℝ} (ht:0<t) (x z:Space d):
    poissonKernel d t x z ≤ Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2)*t/(t^2)^(((d:ℝ)+1)/2) := by
  unfold poissonKernel
  apply div_le_div_of_nonneg_left (by have h:=Gamma_pos_of_pos (show 0<((d:ℝ)+1)/2 by positivity);positivity)
    (Real.rpow_pos_of_pos (sq_pos_of_pos ht) _)
  exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (radiusSq_nonneg _)) (by positivity)

lemma real_norm_le_one_add_rpow {p:ℝ} (hp:1<p) (a:ℝ) (ha:0≤a):a≤1+a^p := by
  by_cases h:a≤1
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))
  · exact ((by simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith :1≤a) hp.le)):a≤a^p).trans (le_add_of_nonneg_left zero_le_one)

lemma poissonKernel_mul_norm_integrable {d:ℕ} {t p:ℝ} (ht:0<t) (hp:1<p) (x:Space d)
    {f:Space d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    Integrable (fun z=>poissonKernel d t x z*‖f z‖) volume := by
  let B:=Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2)*t/(t^2)^(((d:ℝ)+1)/2)
  have hp0:0<p:=by linarith
  have hF:Integrable (fun z=>‖f z‖^p) volume :=by
    simpa [ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hk:=poissonKernel_section_integrable ht x
  have hmeas := hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.norm
  apply (hk.add (hF.const_mul B)).mono' hmeas
  apply Eventually.of_forall
  intro z
  have hK:0≤poissonKernel d t x z:=(poissonKernel_pos ht x z).le
  change ‖poissonKernel d t x z*‖f z‖‖≤poissonKernel d t x z+B*‖f z‖^p
  rw [Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  calc
    _≤poissonKernel d t x z*(1+‖f z‖^p):=mul_le_mul_of_nonneg_left (real_norm_le_one_add_rpow hp _ (norm_nonneg _)) hK
    _=poissonKernel d t x z+poissonKernel d t x z*‖f z‖^p:=by ring
    _≤poissonKernel d t x z+B*‖f z‖^p:=add_le_add_left (mul_le_mul_of_nonneg_right
      (poissonKernel_uniform_bound ht x z) (Real.rpow_nonneg (norm_nonneg _) _)) _

lemma poissonKernel_continuousAt {d:ℕ} {a:ℝ×Space d} (ht:0<a.1) (z:Space d):
    ContinuousAt (fun b:ℝ×Space d=>poissonKernel d b.1 b.2 z) a := by
  unfold poissonKernel
  have hA:0<a.1^2+radiusSq (a.2-z):=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (radiusSq_nonneg _)
  have hD:ContinuousAt (fun b:ℝ×Space d=>b.1^2+radiusSq (b.2-z)) a:=by unfold radiusSq;fun_prop
  apply (continuousAt_const.mul continuousAt_fst).div
    (hD.rpow_const (ne_of_gt hA |> Or.inl))
  exact ne_of_gt (Real.rpow_pos_of_pos hA _)

lemma poissonKernel_time_compare {d:ℕ} {t t0:ℝ} (ht0:0<t0) (hlo:t0/2<t) (hhi:t<2*t0)
    (x z:Space d):
    poissonKernel d t x z≤2*(4:ℝ)^(((d:ℝ)+1)/2)*poissonKernel d t0 x z := by
  have ht:0<t:=by linarith
  let m:ℝ:=((d:ℝ)+1)/2
  let C:=Gamma m/Real.pi^m
  let A:=t^2+radiusSq (x-z)
  let B:=t0^2+radiusSq (x-z)
  have hm:0 < m:=by dsimp[m];positivity
  have hC:0 < C:=div_pos (Gamma_pos_of_pos hm) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hA:0 < A:=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (radiusSq_nonneg _)
  have hB:0 < B:=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht0) (radiusSq_nonneg _)
  have hAB:B≤4*A:=by
    dsimp[A,B]
    nlinarith only [radiusSq_nonneg (x-z),mul_nonneg (show 0≤2*t-t0 by linarith) (show 0≤2*t+t0 by linarith)]
  have H:=Real.rpow_le_rpow hB.le hAB hm.le
  rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) hA.le] at H
  change C*t/A^m≤2*(4:ℝ)^m*(C*t0/B^m)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)).mpr
  calc
    _ ≤ C*(2*t0)*B^m:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi.le hC.le) (Real.rpow_nonneg hB.le _)
    _ ≤ C*(2*t0)*((4:ℝ)^m*A^m):=mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ :=by ring

lemma poissonKernel_local_compare {d:ℕ} {t t0:ℝ} (ht0:0<t0) (hlo:t0/2<t) (hhi:t<2*t0)
    (x y z:Space d) (hxy:radius (y-x)<t0):
    poissonKernel d t y z≤(10:ℝ)^(((d:ℝ)+1)/2)*(2*(4:ℝ)^(((d:ℝ)+1)/2))*poissonKernel d t0 x z := by
  have ht:0<t:=by linarith
  have H:=cone_density_compare ht (by norm_num:0≤(2:ℝ)) x y z (hxy.le.trans (by linarith))
  simp only [show 2+2*(2:ℝ)^2=10 by norm_num,poissonDensity] at H
  rw [← ENNReal.ofReal_mul (by positivity)] at H
  have hK:0≤poissonKernel d t x z:=(poissonKernel_pos ht x z).le
  have J:poissonKernel d t y z≤(10:ℝ)^(((d:ℝ)+1)/2)*poissonKernel d t x z:=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(10:ℝ)^(((d:ℝ)+1)/2)*poissonKernel d t x z)).mp H
  have h:=mul_le_mul_of_nonneg_left (poissonKernel_time_compare ht0 hlo hhi x z) (Real.rpow_nonneg (by norm_num:0≤(10:ℝ)) (((d:ℝ)+1)/2))
  exact J.trans (h.trans_eq (by ring))

theorem poissonP_continuousAt {d:ℕ} {p:ℝ} (hp:1<p) {f:Space d→ℂ}
    (hf:MemLp f (ENNReal.ofReal p) volume) (a:ℝ×Space d) (ht:0<a.1):
    ContinuousAt (fun b:ℝ×Space d=>poissonP b.1 f b.2) a := by
  let C:ℝ:=(10:ℝ)^(((d:ℝ)+1)/2)*(2*(4:ℝ)^(((d:ℝ)+1)/2))
  have hC:0≤C:=by dsimp[C];positivity
  unfold ContinuousAt poissonP
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z=>C*(poissonKernel d a.1 a.2 z*‖f z‖))
  · apply Eventually.of_forall
    intro b
    have hK:Measurable (poissonKernel d b.1 b.2):=
      poissonKernel_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact (Complex.continuous_ofReal.measurable.comp hK).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · have h1:∀ᶠ b:ℝ×Space d in 𝓝 a,a.1/2<b.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds (by linarith):Ioi (a.1/2)∈𝓝 a.1)
    have h2:∀ᶠ b:ℝ×Space d in 𝓝 a,b.1<2*a.1 :=
      continuousAt_fst.eventually (Iio_mem_nhds (by linarith):Iio (2*a.1)∈𝓝 a.1)
    have h3:ContinuousAt (fun b:ℝ×Space d=>radius (b.2-a.2)) a:=
      radius_continuous.continuousAt.comp (continuousAt_snd.sub continuousAt_const)
    have h3':∀ᶠ b:ℝ×Space d in 𝓝 a,radius (b.2-a.2)<a.1:=h3.eventually (Iio_mem_nhds
      (by simpa [(radius_eq_zero (0:Space d)).mpr rfl] using ht))
    filter_upwards [h1,h2,h3'] with b hlo hhi hxy
    exact Eventually.of_forall fun z=>by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (poissonKernel_pos (by linarith :0<b.1) b.2 z).le]
      exact (mul_le_mul_of_nonneg_right (poissonKernel_local_compare ht hlo hhi a.2 b.2 z hxy) (norm_nonneg _)).trans_eq (by unfold C;ring)
  · exact (poissonKernel_mul_norm_integrable ht hp a.2 hf).const_mul C
  · apply Eventually.of_forall
    intro z
    exact ((Complex.continuous_ofReal.continuousAt.comp (poissonKernel_continuousAt ht z)).mul continuousAt_const).tendsto

end
end R263
