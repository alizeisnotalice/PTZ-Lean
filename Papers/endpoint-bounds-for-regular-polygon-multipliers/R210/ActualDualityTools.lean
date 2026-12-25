import R210.ActualUpperComplete
import R210.ActualAdjoint
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def dualVector (p:ℝ) (z:ℂ):ℂ:=(↑(‖z‖^(p-2:ℝ)):ℂ)*z

lemma dualVector_norm {p:ℝ} (hp:1<p) (z:ℂ):‖dualVector p z‖=‖z‖^(p-1:ℝ):=by
  by_cases hz:z=0
  · simp [hz,dualVector,Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  have hzn:0<‖z‖:=norm_pos_iff.mpr hz
  unfold dualVector
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
  calc
    _=‖z‖^(p-2:ℝ)*‖z‖^(1:ℝ):=by rw [Real.rpow_one]
    _=_:=by rw [←Real.rpow_add hzn];congr 1;ring

lemma dualVector_pair {p:ℝ} (hp:1<p) (z:ℂ):dualVector p z*star z=(↑(‖z‖^p):ℂ):=by
  by_cases hz:z=0
  · simp [hz,dualVector,Real.zero_rpow (show p≠0 by linarith)]
  have hzn:0<‖z‖:=norm_pos_iff.mpr hz
  unfold dualVector
  have H:z*star z=↑(‖z‖^2):=by rw [Complex.ofReal_pow];exact Complex.mul_conj' z
  rw [mul_assoc,H,←Complex.ofReal_mul]
  congr 1
  rw [←Real.rpow_natCast _ 2,←Real.rpow_add hzn]
  norm_num

lemma dualVector_measurable (p:ℝ):Measurable (dualVector p):=by
  unfold dualVector
  exact (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const _)).mul measurable_id

def dualTest (p:ℝ) (y:Plane→ℂ) (n:ℕ):Plane→ℂ:=spatialTrunc (fun x=>dualVector p (y x)) n

lemma dualTest_norm {p:ℝ} (hp:1<p) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖dualTest p y n x‖=‖spatialTrunc y n x‖^(p-1:ℝ):=by
  unfold dualTest spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ)
  · simp only [indicator_of_mem h];exact dualVector_norm hp _
  · simp [indicator_of_notMem h,Real.zero_rpow (sub_ne_zero.mpr hp.ne')]

lemma dualTest_pair {p:ℝ} (hp:1<p) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    dualTest p y n x*star (y x)=(↑(‖spatialTrunc y n x‖^p):ℂ):=by
  unfold dualTest spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ)
  · simp only [indicator_of_mem h];exact dualVector_pair hp _
  · simp [indicator_of_notMem h,Real.zero_rpow (show p≠0 by linarith)]

lemma bounded_spatialTrunc_mem {f:Plane→ℂ} (hf:Measurable f) {B:ℝ} (hB:∀ x,‖f x‖≤B)
    (p:ℝ≥0∞) (n:ℕ):MemLp (spatialTrunc f n) p volume:=by
  unfold spatialTrunc
  rw [memLp_indicator_iff_restrict measurableSet_closedBall]
  letI:IsFiniteMeasure (volume.restrict (closedBall (0:Plane) (n:ℝ))) :=
    ⟨by simpa using (isCompact_closedBall (0:Plane) (n:ℝ)).measure_lt_top (μ:=(volume:Measure Plane))⟩
  exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

lemma dualTest_mem {p:ℝ} (hp:1<p) {y:Plane→ℂ} (hy:Measurable y) {B:ℝ} (hB:∀ x,‖y x‖≤B)
    (q:ℝ≥0∞) (n:ℕ):MemLp (dualTest p y n) q volume:=by
  exact bounded_spatialTrunc_mem ((dualVector_measurable p).comp hy) (B:=B^(p-1:ℝ))
    (fun x=>by change ‖dualVector p (y x)‖≤_; rw [dualVector_norm hp]; exact Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith)) q n

lemma dualTest_norm_rpow {p q:ℝ} (hpq:p.HolderConjugate q) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖dualTest p y n x‖^q=‖spatialTrunc y n x‖^p:=by
  rw [dualTest_norm hpq.lt,←Real.rpow_mul (norm_nonneg _),hpq.sub_one_mul_conj]

lemma spatialTrunc_p_integrable {p:ℝ} (hp:0<p) {y:Plane→ℂ} (hy:Measurable y) {B:ℝ} (hB:∀ x,‖y x‖≤B) (n:ℕ):
    Integrable (fun x=>‖spatialTrunc y n x‖^p):=by
  have H:=bounded_spatialTrunc_mem hy hB (ENNReal.ofReal p) n
  have h':=(H.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top)
  simpa [ENNReal.toReal_ofReal hp.le] using h'

lemma norm_pair_bound {p q:ℝ} (hpq:p.HolderConjugate q) (f g:L2)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hg:MemLp g (ENNReal.ofReal q) volume):
    ‖inner ℂ f g‖≤(eLpNorm f (ENNReal.ofReal p) volume).toReal*(eLpNorm g (ENNReal.ofReal q) volume).toReal:=by
  rw [realLpNorm_eq hpq.pos hf,realLpNorm_eq hpq.symm.pos hg,L2.inner_def]
  have H:=norm_integral_le_integral_norm (μ:=(volume:Measure Plane)) (fun x=>inner ℂ (f x) (g x))
  have H':(∫ x,‖inner ℂ (f x) (g x)‖)=∫ x,‖f x‖*‖g x‖:=by
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.inner_apply,norm_mul]
    change ‖g x‖*‖star (f x)‖=‖f x‖*‖g x‖
    rw [norm_star,mul_comm]
  rw [H'] at H
  exact H.trans (integral_mul_norm_le_Lp_mul_Lq hpq hf hg)

lemma dual_energy_divide {p q E A:ℝ} (hpq:p.HolderConjugate q) (hE:0≤E) (hA:0≤A)
    (H:E≤A*E^(1/q)):E^(1/p)≤A:=by
  by_cases h:E=0
  · rw [h,Real.zero_rpow (one_div_pos.mpr hpq.pos).ne'];exact hA
  have hpos:0<E:=lt_of_le_of_ne hE (Ne.symm h)
  have hpow:0<E^(1/q):=Real.rpow_pos_of_pos hpos _
  apply (mul_le_mul_right hpow).mp
  rw [←Real.rpow_add hpos,one_div,one_div,hpq.inv_add_inv_eq_one,Real.rpow_one]
  simpa [one_div] using H

end
end R210.Actual
