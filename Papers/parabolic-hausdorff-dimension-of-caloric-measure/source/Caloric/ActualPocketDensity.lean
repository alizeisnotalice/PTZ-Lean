import Caloric.ActualPocketTail
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Draft true RN density pocket bound. Countably many rational
split times suffice: for each positive duration t choose a rational
s between 7t/16 and 9t/16. Then s(t−s)≥63t²/256,
and 16/63 < 8/π³ by π<3.15. This is rigorous and avoids an
uncountable exceptional set or assuming a sine heat kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

instance intervalRightTimeLaw_finite (a b : ℝ) (z : SpaceTime 1) :
    IsFiniteMeasure (intervalRightTimeLaw a b z) := by unfold intervalRightTimeLaw;infer_instance

def actualPocketRightDensity (a b : ℝ) (z : SpaceTime 1) : ℝ→ℝ≥0∞ :=
  (intervalRightTimeLaw a b z).rnDeriv volume

theorem intervalRight_density_exact {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    volume.withDensity (actualPocketRightDensity a b z)=intervalRightTimeLaw a b z := by
  have h := intervalRightTimeLaw_le_ray hz
  rw [actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz.2)] at h
  exact Measure.withDensity_rnDeriv_eq _ _
    ((Measure.absolutelyContinuous_of_le h).trans (withDensity_absolutelyContinuous _ _))

theorem pocketRight_split_density {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b)
    {s : ℝ≥0} (hs : 0<s) :
    ∀ᵐ t ∂volume,(s:ℝ)<t→actualPocketRightDensity a b z t≤
      ENNReal.ofReal ((b-a)^2/(8*(s:ℝ)))*pocketRayEnvelope s t := by
  let f := actualPocketRightDensity a b z
  let g (t : ℝ) := ENNReal.ofReal ((b-a)^2/(8*(s:ℝ)))*pocketRayEnvelope s t
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := measurable_const.mul (pocketRayEnvelope_measurable s)
  have h : f≤ᵐ[volume.restrict (Ioi (s:ℝ))] g := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
    intro B hB hFin
    rw [Measure.restrict_restrict hB]
    have hBI : MeasurableSet (B∩Ioi (s:ℝ)) := hB.inter measurableSet_Ioi
    rw [←withDensity_apply _ hBI,intervalRight_density_exact hz]
    apply (intervalRight_after_split hz hs hBI inter_subset_right).trans
    rw [←lintegral_const_mul _ (pocketRayEnvelope_measurable _)]
  exact (ae_restrict_iff' measurableSet_Ioi).1 h

theorem pocket_rational_split_constant {a b t s : ℝ} (ht : 0<t)
    (hs1 : 7*t/16<s) (hs2 : s<9*t/16) :
    ((b-a)^2/(8*s))*(1/(2*(t-s)))≤8*(b-a)^2/(π^3*t^2) := by
  have hs : 0<s := by linarith
  have hts : 0<t-s := by linarith
  have hProduct : 63*t^2/256≤s*(t-s) := by
    have h := mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hs2.le)
    nlinarith
  have hPi : π^3≤63/2 := by
    calc
      _≤(3.15:ℝ)^3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
      _≤_ := by norm_num
  have hD : π^3*t^2≤128*s*(t-s) := by
    nlinarith [mul_le_mul_of_nonneg_right hPi (sq_nonneg t)]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg (b-a))]

/-- The literal right-endpoint killed-interval estimate used in
Lemma 6. Density is a genuine Radon–Nikodym derivative of the
actual interval first-exit time restricted to the exit side. -/
theorem actual_right_pocket_density_bound {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    ∀ᵐ t ∂volume,0<t→actualPocketRightDensity a b z t≤
      ENNReal.ofReal (8*(b-a)^2/(π^3*t^2)) := by
  have hAll : ∀ᵐ t : ℝ ∂volume,∀ q : ℚ,0<(q:ℝ)→(q:ℝ)<t→
      actualPocketRightDensity a b z t≤
        ENNReal.ofReal ((b-a)^2/(8*(q:ℝ)))*pocketRayEnvelope q t := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq:0<(q:ℝ)
    · let s : ℝ≥0 := ⟨q,hq.le⟩
      exact (pocketRight_split_density hz (show 0<s from hq)).mono (fun t ht _=>ht)
    · exact ae_of_all _ fun t hh=>False.elim (hq hh)
  filter_upwards [hAll] with t ht ht0
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show (7*t/16:ℝ)<9*t/16 by linarith)
  have hq : 0<(q:ℝ) := by linarith
  have hqt : (q:ℝ)<t := by linarith
  apply (ht q hq hqt).trans
  rw [pocketRayEnvelope,if_pos hqt,←ENNReal.ofReal_mul (by positivity : 0≤(b-a)^2/(8*(q:ℝ)))]
  exact ENNReal.ofReal_le_ofReal (pocket_rational_split_constant ht0 hq1 hq2)


end Caloric.Actual
