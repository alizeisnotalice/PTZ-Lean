import Caloric.ActualEssentialBoundary
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Comap

/-! Genuine boundary-subspace Dirichlet data. The essential boundary
need not be closed. Use the actual Brownian measure's verified support
and comap to the true Borel subspace, rather than a globally continuous
extension of arbitrary essential-boundary data. This is the stochastic
boundary limit, not the unformalized analytic BG resolutivity theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

def actualEssentialExitMeasure {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):
    Measure (bgEssentialBoundary Ω):=
  (caloricMeasure (wienerMeasure n) .backward Ω z).comap Subtype.val

theorem actual_essential_exit_probability {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω):
    IsProbabilityMeasure (actualEssentialExitMeasure Ω z):=by
  let μ:=caloricMeasure (wienerMeasure n) .backward Ω z
  letI:IsProbabilityMeasure μ:=caloricMeasure_probability_of_time_width
    (wienerLaw_actual n) hΩ hab hTime .backward hz
  apply (MeasurableEmbedding.subtype_coe (bgEssentialBoundary_measurable Ω)).isProbabilityMeasure_comap
  rw [ae_iff]
  rw [Subtype.range_coe]
  change μ (bgEssentialBoundary Ω)ᶜ=0
  exact actual_caloric_essential_support hΩ hz

theorem actual_essential_exit_ball_eq {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω)(q:bgEssentialBoundary Ω)(r:ℝ):
    actualEssentialExitMeasure Ω z (ball q r)=
      caloricMeasure (wienerMeasure n) .backward Ω z (ball q.val r):=by
  let μ:=caloricMeasure (wienerMeasure n) .backward Ω z
  have hE:=MeasurableEmbedding.subtype_coe (bgEssentialBoundary_measurable Ω)
  unfold actualEssentialExitMeasure
  rw [hE.comap_apply]
  have he:(Subtype.val:bgEssentialBoundary Ω→SpaceTime n) '' ball q r=
      ball q.val r∩bgEssentialBoundary Ω:=by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.2⟩
    · rintro ⟨hw,hIn⟩
      exact ⟨⟨w,hIn⟩,hw,rfl⟩
  rw [he]
  change μ (ball q.val r∩bgEssentialBoundary Ω)=μ (ball q.val r)
  have hAE:∀ᵐw∂μ,w∈bgEssentialBoundary Ω:=by
    rw [ae_iff]
    exact actual_caloric_essential_support hΩ hz
  apply measure_congr
  filter_upwards [hAE] with w hw
  simp [hw]

theorem actual_essential_boundary_test {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (q:bgEssentialBoundary Ω)
    (hReg:wienerMeasure n (actualImmediateReturn .backward Ω q.val)=1)
    (zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈Ω)(hz:Tendsto zj atTop (𝓝 q.val))
    (φ:bgEssentialBoundary Ω→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂actualEssentialExitMeasure Ω (zj j)) atTop (𝓝 (φ q)):=by
  let μ(j:ℕ):ProbabilityMeasure (bgEssentialBoundary Ω):=
    ⟨actualEssentialExitMeasure Ω (zj j),actual_essential_exit_probability hΩ hab hTime (hInside j)⟩
  let ν:ProbabilityMeasure (bgEssentialBoundary Ω):=⟨Measure.dirac q,Measure.dirac.isProbabilityMeasure⟩
  have hConv:Tendsto μ atTop (𝓝 ν):=by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    change Measure.dirac q G≤liminf (fun j=>actualEssentialExitMeasure Ω (zj j) G) atTop
    rw [Measure.dirac_apply' _ hG.measurableSet]
    by_cases hqG:q∈G
    · obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hG q hqG
      simp only [indicator_of_mem hqG,Pi.one_apply]
      have h:=actual_regular_exit_ball_liminf hΩ hC q.val hReg zj hz hr
      rw [←h]
      exact liminf_le_liminf (Eventually.of_forall fun j=>by
        rw [←actual_essential_exit_ball_eq hΩ (hInside j) q r]
        exact measure_mono hBall)
    · simp [hqG]
  have h:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hConv φ
  change Tendsto (fun j=>∫w,φ w∂actualEssentialExitMeasure Ω (zj j)) atTop
    (𝓝 (∫w,φ w∂Measure.dirac q)) at h
  simpa only [integral_dirac] using h

end Caloric.Actual
