import Caloric.ActualBGAnalyticSupermean
import Caloric.ActualBGBarrierClosure
import Caloric.ActualBGLocalApprox
import Caloric.ActualSmoothPolarSeries

/-! Actual analytic PWB resolutivity on the constructed bounded-time
domains with H^n-null exceptional essential boundary. At every
ordinary continuous-data regular point the Brownian value has the
genuine boundary limit. The positive barrier is a real smooth heat
supersolution series, infinite on the exceptional set and
arbitrarily small at every interior pole. Neither resolutivity nor
Brownian-PWB identity is supplied as a premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real Function
set_option maxHeartbeats 1800000

/-- Smooth positive polar series gives the analytic upper class
with arbitrary prescribed excess at any fixed interior pole. -/
theorem bg_upper_le_exit_of_polar_exceptions {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime (n+1)}(hz:z∈Ω)
    {F:Set (SpaceTime (n+1))}(hF:F⊆frontier Ω)(hNull:μH[((n+1:ℕ):ℝ)] F=0)
    (f:SpaceTime (n+1)→ᵇℝ)
    (hGood:∀e∈bgEssentialBoundary Ω \ F,Tendsto (bgExitValue Ω f)
      (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e))):
    bgPerronUpper Ω f z≤(((∫w,f w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal):=by
  let u:=bgExitValue Ω f
  have hU:ContinuousOn u Ω:=bgExitValue_continuousOn hΩ hC hab hTime f
  have hApprox:bgLocalCaloricApprox Ω u:=bgExitValue_localCaloricApprox hΩ hC hab hTime f
  have hL:∀w,-‖f‖≤u w:=fun w=>by
    have hNorm:=bgExitValue_norm_le (Ω:=Ω) f w
    rw [Real.norm_eq_abs,abs_le] at hNorm
    exact hNorm.1
  obtain ⟨d,hd,hBall⟩:=Metric.isOpen_iff.mp hΩ z hz
  have hSep:∀w∈F,d≤dist z w:=by
    intro w hw
    apply le_of_not_gt
    intro hlt
    have hIn:w∈Ω:=hBall (mem_ball.mpr (by rwa [dist_comm]))
    exact (show w∉Ω from (hΩ.frontier_eq.symm ▸ hF hw).2) hIn
  rw [←bgExitValue_eq_caloric hΩ hab hTime hz f]
  change bgPerronUpper Ω f z≤(u z:EReal)
  by_contra! hBad
  -- Every positive error is achieved by an actual upper-class
  -- member, so choose a finite bound strictly below putative U.
  obtain ⟨q,hq₁,hq₂⟩:=exists_between hBad
  have hqFin:q≠⊤:=ne_top_of_lt hq₂
  have hqBot:q≠⊥:=ne_bot_of_gt hq₁
  let η:ℝ:=q.toReal-u z
  have hη:0<η:=by
    apply sub_pos.mpr
    rw [←EReal.coe_lt_coe_iff,EReal.coe_toReal hqFin hqBot]
    exact hq₁
  let C:ℝ:=actualPolarAwayC (n+1) d / actualPolarKernelC (n+1)
  let ε:ℝ:=η/(1+|C|)
  have hε:0<ε:=div_pos hη (by positivity)
  obtain ⟨w,hw,hAe,hInf,hAway⟩:=actual_heat_polar_smooth_series (n:=n+1)
    (by omega) hNull hε
  have hwS:∀j,ContDiff ℝ 2 (w j):=fun j=>(hw j).1
  have hW:∀j y,0≤w j y:=fun j y=>(hw j).2 y |>.1
  have hP:∀j y,physDefect (w j) y≤0:=fun j y=>(hw j).2 y |>.2
  let V:=bgUpperBarrierSum u w
  have hHyper:bgHypertemperature Ω V:=bgUpperBarrierSum_hypertemperature hU hApprox hwS hW hP
  have hBound:∃L:ℝ,∀w∈Ω,(L:EReal)≤V w:=
    ⟨-‖f‖,fun w _=>(EReal.coe_le_coe_iff.mpr (hL w)).trans (bgUpperBarrierSum_ge_base u _ w)⟩
  have hB:bgPerronBoundaryLower Ω f V:=bgUpperBarrierSum_boundary f hwS hW hL hInf hGood
  have hMember:bgPerronUpperClass Ω f V:=⟨hHyper,hBound,hB⟩
  have hS:∑'j,ENNReal.ofReal (w j (paraValue z))≤ENNReal.ofReal η:=by
    refine (hAway z d hd hSep).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCbound:C≤1+|C|:=by linarith [le_abs_self C]
    have hMul:=mul_le_mul_of_nonneg_left hCbound hε.le
    calc
      _=ε*C:=by unfold C;ring
      _≤ε*(1+|C|):=hMul
      _=η:=by unfold ε;field_simp
  have hSmall:=bgUpperBarrierSum_small_at_pole (u:=u) hW z hη.le hS
  have hV:V z≤q:=by
    apply hSmall.trans_eq
    have he:u z+η=q.toReal:=by unfold η;ring
    rw [he,EReal.coe_toReal hqFin hqBot]
  exact hq₂.not_ge ((bgPerronUpper_le_member hMember z).trans hV)

/-- Actual analytic upper and lower are equal to the true Brownian
exit integral for every bounded continuous ambient test, with the
source's actual polar exception and true regular boundary limits. -/
theorem bg_ambient_resolutive {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {F:Set (SpaceTime (n+1))}(hF:F⊆frontier Ω)(hNull:μH[((n+1:ℕ):ℝ)] F=0)
    (hGood:∀f:SpaceTime (n+1)→ᵇℝ,∀e∈bgEssentialBoundary Ω \ F,
      Tendsto (bgExitValue Ω f) (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e)))
    {z:SpaceTime (n+1)}(hz:z∈Ω)(f:SpaceTime (n+1)→ᵇℝ):
    let I:EReal:=((∫w,f w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ)
    bgPerronUpper Ω f z=I ∧ bgPerronLower Ω f z=I:=by
  intro I
  have hUpper(g:SpaceTime (n+1)→ᵇℝ):
      bgPerronUpper Ω g z=(((∫w,g w∂caloricMeasure (wienerMeasure (n+1)) .backward Ω z):ℝ):EReal):=
    le_antisymm (bg_upper_le_exit_of_polar_exceptions hΩ hC hab hTime hz hF hNull g (hGood g))
      (bg_upper_dominates_exit hΩ hC hab hTime hz g)
  refine ⟨hUpper f,?_⟩
  rw [bgPerronLower_neg_upper]
  change -bgPerronUpper Ω (-f:SpaceTime (n+1)→ᵇℝ) z=I
  rw [hUpper (-f),←EReal.coe_neg]
  congr 1
  simp only [BoundedContinuousFunction.neg_apply,integral_neg,neg_neg,I]

/-- Uniqueness of a finite analytic representing measure follows
from its separation by all bounded continuous tests. The Brownian
measure is the actual witness, not the definition of the analytic
PWB functional. -/
theorem bg_ambient_representation_unique {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {F:Set (SpaceTime (n+1))}(hF:F⊆frontier Ω)(hNull:μH[((n+1:ℕ):ℝ)] F=0)
    (hGood:∀f:SpaceTime (n+1)→ᵇℝ,∀e∈bgEssentialBoundary Ω \ F,
      Tendsto (bgExitValue Ω f) (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e)))
    {z:SpaceTime (n+1)}(hz:z∈Ω)(ν:Measure (SpaceTime (n+1)))[IsFiniteMeasure ν]
    (hRep:∀f:SpaceTime (n+1)→ᵇℝ,bgPerronUpper Ω f z=(((∫w,f w∂ν):ℝ):EReal)):
    ν=caloricMeasure (wienerMeasure (n+1)) .backward Ω z:=by
  letI:IsProbabilityMeasure (caloricMeasure (wienerMeasure (n+1)) .backward Ω z):=
    caloricMeasure_probability_of_time_width (wienerLaw_actual (n+1)) hΩ hab hTime .backward hz
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_injective ((hRep f).symm.trans (bg_ambient_resolutive hΩ hC hab hTime hF hNull hGood hz f).1)

end Caloric.Actual
