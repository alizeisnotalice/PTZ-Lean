import Caloric.ActualLowerRetainedDomain
import Caloric.ActualSelectionLimitLaw

/-! Same actual connected lower-domain assembly with the literal
selection exhaustion only before seven. Only the [1/128,6] mass is
used; no extension of the selected gauge to the late singular mass
is imposed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

theorem actualLower_selected_coordinate_open_block {n:ℕ}(i:Fin (n+1)){D:Set (SpaceTime 1)}(hD:IsClosed D)
    (hPole:renewalRightPole∉D)
    (σ:ℕ→Measure (SpaceTime 1))
    (hσle:∀N,σ N≤caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole)
    (hExh:(⨆N,σ N (actualTimeBand (1/128) 6))=
      caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole (actualTimeBand (1/128) 6))
    (hMass:(1/32768:ℝ≥0∞)<caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole (actualTimeBand (1/128) 6))
    {s:ℝ≥0}{A:ℝ}(hs:0<s)(hA:0≤A)
    (hBall:∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ →
      σ N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    let Ω:=actualCoordinateProject i ⁻¹' actualLowerComponent D
    let z:=actualCoordinateMerge i (renewalRightPole,0)
    IsOpen Ω∧IsConnected Ω∧z∈Ω∧
      ((s+(n:ℝ≥0)):ℝ≥0∞)≤parabolicUpperDim (caloricMeasure (wienerMeasure (n+1)) .forward Ω z):=by
  intro Ω z
  let μ:=caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole
  let B:=actualTimeBand (n:=1) (1/128) 6
  let U:=actualLowerTerminalDomain D
  let O:=actualLowerComponent D
  have hO:=actualLowerComponent_open hD
  have hPoleO:=actualLowerRightPole_inside hPole
  have hProj:actualCoordinateProject i z=renewalRightPole:=actualCoordinateProject_merge i _
  have hPoleU:renewalRightPole∈U:=connectedComponentIn_subset _ _ hPoleO
  refine ⟨hO.preimage (actualCoordinateProject_continuous i),actualCoordinateProduct_connected i (actualLowerComponent_connected hPole),
    ?_,?_⟩
  · change actualCoordinateProject i z∈O
    rwa [hProj]
  have hSup:(1/32768:ℝ≥0∞)<⨆N,σ N B:=by rw [hExh];exact hMass
  obtain ⟨N,hN⟩:=lt_iSup_iff.mp hSup
  let ν:Measure (SpaceTime 1):=(σ N).restrict B
  have hP:0<ν univ:=by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact (by norm_num:0<(1/32768:ℝ≥0∞)).trans hN
  have hBspec:B⊆{y:SpaceTime 1|timeValue y.2<7}:=fun y hy=>hy.2.trans_lt (by norm_num:(6:ℝ)<7)
  have hNu:ν≤caloricMeasure (wienerMeasure 1) .forward O renewalRightPole:=by
    have h1:ν≤μ.restrict {y|timeValue y.2<7}:=Measure.restrict_mono hBspec (hσle N)
    have h2:=actualBlockTerminal_exit (wienerMeasure 1) hD 7 renewalRightPole
    have hEq:caloricMeasure (wienerMeasure 1) .forward O renewalRightPole=
        caloricMeasure (wienerMeasure 1) .forward U renewalRightPole:=
      actual_component_caloric .forward (actualLowerTerminal_open hD) hPoleO
    rw [hEq]
    exact h1.trans h2
  have hTime:∀ᵐ y∂ν,timeValue y.2≠timeValue z.2:=by
    filter_upwards [ae_restrict_mem (μ:=σ N) (actualTimeBand_closed _ _).measurableSet] with y hy
    have hT:timeValue z.2=0:=rfl
    intro h
    have hLow:1/128≤timeValue y.2:=hy.1
    rw [h,hT] at hLow
    norm_num at hLow
  obtain ⟨C,δ,hC,hδ,hB⟩:=hBall N
  have hBallν:∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ →
      ν (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r):=fun x r hr hrδ=>
    ((Measure.restrict_le_self (μ:=σ N) (s:=B)) (ball x r)).trans (hB x r hr hrδ)
  have hIn:actualCoordinateProject i z∈O:=by rwa [hProj]
  have hNu':ν≤caloricMeasure (wienerMeasure 1) .forward O (actualCoordinateProject i z):=by rwa [hProj]
  exact actual_retained_coordinate_upperDim i .forward hO hIn ν hNu' hP hTime hs hA hC hδ hBallν


end Caloric.Actual
