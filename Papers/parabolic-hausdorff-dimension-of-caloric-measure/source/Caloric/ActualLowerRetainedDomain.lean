import Caloric.ActualLowerRetainedMass
import Caloric.ActualLowerCoordinateDimension

/-! Literal lower-domain assembly from the actual exhausted
selected reference laws. A one-dimensional connected component,
its terminal time cap, and the product with free coordinates
are genuine domains; no retained law is reinterpreted as an
entire hit distribution. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

def actualCoordinateHomeomorph {n:ℕ}(i:Fin (n+1)): (SpaceTime 1×Spatial n)≃ₜ SpaceTime (n+1) where
  toFun:=actualCoordinateMerge i
  invFun:=fun z=>(actualCoordinateProject i z,actualCoordinateDrop i z.1)
  left_inv:=fun w=>Prod.ext (actualCoordinateProject_merge i w) (actualCoordinateDrop_merge i w)
  right_inv:=actualCoordinateMerge_split i
  continuous_toFun:=actualCoordinateMerge_continuous i
  continuous_invFun:=(actualCoordinateProject_continuous i).prodMk ((actualCoordinateDrop_continuous i).comp continuous_fst)

theorem actualCoordinateProduct_connected {n:ℕ}(i:Fin (n+1)){Ω:Set (SpaceTime 1)}(hΩ:IsConnected Ω):
    IsConnected (actualCoordinateProject i ⁻¹' Ω):=by
  have hProd:IsConnected (Ω×ˢ(univ:Set (Spatial n))):=hΩ.prod isConnected_univ
  have he:actualCoordinateMerge i '' (Ω×ˢ(univ:Set (Spatial n)))=actualCoordinateProject i ⁻¹' Ω:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change actualCoordinateProject i (actualCoordinateMerge i w)∈Ω
      rw [actualCoordinateProject_merge]
      exact hw.1
    · intro hz
      exact ⟨(actualCoordinateProject i z,actualCoordinateDrop i z.1),⟨hz,mem_univ _⟩,actualCoordinateMerge_split i z⟩
  rw [←he]
  exact hProd.image _ (actualCoordinateMerge_continuous i).continuousOn

def actualLowerTerminalDomain (D:Set (SpaceTime 1)):Set (SpaceTime 1):=
  Dᶜ∩{y|timeValue y.2<7}

def actualLowerComponent (D:Set (SpaceTime 1)):Set (SpaceTime 1):=
  connectedComponentIn (actualLowerTerminalDomain D) renewalRightPole

theorem actualLowerTerminal_open {D:Set (SpaceTime 1)}(hD:IsClosed D):IsOpen (actualLowerTerminalDomain D):=
  hD.isOpen_compl.inter (isOpen_lt (continuous_timeValue.comp continuous_snd) continuous_const)

theorem actualLowerComponent_open {D:Set (SpaceTime 1)}(hD:IsClosed D):IsOpen (actualLowerComponent D):=
  actual_component_open (actualLowerTerminal_open hD) _

theorem actualLowerRightPole_inside {D:Set (SpaceTime 1)}(hD:renewalRightPole∉D):
    renewalRightPole∈actualLowerComponent D:=by
  apply mem_connectedComponentIn
  exact ⟨hD,by norm_num [renewalRightPole]⟩

theorem actualLowerComponent_connected {D:Set (SpaceTime 1)}(hD:renewalRightPole∉D):
    IsConnected (actualLowerComponent D):=
  ⟨⟨renewalRightPole,actualLowerRightPole_inside hD⟩,isPreconnected_connectedComponentIn⟩

/-- Full lower conclusion from the exact source selection
output (exhaustion and every retained piece's true gauge bound).
This lemma neither assumes nor proves the upstream selection
contraction; its remaining input is exactly that output. -/
theorem actualLower_selected_coordinate {n:ℕ}(i:Fin (n+1)){D:Set (SpaceTime 1)}(hD:IsClosed D)
    (hPole:renewalRightPole∉D)
    (σ:ℕ→Measure (SpaceTime 1))
    (hσle:∀N,σ N≤caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole)
    (hExh:∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole E)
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
  obtain ⟨N,hN⟩:=actual_lower_choose_retained_interval μ σ hExh hMass
  let ν:Measure (SpaceTime 1):=(σ N).restrict B
  have hP:0<ν univ:=(by norm_num:0<(1/32768:ℝ≥0∞)).trans hN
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
