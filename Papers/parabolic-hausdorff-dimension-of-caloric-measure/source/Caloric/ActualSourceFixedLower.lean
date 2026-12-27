import Caloric.ActualLowerRetainedOpenBlock
import Caloric.Bounds

/-! Source Theorem 1 strict fixed-pole forward lower bound.
Actual selected probability, finite terminal cap, connected component
and all free-dimensional Gaussian lift. The numerical 1/4170 margin
is the separately proved exact scalar logarithm inequality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

theorem actual_fixed_source_selection:
    ∀ᵐw∂independentRenewalClockMeasure,
      let C:=renewalPhysicalCantor (contractRho 43)
      let B:=2*sourceListK 43
      let Ω:=renewalInfiniteDomain B 1 w C
      let μ:=(caloricMeasure (wienerMeasure 1) .forward Ω renewalRightPole).restrict
        {z:SpaceTime 1|timeValue z.2<7}
      ∃σ:ℕ→Measure (SpaceTime 1),Monotone σ∧(∀N,σ N≤μ)∧
        (∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=μ E)∧
        ∀N,∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
          σ N (ball z r)≤ENNReal.ofReal (C*(r^(selectionExponent 43 fixedTheta fixedGamma)*
            (Real.log (Real.exp 1/r))^(selectionLogPower fixedTheta))):=by
  obtain ⟨w₀,_⟩:∃ w:RenewalPhase,True:=(ae_of_all renewalClockMeasure (fun _=>True.intro)).exists
  obtain ⟨hProp,hE⟩:=actualLiteralPropTwo_rightpole w₀
  have hS:=actual_selection_literal (M:=43) (Or.inl rfl) (Measure.dirac renewalRightPole) w₀
    (θ:=fixedTheta) (γ:=fixedGamma) (E₀:=4)
    (by norm_num [fixedTheta]) (by norm_num [fixedTheta]) (by norm_num [fixedGamma])
    (by norm_num [fixedGamma]) (by norm_num) hProp (by simpa using hE)
  have hρ:0<contractRho 43:=(sourceListRho_bounds (by norm_num:19≤43)).1
  have hρ1:contractRho 43<1:=by norm_num [contractRho]
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hB:0<2*sourceListK 43:=by have:=sourceListK_ge16 (by norm_num:19≤43);omega
  filter_upwards [hS] with w hw
  dsimp only at hw
  rw [actualSelectionRightPoleLimitLaw hB (by norm_num:0<(1:ℝ≥0)) hC w] at hw
  exact hw

theorem actual_fixed_lower_forward (n:ℕ):
    ∃Ω:Set (SpaceTime (n+1)),∃z∈Ω,IsOpen Ω∧IsConnected Ω∧
      (∀ᵐp∂wienerMeasure (n+1),exitTime .forward Ω z p≤7)∧
      ENNReal.ofReal ((n+1:ℕ)+1+(1/4170:ℝ))<
        parabolicUpperDim (caloricMeasure (wienerMeasure (n+1)) .forward Ω z):=by
  obtain ⟨w,hw⟩:=actual_fixed_source_selection.exists
  let ρ:=contractRho 43
  let K:=sourceListK 43
  let C:=renewalPhysicalCantor ρ
  let onset:=renewalPhysicalOnsets (2*K) 1 w
  let D:=compactAbsorbingTarget C (2*K) 1 onset none
  let μ:=caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole
  let i:Fin (n+1):=0
  let s:=selectionExponent 43 fixedTheta fixedGamma
  let A:=selectionLogPower fixedTheta
  have hρ:0<ρ:=(sourceListRho_bounds (by norm_num:19≤43)).1
  have hρ1:ρ<1:=by unfold ρ;norm_num [contractRho]
  have hC:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hD:IsClosed D:=compactAbsorbingTarget_closed hC.isClosed _ _ _ _
  have hPole:renewalRightPole∉D:=by
    intro hp
    have hX:=renewalPhysicalCantor_nonpositive hρ.le hp.1
    norm_num [renewalRightPole,renewalScalarPoint_coordinate] at hX
  have hK:16≤K:=sourceListK_ge16 (by norm_num:19≤43)
  have hSep:∀k a b,a<b→26*anchorRad (2*K) k≤onset k b-onset k a:=by
    intro k a b hab
    simpa only [NNReal.coe_one,one_mul,mul_one] using
      renewalPhysicalOnsets_sep (by omega:0<2*K) (by norm_num:0<(1:ℝ≥0)) w k a b hab
  have hMass:(1/32768:ℝ≥0∞)<μ (actualTimeBand (1/128) 6):=
    actual_lower_retained_interval_mass hK hC (renewalPhysicalCantor_zero ρ)
      (fun x hx=>renewalPhysicalCantor_nonpositive hρ.le hx) onset hSep
  obtain ⟨σ,hMon,hDom,hEx,hBall⟩:=hw
  have hDom' N:σ N≤μ:=(hDom N).trans Measure.restrict_le_self
  let E:=actualTimeBand (n:=1) (1/128) 6
  have hEx':(⨆N,σ N E)=μ E:=by
    rw [hEx E (actualTimeBand_closed _ _).measurableSet]
    have hSub:E⊆{y:SpaceTime 1|timeValue y.2<7}:=fun y hy=>hy.2.trans_lt (by norm_num:(6:ℝ)<7)
    rw [Measure.restrict_apply (actualTimeBand_closed _ _).measurableSet,inter_eq_left.mpr hSub]
    rfl
  have hs:2<s:=selectionExponent_gt_two (by norm_num:0<43)
    (by norm_num [fixedTheta]) (by norm_num [fixedGamma]) (by norm_num [fixedGamma])
  let sNN:ℝ≥0:=⟨s,by linarith⟩
  have hA:0≤A:=by unfold A selectionLogPower;norm_num [fixedTheta]
  have hBall':∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
      σ N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r):=by
    intro N
    obtain ⟨C,hC,δ,hδ,hB⟩:=hBall N
    exact ⟨C,δ,hC,hδ,hB⟩
  have hCoord:=actualLower_selected_coordinate_open_block i hD hPole σ hDom' hEx' hMass
    (show 0<sNN by exact_mod_cast (show 0<s by linarith)) hA hBall'
  let Ω:=actualCoordinateProject i ⁻¹' actualLowerComponent D
  let z:=actualCoordinateMerge i (renewalRightPole,0)
  obtain ⟨hO,hConn,hz,hDim⟩:=hCoord
  refine ⟨Ω,z,hz,hO,hConn,?_,?_⟩
  · apply ae_of_all
    intro p
    have he:actualCoordinateProject i z=renewalRightPole:=actualCoordinateProject_merge i _
    rw [actualCoordinate_exitTime,he]
    have hOC:=actualLowerComponent_open hD
    apply (exitTime_le_iff_hit hOC _ _ (7:ℝ≥0)).2
    refine ⟨7,le_rfl,?_⟩
    intro hIn
    have hSub:=connectedComponentIn_subset (actualLowerTerminalDomain D) renewalRightPole hIn
    have hTime:timeValue (trajectory .forward renewalRightPole (actualSplitPath i p).1 7).2=7:=by
      simp [trajectory,clockTime,renewalRightPole]
    exact (lt_irrefl (7:ℝ)) (hTime ▸ hSub.2)
  · apply lt_of_lt_of_le _ hDim
    have hExcess:=Caloric.fixedPole_excess
    have hDen:(43:ℝ)*5/2^19*log 2=43*(5/2^19)*log 2:=by ring
    rw [hDen,neg_div] at hExcess
    have hStrict:((n+1:ℕ):ℝ)+1+1/4170<s+(n:ℝ):=by
      unfold s selectionExponent fixedTheta fixedGamma
      push_cast
      linarith
    change ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/4170)<((sNN+(n:ℝ≥0)):ℝ≥0∞)
    have he:((sNN+(n:ℝ≥0)):ℝ≥0∞)=ENNReal.ofReal (s+(n:ℝ)):=by
      rw [ENNReal.ofReal_add (show 0≤s by linarith) (Nat.cast_nonneg _)]
      rw [show s=(sNN:ℝ) from rfl,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]
      norm_cast
    rw [he]
    exact (ENNReal.ofReal_lt_ofReal_iff (show 0<s+(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])).2 hStrict

end Caloric.Actual
