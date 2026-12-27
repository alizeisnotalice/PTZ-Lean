import Caloric.PackingPositiveDimension

/-! Literal public Theorem 3, every spatial dimension n≥1,
one connected open domain with an interior pole, actual forward
exit strictly before one a.s., upper Hausdorff dimension n,
packing dimension n+2 on every positive-measure Borel set.
All scope uses genuine parabolic metric, canonical continuous
Wiener law and original countable-cover packing dimension.
Source-only until author-kernel validation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory

theorem actual_literal_theorem_three {n:ℕ}(hn:0<n):
    ∃ Ω:Set (SpaceTime n),∃ z:SpaceTime n,
      IsOpen Ω∧IsConnected Ω∧z∈Ω∧
      (∀ᵐ p∂wienerMeasure n,exitTime .forward Ω z p<1)∧
      upperMeasureDim (caloricMeasure (wienerMeasure n) .forward Ω z)=(n:ℝ≥0∞)∧
      ∀E:Set (SpaceTime n),MeasurableSet E→
        0<caloricMeasure (wienerMeasure n) .forward Ω z E→
        packingDimension E=((n+2:ℕ):ℝ≥0∞):=by
  let Z:=originST n
  let V:=packRepeatedDomain n
  let Ω:=connectedComponentIn V Z
  have hZ:Z∈Ω:=mem_connectedComponentIn (packRepeatedDomain_origin n)
  have hOpen:IsOpen Ω:=actual_component_open (packRepeatedDomain_open n) Z
  have hConn:IsConnected Ω:=isConnected_connectedComponentIn_iff.mpr (packRepeatedDomain_origin n)
  have hLaw:caloricMeasure (wienerMeasure n) .forward Ω Z=packRepeatedLaw n:=
    actual_component_caloric .forward (packRepeatedDomain_open n) hZ
  have hT:∀ᵐp∂wienerMeasure n,exitTime .forward Ω Z p<1:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n),packRepeated_exit_lt_one_ae hn] with p hp ht
    rw [actual_component_exitTime .forward (packRepeatedDomain_open n) hZ p hp]
    exact ht
  refine ⟨Ω,Z,hOpen,hConn,hZ,hT,?_ ,?_⟩
  · rw [hLaw]
    exact packRepeatedLaw_dim hn
  · intro E hE hp
    rw [hLaw] at hp
    exact packRepeatedLaw_positive_packing hn hp

end Caloric.Actual
