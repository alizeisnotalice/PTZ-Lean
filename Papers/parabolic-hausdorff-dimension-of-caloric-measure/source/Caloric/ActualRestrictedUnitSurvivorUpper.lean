import Caloric.ActualRestrictedSurvivorMixture
import Caloric.ActualUnitSurvivorUpper

/-! True whole-past unit survival on the selected physical compact
carrier, with only genuine labels integrated. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset Metric

def restrictedTotalUnitSurvivorDensity {E:Type*}[Fintype E](a:ℝ)(opened:Set ℝ)(κ:E→Kernel ℝ (Spatial 1))
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(y:Spatial 1):ℝ≥0∞ :=
  ∑e,unitInjectionDensity a opened (κ e) hΩ y

theorem actual_restricted_total_unit_survivor_bound {k K N:ℕ}{E:Type*}[Fintype E][Nonempty E]{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)
    (hk:0<k)(hK:16≤K)(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    (hSepρ:2*ρ≤(1/2:ℝ)^18){A:ℝ≥0}(hA:1≤A)
    (u:ℕ→ℤ→ℝ)(hSep:∀j<N,∀i l,i<l→26*(A:ℝ)*anchorRad (2*K) j≤u j l-u j i)
    (a:ℝ)(opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:E→Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](hSupp:∀e s,∀ᵐx∂κ e s,x∈G.group e):
    let C:=G.carrier
    let hC:IsCompact C:=G.carrier_compact
    let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
    let hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
    ∀ᵐy∂volume,restrictedTotalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*(√(A:ℝ))^2*(1+infDist y C)^(3/4:ℝ)) := by
  dsimp
  let C:=G.carrier
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=G.carrier_compact
  have hCn:C.Nonempty :=G.carrier_nonempty
  let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
  let L:=√(A:ℝ)
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤A from by exact_mod_cast hA)
  have hAE(e:E):unitInjectionDensity a opened (κ e) hΩ≤ᵐ[volume]
      unitInjectionEnvelope a L C opened (κ e) :=
    actual_unitInjection_density_envelope hK hA u hSep hC hCn a opened hOpen (κ e)
      (fun s=>(hSupp e s).mono (fun x hx=>G.group_subset_carrier e hx))
  filter_upwards [ae_all_iff.mpr hAE] with y hy
  unfold restrictedTotalUnitSurvivorDensity
  apply (sum_le_sum (fun e _=>hy e)).trans
  unfold unitInjectionEnvelope unitInjectionInput
  have hF(e:E):Measurable (fun p:UnitInputState=>literalSurvivorMajorant L C (a-p.1) p.2 y) :=
    (literalSurvivorMajorant_measurable L C).comp ((measurable_const.sub measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  let e0:E:=Classical.choice inferInstance
  simp_rw [Measure.lintegral_compProd (hF e0)]
  rw [←lintegral_finsetSum]
  have hB:∀ᵐs∂volume.restrict (Iio a∩opened),
      (∑e,∫⁻x,literalSurvivorMajorant L C (a-s) x y∂κ e s)≤literalDelayEnvelope L C y (a-s) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio.inter hOpen)] with s hs
    have hD:0<a-s:=sub_pos.2 hs.1
    unfold literalDelayEnvelope
    rw [if_pos hD]
    exact actual_restricted_survivor_mixture_at_delay G hk hρ hSmall hSepρ (fun e=>κ e s) (fun e=>hSupp e s) L hL y hD
  apply (lintegral_mono_ae hB).trans
  apply (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl).trans
  rw [literalDelayEnvelope_past_translate]
  exact literalDelayEnvelope_integral_bound hL C y
  all_goals intro e he;exact (hF e).lintegral_kernel_prod_right'

end Caloric.Actual
