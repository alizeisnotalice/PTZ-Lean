import Caloric.ActualBGEssentialResolution
import Caloric.ActualSourceBoundedRegular

/-! Exact transfer from the already verified selected stochastic
boundary limit on every interior sequence to the actual analytic
essential-boundary/PWB regularity receiver. All original bounded
time domains, BCF subspace data, and normal/strict future
approach sets are preserved. Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Metric
set_option maxHeartbeats 1500000

theorem bgEssentialBoundary_subset_frontier {n:ℕ}(Ω:Set (SpaceTime n)):
    bgEssentialBoundary Ω⊆frontier Ω:=by
  intro e he
  rcases he with (hn|hs)
  · exact hn.1
  · exact hs.1.1

theorem bgBoundaryApproach_subset_domain {n:ℕ}(Ω:Set (SpaceTime n))(e:SpaceTime n):
    bgBoundaryApproach Ω e⊆Ω:=by
  unfold bgBoundaryApproach
  split_ifs
  · exact Subset.rfl
  · exact inter_subset_left

/-- Metric-space sequential characterization using a genuine
sequence inside the given approach set (not merely eventual
membership or an unspecified regularity equivalence). -/
theorem bg_tendsto_within_of_inside_sequences {X Y:Type*}[MetricSpace X][MetricSpace Y]
    {S U:Set X}(hSU:S⊆U){x:X}{y:Y}{g:X→Y}
    (h:∀u:ℕ→X,(∀j,u j∈U)→Tendsto u atTop (𝓝 x)→
      Tendsto (fun j=>g (u j)) atTop (𝓝 y)):
    Tendsto g (𝓝[S] x) (𝓝 y):=by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_contra! H
  have hPos(j:ℕ):0<(1:ℝ)/((j:ℝ)+1):=by positivity
  choose u huS huD huBad using fun j:ℕ=>H (1/((j:ℝ)+1)) (hPos j)
  have hU(j:ℕ):u j∈U:=hSU (huS j)
  have hT:Tendsto u atTop (𝓝 x):=by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    have hR:Tendsto (fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)) atTop (𝓝 0):=by
      simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    filter_upwards [hR.eventually (Iio_mem_nhds hδ)] with j hj
    exact (huD j).trans hj
  obtain ⟨j,hj⟩:=(Metric.tendsto_nhds.mp (h u hU hT) ε hε).exists
  rcases huBad j with h|h <;> linarith

def bgAnalyticRegularAt {n:ℕ}(Ω:Set (SpaceTime n))(q:bgEssentialBoundary Ω):Prop:=
  ∀ f:bgEssentialBoundary Ω→ᵇℝ,
    Tendsto (fun z=>bgPerronUpper Ω (bgEssentialDatum Ω f) z)
      (𝓝[bgBoundaryApproach Ω q.val] q.val) (𝓝 (f q:EReal))∧
    Tendsto (fun z=>bgPerronLower Ω (bgEssentialDatum Ω f) z)
      (𝓝[bgBoundaryApproach Ω q.val] q.val) (𝓝 (f q:EReal))

/-- The true finite Borel measure representing both analytic
Perron envelopes on all bounded continuous essential data. -/
def bgPWBRepresents {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)
    (ν:Measure (bgEssentialBoundary Ω)):Prop:=
  IsFiniteMeasure ν∧
    ∀ f:bgEssentialBoundary Ω→ᵇℝ,
      let I:EReal:=((∫e,f e∂ν):ℝ)
      bgPerronUpper Ω (bgEssentialDatum Ω f) z=I∧
      bgPerronLower Ω (bgEssentialDatum Ω f) z=I

theorem bgPWBRepresents_unique {n:ℕ}{Ω:Set (SpaceTime n)}{z:SpaceTime n}
    {μ ν:Measure (bgEssentialBoundary Ω)}
    (hμ:bgPWBRepresents Ω z μ)(hν:bgPWBRepresents Ω z ν):μ=ν:=by
  letI:IsFiniteMeasure μ:=hμ.1
  letI:IsFiniteMeasure ν:=hν.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_injective ((hμ.2 f).1.symm.trans (hν.2 f).1)

theorem bgSelectedGoodAmbient {n:ℕ}{Ω E F:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (hE:∀q:bgEssentialBoundary Ω,q.val∉E→∀zj:ℕ→SpaceTime n,
      (∀j,zj j∈Ω)→Tendsto zj atTop (𝓝 q.val)→
      ∀φ:bgEssentialBoundary Ω→ᵇℝ,
        Tendsto (fun j=>∫y,φ y∂actualEssentialExitMeasure Ω (zj j)) atTop (𝓝 (φ q)))
    (hSub:E∩frontier Ω⊆F):
    ∀f:SpaceTime n→ᵇℝ,∀e∈bgEssentialBoundary Ω \ F,
      Tendsto (bgExitValue Ω f) (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e)):=by
  intro f e he
  let q:bgEssentialBoundary Ω:=⟨e,he.1⟩
  have heE:e∉E:=fun h=>he.2 (hSub ⟨h,bgEssentialBoundary_subset_frontier Ω he.1⟩)
  let φ:bgEssentialBoundary Ω→ᵇℝ:=f.compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  apply bg_tendsto_within_of_inside_sequences (bgBoundaryApproach_subset_domain Ω e)
  intro zj hj ht
  have H:=hE q heE zj hj ht φ
  have heq(j:ℕ):bgExitValue Ω f (zj j)=
      ∫y,φ y∂actualEssentialExitMeasure Ω (zj j):=by
    rw [bgExitValue_eq_caloric hΩ hab hTime (hj j) f,bg_ambient_integral_essential hΩ (hj j)] <;> rfl
  exact H.congr' (Eventually.of_forall fun j=>(heq j).symm)

theorem bgSelectedGoodRegular {n:ℕ}{Ω E F:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (hF:F⊆frontier Ω)(hNull:μH[((n+1:ℕ):ℝ)] F=0)
    (hE:∀q:bgEssentialBoundary Ω,q.val∉E→∀zj:ℕ→SpaceTime (n+1),
      (∀j,zj j∈Ω)→Tendsto zj atTop (𝓝 q.val)→
      ∀φ:bgEssentialBoundary Ω→ᵇℝ,
        Tendsto (fun j=>∫y,φ y∂actualEssentialExitMeasure Ω (zj j)) atTop (𝓝 (φ q)))
    (hSub:E∩frontier Ω⊆F)
    {q:bgEssentialBoundary Ω}(hq:q.val∉F):bgAnalyticRegularAt Ω q:=by
  have hGood:=bgSelectedGoodAmbient hΩ hab hTime hE hSub
  have hqE:q.val∉E:=fun h=>hq (hSub ⟨h,bgEssentialBoundary_subset_frontier Ω q.property⟩)
  intro f
  let J:SpaceTime (n+1)→ℝ:=fun z=>∫y,f y∂actualEssentialExitMeasure Ω z
  have hJ:Tendsto J (𝓝[bgBoundaryApproach Ω q.val] q.val) (𝓝 (f q)):=by
    apply bg_tendsto_within_of_inside_sequences (bgBoundaryApproach_subset_domain Ω q.val)
    intro zj hj hT
    exact hE q hqE zj hj hT f
  have hJE:Tendsto (fun z=>(J z:EReal))
      (𝓝[bgBoundaryApproach Ω q.val] q.val) (𝓝 (f q:EReal)):=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hJ
  constructor
  · apply hJE.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (bg_essential_resolutive hΩ hC hab hTime hF hNull hGood
      (bgBoundaryApproach_subset_domain Ω q.val hz) f).1.symm
  · apply hJE.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (bg_essential_resolutive hΩ hC hab hTime hF hNull hGood
      (bgBoundaryApproach_subset_domain Ω q.val hz) f).2.symm

end Caloric.Actual
