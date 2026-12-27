import Caloric.ActualBGChainMarkov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Actual boundary Fatou for the successive interior-cylinder
stops of the original manuscript. The endpoint compares a genuine
local stochastic supermean to exit expectation. The analytic
comparison-to-supermean lemma is intentionally a separate obligation;
no analytic claim is made by merely defining a stochastic class. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Metric
set_option maxHeartbeats 1600000

def bgNonnegativeBoundaryCondition {n:ℕ}(Ω:Set (SpaceTime n))
    (f v:SpaceTime n→ℝ≥0∞):Prop:=
  ∀ e∈bgEssentialBoundary Ω,∀ a<f e,∀ᶠ w in 𝓝[bgBoundaryApproach Ω e] e,a≤v w

theorem bgChainPoint_tendsto_boundaryApproach {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω)
    {p:SpatialPath n}(hp:p 0=0)(hFin:exitTime .backward Ω z p≠⊤):
    let e:=exitPoint .backward Ω z p
    Tendsto (bgChainPoint Ω z p) atTop (𝓝[bgBoundaryApproach Ω e] e):=by
  intro e
  have hT:=bgChainPoint_tendsto_exit hΩ hC hz hp hFin
  have hM:∀ j,bgChainPoint Ω z p j∈bgBoundaryApproach Ω e:=by
    intro j
    by_cases hN:e∈bgNormalBoundary Ω
    · rw [bgBoundaryApproach_normal hN]
      exact bgChainPoint_inside hΩ hC hz hp j
    · simp only [bgBoundaryApproach,hN,if_false,mem_inter_iff,mem_setOf_eq]
      refine ⟨bgChainPoint_inside hΩ hC hz hp j,?_⟩
      have ht:=bgChainTime_strict_before hΩ hC hz hp j
      rw [←ENNReal.coe_toNNReal hFin] at ht
      have ht' : (bgChainTime Ω z p j:ℝ)<(exitTime .backward Ω z p).toNNReal:=by
        have hh:=ENNReal.coe_lt_coe.mp ht
        exact_mod_cast hh
      change timeValue z.2-((exitTime .backward Ω z p).toNNReal:ℝ) <
        timeValue z.2-(bgChainTime Ω z p j:ℝ)
      linarith
  exact tendsto_nhdsWithin_iff.mpr ⟨hT,Eventually.of_forall hM⟩

theorem bgChain_boundary_liminf {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω)
    {f v:SpaceTime n→ℝ≥0∞}(hB:bgNonnegativeBoundaryCondition Ω f v)
    {p:SpatialPath n}(hp:p 0=0)(hFin:exitTime .backward Ω z p≠⊤):
    f (exitPoint .backward Ω z p)≤liminf (fun j=>v (bgChainPoint Ω z p j)) atTop:=by
  let e:=exitPoint .backward Ω z p
  have he:e∈bgEssentialBoundary Ω:=bgEssentialBoundary_of_future
    (exitPoint_mem_frontier hΩ hz hp hFin) (actual_exit_future_approach hΩ hz hp hFin)
  have hT:=bgChainPoint_tendsto_boundaryApproach hΩ hC hz hp hFin
  apply le_of_forall_lt
  intro a ha
  obtain ⟨c,hac,hc⟩:=exists_between ha
  have hEv:∀ᶠj in atTop,c≤v (bgChainPoint Ω z p j):=hT.eventually (hB e he c hc)
  exact hac.trans_le (le_liminf_of_le (by isBoundedDefault) hEv)

theorem bg_finite_exit_all_paths {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω):
    finiteExitSet .backward Ω z=univ:=by
  apply eq_univ_of_forall
  intro p
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (exitTime_le_time_width hΩ hab hTime .backward hz p)

theorem bg_exit_integral_map {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω)
    {f:SpaceTime n→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ w,f w ∂caloricMeasure (wienerMeasure n) .backward Ω z)=
      ∫⁻ p,f (exitPoint .backward Ω z p) ∂wienerMeasure n:=by
  rw [caloricMeasure,bg_finite_exit_all_paths hΩ hab hTime hz,Measure.restrict_univ,
    lintegral_map hf (exitPoint_measurable hΩ z)]

/-- This is the true optional-stopped boundary comparison after
arbitrary many adaptive local cylinder steps. Fatou is applied to
nonnegative functions; no upper bound, no regular boundary, and no
interchange of unbounded signed integrals. -/
theorem bg_stochastic_supermean_dominates_exit {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω)
    {f v:SpaceTime n→ℝ≥0∞}(hf:Measurable f)
    (hv:bgLocalSupermean Ω v)(hB:bgNonnegativeBoundaryCondition Ω f v):
    (∫⁻ w,f w ∂caloricMeasure (wienerMeasure n) .backward Ω z)≤v z:=by
  let P:=wienerMeasure n
  rw [bg_exit_integral_map hΩ hab hTime hz hf]
  have hAE:∀ᵐp∂P,f (exitPoint .backward Ω z p)≤
      liminf (fun j=>v (bgChainPoint Ω z p j)) atTop:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    exact bgChain_boundary_liminf hΩ hC hz hB hp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exitTime_le_time_width hΩ hab hTime .backward hz p))
  calc
    _≤∫⁻ p,liminf (fun j=>v (bgChainPoint Ω z p j)) atTop ∂P:=lintegral_mono_ae hAE
    _≤liminf (fun j=>∫⁻ p,v (bgChainPoint Ω z p j) ∂P) atTop:=
      lintegral_liminf_le fun j=>hv.1.comp (bgChainPoint_measurable Ω z j)
    _≤v z:=(liminf_le_liminf (Eventually.of_forall (bgChain_expected_le hΩ hC hz hv))).trans_eq (liminf_const _)

/-- ENNReal shift of an extended upper function with finite global
lower bound. Values outside Ω are set to zero, since only interior
values of upper functions are prescribed/must be measurable. -/
def bgUpperShift {n:ℕ}(Ω:Set (SpaceTime n))(L:ℝ)(v:SpaceTime n→EReal):
    SpaceTime n→ℝ≥0∞:=
  Ω.indicator fun z=>(v z-(L:EReal)).toENNReal

theorem bgUpperShift_boundary {n:ℕ}{Ω:Set (SpaceTime n)}{L:ℝ}
    {f:SpaceTime n→ℝ}{v:SpaceTime n→EReal}
    (hB:bgPerronBoundaryLower Ω f v):
    bgNonnegativeBoundaryCondition Ω (fun z=>ENNReal.ofReal (f z-L)) (bgUpperShift Ω L v):=by
  intro e he c hc
  change c<ENNReal.ofReal (f e-L) at hc
  have hcFin:c≠⊤:=ne_top_of_lt hc
  have hpos:0<f e-L:=by
    by_contra! hn
    rw [ENNReal.ofReal_eq_zero.mpr hn] at hc
    exact not_lt_zero hc
  have hLt:c.toReal<f e-L:=by
    rw [←ENNReal.toReal_ofReal hpos.le]
    exact (ENNReal.toReal_lt_toReal hcFin ENNReal.ofReal_ne_top).mpr hc
  let ε:ℝ:=(f e-L-c.toReal)/2
  have hε:0<ε:=half_pos (sub_pos.mpr hLt)
  have hsmall:c≤ENNReal.ofReal (f e-ε-L):=by
    rw [←ENNReal.ofReal_toReal hcFin]
    exact ENNReal.ofReal_le_ofReal (by unfold ε;linarith)
  have hIn: bgBoundaryApproach Ω e⊆Ω:=by
    unfold bgBoundaryApproach
    split_ifs
    · exact Subset.rfl
    · exact inter_subset_left
  filter_upwards [hB e he ε hε,
    (self_mem_nhdsWithin: bgBoundaryApproach Ω e∈𝓝[bgBoundaryApproach Ω e] e)] with w hw hW
  rw [bgUpperShift,indicator_of_mem (hIn hW)]
  apply hsmall.trans
  have hsub:((f e-ε-L:ℝ):EReal)≤v w-(L:EReal):=by
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub hw le_rfl
  exact EReal.toENNReal_le_toENNReal hsub

theorem bg_signed_shift_dominates_exit {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω)
    (f:SpaceTime n→ᵇℝ){v:SpaceTime n→EReal}{L:ℝ}
    (hL:∀w∈Ω,(L:EReal)≤v w)(hLf:∀w,L≤f w)
    (hv:bgLocalSupermean Ω (bgUpperShift Ω L v))
    (hB:bgPerronBoundaryLower Ω f v):
    (((∫w,f w∂caloricMeasure (wienerMeasure n) .backward Ω z):ℝ):EReal)≤v z:=by
  let μ:=caloricMeasure (wienerMeasure n) .backward Ω z
  letI:IsProbabilityMeasure μ:=caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime .backward hz
  have hM:Measurable (fun w=>ENNReal.ofReal (f w-L)):=
    ENNReal.measurable_ofReal.comp (f.continuous.measurable.sub_const _)
  have h:=bg_stochastic_supermean_dominates_exit hΩ hC hab hTime hz hM hv
    (bgUpperShift_boundary hB)
  have hI:Integrable (fun w=>f w) μ:=Integrable.of_bound f.continuous.measurable.aestronglyMeasurable
    ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have hInt:Integrable (fun w=>f w-L) μ:=hI.sub (integrable_const _)
  have hn:0≤ᵐ[μ](fun w=>f w-L):=ae_of_all _ fun w=>sub_nonneg.mpr (hLf w)
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hn,integral_sub hI (integrable_const _),
    integral_const] at h
  have hReal:μ.real univ=1:=by simp [Measure.real]
  rw [hReal,one_smul] at h
  have hNonneg:0≤(∫ w,f w ∂μ)-L:=by
    have hh:=integral_nonneg (μ:=μ) (fun w=>sub_nonneg.mpr (hLf w))
    rw [integral_sub hI (integrable_const _),integral_const,hReal,one_smul] at hh
    exact hh
  rw [bgUpperShift,indicator_of_mem hz] at h
  have he:=EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [EReal.coe_ennreal_ofReal,max_eq_left (by exact_mod_cast hNonneg),
    EReal.coe_toENNReal ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr (hL z hz)),EReal.coe_sub] at he
  have he' : (((∫w,f w∂μ):ℝ):EReal) + (-(L:EReal)) ≤ v z + (-(L:EReal)) :=by
    simpa only [sub_eq_add_neg] using he
  rw [←EReal.coe_neg] at he'
  exact (EReal.addLECancellable_coe (-L)).add_le_add_iff_right.mp he'

end Caloric.Actual
