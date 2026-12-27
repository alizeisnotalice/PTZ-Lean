import Caloric.ActualLabeledHitDensity

/-! Exact refinement of finite (or countable) actual group labels:
conditional time marginals split by the map child→parent, their
canonical left-RN densities add a.e. to the actual parent density,
and for every q≥1 the resulting refined group energy cannot
increase. Source Proposition2's input parent/child allocation,
including arbitrary clock dependence, is therefore literal
rather than an assumed splitting rule. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {W E F:Type*}[MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E]
  [MeasurableSpace F][Countable F][MeasurableSingletonClass F]

theorem actualLabelTimeKernel_set (κ:Kernel W (ℝ×E))(e:E)(w:W)
    {S:Set ℝ}(hS:MeasurableSet S):
    actualLabelTimeKernel κ e w S=κ w (S×ˢ{e}):=by
  rw [actualLabelTimeKernel_apply,Measure.map_apply measurable_fst hS,
    Measure.restrict_apply (measurable_fst hS)]
  congr 1
  ext z
  simp

def actualCoarseLabelKernel (κ:Kernel W (ℝ×E))(π:E→F):Kernel W (ℝ×F):=
  κ.map (fun z=>(z.1,π z.2))

instance (κ:Kernel W (ℝ×E))[IsFiniteKernel κ](π:E→F):
    IsFiniteKernel (actualCoarseLabelKernel κ π):=by unfold actualCoarseLabelKernel;infer_instance

theorem actualCoarseLabelKernel_time_marginal (κ:Kernel W (ℝ×E))(π:E→F)(hπ:Measurable π)(w:W):
    (actualCoarseLabelKernel κ π).fst w=κ.fst w:=by
  have hM:Measurable (fun z:ℝ×E=>(z.1,π z.2)):=measurable_fst.prodMk (hπ.comp measurable_snd)
  rw [Kernel.fst_apply,actualCoarseLabelKernel,Kernel.map_apply _ hM,
    Measure.map_map measurable_fst hM,Kernel.fst_apply]
  rfl

/-- The actual parent conditional time measure decomposes into
EXACTLY its children, with the original joint law preserved. -/
theorem actualCoarseLabelKernel_slice_sum (κ:Kernel W (ℝ×E))(π:E→F)(hπ:Measurable π)(w:W)(e:F):
    actualLabelTimeKernel (actualCoarseLabelKernel κ π) e w=
      Measure.sum (fun j:π⁻¹'({e}:Set F)=>actualLabelTimeKernel κ j.val w):=by
  let A:(π⁻¹'({e}:Set F))→Set (ℝ×E):=fun j=>univ×ˢ{j.val}
  have hM:Measurable (fun z:ℝ×E=>(z.1,π z.2)):=measurable_fst.prodMk (hπ.comp measurable_snd)
  ext S hS
  rw [actualLabelTimeKernel_set _ _ _ hS,actualCoarseLabelKernel,Kernel.map_apply' _ hM _
    (hS.prod (measurableSet_singleton e)),Measure.sum_apply _ hS]
  simp_rw [actualLabelTimeKernel_set κ _ w hS]
  let B:(π⁻¹'({e}:Set F))→Set (ℝ×E):=fun j=>S×ˢ{j.val}
  have hB:∀j,MeasurableSet (B j):=fun j=>hS.prod (measurableSet_singleton _)
  have hDis:Pairwise (Disjoint on B):=by
    intro j j' hj
    rw [Function.onFun,Set.disjoint_left]
    intro z hz hz'
    exact hj (Subtype.ext ((Set.mem_singleton_iff.mp hz.2).symm.trans (Set.mem_singleton_iff.mp hz'.2)))
  have hCov:(fun z:ℝ×E=>(z.1,π z.2))⁻¹'(S×ˢ{e})=⋃j,B j:=by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨⟨z.2,hz.2⟩,hz.1,rfl⟩
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      have he:z.2=j.val:=Set.mem_singleton_iff.mp hj.2
      exact ⟨hj.1,by change π z.2∈({e}:Set F);rw [he];exact j.property⟩
  rw [hCov,measure_iUnion hDis hB]

/-- Canonical density versions add a.e., for each good actual
older-clock realization and every parent group. -/
theorem actualCoarseLabelDensity_sum_ae (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    (π:E→F)(hπ:Measurable π)(w:W)(hAC:κ.fst w≪(volume:Measure ℝ))(e:F):
    (fun t=>actualLabelTimeDensity (actualCoarseLabelKernel κ π) (w,t,e))=ᵐ[volume]
      (fun t=>∑'j:π⁻¹'({e}:Set F),actualLabelTimeDensity κ (w,t,j.val)):=by
  let f:ℝ→ℝ≥0∞:=fun t=>actualLabelTimeDensity (actualCoarseLabelKernel κ π) (w,t,e)
  let g:(π⁻¹'({e}:Set F))→ℝ→ℝ≥0∞:=fun j t=>actualLabelTimeDensity κ (w,t,j.val)
  have hf:Measurable f:=(actualLabelTimeDensity_measurable (actualCoarseLabelKernel κ π)).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hg(j):Measurable (g j):=(actualLabelTimeDensity_measurable κ).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hSum:Measurable (fun t=>∑'j,g j t):=Measurable.tsum hg
  have hAC':(actualCoarseLabelKernel κ π).fst w≪(volume:Measure ℝ):=by
    rwa [actualCoarseLabelKernel_time_marginal κ π hπ w]
  have he:(volume:Measure ℝ).withDensity f=volume.withDensity (fun t=>∑'j,g j t):=by
    calc
      _=actualLabelTimeKernel (actualCoarseLabelKernel κ π) e w:=
        (actualLabelTimeDensity_slice _ _ hAC' _).symm
      _=Measure.sum (fun j:π⁻¹'({e}:Set F)=>actualLabelTimeKernel κ j.val w):=
        actualCoarseLabelKernel_slice_sum κ π hπ w e
      _=Measure.sum (fun j=>volume.withDensity (g j)):=by
        congr 1
        funext j
        exact actualLabelTimeDensity_slice κ w hAC j.val
      _=volume.withDensity (∑'j,g j):=(withDensity_tsum (μ:=volume) hg).symm
      _=_:=by
        congr 1
        funext t
        exact ENNReal.tsum_apply
  exact (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hSum.aemeasurable).mp he

/-- Positive q-powers superadditive for arbitrary countable
collections, including zero and infinite values, q≥1. -/
theorem actual_tsum_rpow_le_rpow_tsum {I:Type*}(a:I→ℝ≥0∞){q:ℝ}(hq:1≤q):
    (∑'j,(a j)^q)≤(∑'j,a j)^q:=by
  let T:=∑'j,a j
  have hq0:0≤q-1:=by linarith
  have hP(x:ℝ≥0∞):x^q=x*x^(q-1):=by
    calc
      _=x^(1+(q-1)):=by congr 1 <;> ring
      _=x^(1:ℝ)*x^(q-1):=ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hq0
      _=_:=by rw [ENNReal.rpow_one]
  calc
    _=∑'j,a j*(a j)^(q-1):=by simp_rw [hP]
    _≤∑'j,a j*T^(q-1):=
      tsum_le_tsum (fun j=>mul_le_mul_right (ENNReal.rpow_le_rpow (le_tsum a j) hq0) _)
    _=T*T^(q-1):=ENNReal.tsum_mul_right
    _=_:=(hP T).symm

def actualGroupTimeEnergy (κ:Kernel W (ℝ×E))(w:W)(q:ℝ):ℝ≥0∞:=
  ∫⁻z,(actualLabelTimeDensity κ (w,z))^q∂(volume:Measure ℝ).prod (Measure.count:Measure E)

theorem actualGroupTimeEnergy_refine (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    (π:E→F)(hπ:Measurable π)(w:W)(hAC:κ.fst w≪(volume:Measure ℝ)){q:ℝ}(hq:1≤q):
    actualGroupTimeEnergy κ w q≤actualGroupTimeEnergy (actualCoarseLabelKernel κ π) w q:=by
  let f:ℝ×E→ℝ≥0∞:=fun z=>actualLabelTimeDensity κ (w,z)^q
  let g:ℝ×F→ℝ≥0∞:=fun z=>actualLabelTimeDensity (actualCoarseLabelKernel κ π) (w,z)^q
  have hf:Measurable f:=((actualLabelTimeDensity_measurable κ).comp (measurable_const.prodMk measurable_id)).pow_const q
  have hg:Measurable g:=((actualLabelTimeDensity_measurable (actualCoarseLabelKernel κ π)).comp
    (measurable_const.prodMk measurable_id)).pow_const q
  have hAE:∀ᵐt∂(volume:Measure ℝ),∀e:F,
      actualLabelTimeDensity (actualCoarseLabelKernel κ π) (w,t,e)=
        ∑'j:π⁻¹'({e}:Set F),actualLabelTimeDensity κ (w,t,j.val):=
    ae_all_iff.mpr (fun e=>actualCoarseLabelDensity_sum_ae κ π hπ w hAC e)
  change (∫⁻z,f z∂(volume:Measure ℝ).prod Measure.count)≤∫⁻z,g z∂(volume:Measure ℝ).prod Measure.count
  rw [lintegral_prod f hf.aemeasurable,lintegral_prod g hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hAE] with t ht
  rw [lintegral_count,lintegral_count,←tsum_fiberwise (fun e=>f (t,e)) π]
  apply tsum_le_tsum
  intro e
  change (∑'j:π⁻¹'({e}:Set F),(actualLabelTimeDensity κ (w,t,j.val))^q)≤
    (actualLabelTimeDensity (actualCoarseLabelKernel κ π) (w,t,e))^q
  rw [ht e]
  exact actual_tsum_rpow_le_rpow_tsum _ hq

theorem actualGroupTimeEnergy_measurable (κ:Kernel W (ℝ×E))[IsFiniteKernel κ](q:ℝ):
    Measurable (fun w=>actualGroupTimeEnergy κ w q):=
  ((actualLabelTimeDensity_measurable κ).pow_const q).lintegral_prod_right'

/-- Full source average over all actual clocks, then Lebesgue and
counting. Refinement into child groups cannot increase q-energy. -/
theorem actualGroupTimeEnergy_refine_averaged (μ:Measure W)
    (κ:Kernel W (ℝ×E))[IsFiniteKernel κ](π:E→F)(hπ:Measurable π)
    (hAC:∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ)){q:ℝ}(hq:1≤q):
    (∫⁻w,actualGroupTimeEnergy κ w q∂μ)≤
      ∫⁻w,actualGroupTimeEnergy (actualCoarseLabelKernel κ π) w q∂μ:=
  lintegral_mono_ae (hAC.mono (fun w hw=>actualGroupTimeEnergy_refine κ π hπ w hw hq))

end Caloric.Actual
