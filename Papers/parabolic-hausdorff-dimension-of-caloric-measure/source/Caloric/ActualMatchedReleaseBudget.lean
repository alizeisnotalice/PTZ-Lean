import Caloric.ActualMatchedLocationKernel
import Caloric.ActualGeometricSubkernel
import Caloric.ActualKernelTVInput

/-! Positive common-trajectory accounting. A genuine matched
subkernel keeps the common physical mark; it may discard mass on
an actual mismatch. Count the surviving matched terminal and loss
measures explicitly. No independence of successive attempts. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function

variable {S Y X:Type*}[MeasurableSpace S][MeasurableSpace Y][MeasurableSpace X]

def matchedReleaseLoss (K:Kernel S S)(T:Kernel S Y)(s:S):ℝ≥0∞:=1-(K s univ+T s univ)

lemma matchedReleaseLoss_measurable (K:Kernel S S)(T:Kernel S Y):Measurable (matchedReleaseLoss K T):=
  measurable_const.sub ((K.measurable_coe MeasurableSet.univ).add (T.measurable_coe MeasurableSet.univ))

lemma matchedReleaseLoss_mass_identity (K:Kernel S S)(T:Kernel S Y)
    (hK:∀s,K s univ+T s univ≤1)(μ:Measure S):
    (μ.bind K) univ+(μ.bind T) univ+(∫⁻s,matchedReleaseLoss K T s∂μ)=μ univ:=by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.measurable K).aemeasurable,
    Measure.bind_apply MeasurableSet.univ (Kernel.measurable T).aemeasurable,
    ←lintegral_add_left (K.measurable_coe MeasurableSet.univ),
    ←lintegral_add_left (show Measurable (fun s:S=>K s univ+T s univ) from
      (K.measurable_coe MeasurableSet.univ).add (T.measurable_coe MeasurableSet.univ))]
  have he:∀s,K s univ+T s univ+matchedReleaseLoss K T s=1:=by
    intro s;unfold matchedReleaseLoss
    exact add_tsub_cancel_of_le (hK s)
  simp_rw [he,lintegral_const,one_mul]

/-- Exact finite accounted output, lost and live mass. -/
theorem actual_matchedRelease_prefix_mass (K:Kernel S S)(T:Kernel S Y)
    (hK:∀s,K s univ+T s univ≤1)(μ:Measure S)(n:ℕ):
    (∑j∈Finset.range n,((iterateSubkernel K μ j).bind T) univ)+
      (∑j∈Finset.range n,∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ j)+
      (iterateSubkernel K μ n) univ=μ univ:=by
  induction n with
  | zero=>simp [iterateSubkernel_zero]
  | succ n ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,iterateSubkernel_succ]
    have h:=matchedReleaseLoss_mass_identity K T hK (iterateSubkernel K μ n)
    calc
      _=(∑j∈Finset.range n,((iterateSubkernel K μ j).bind T) univ)+
          (∑j∈Finset.range n,∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ j)+
          (((iterateSubkernel K μ n).bind K) univ+((iterateSubkernel K μ n).bind T) univ+
          (∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ n)):=by ac_rfl
      _=_:=by rw [h,ih]

def matchedReleaseCommonOutput (K:Kernel S S)(T:Kernel S Y)(μ:Measure S):Measure Y:=
  Measure.sum (fun n:ℕ=>(iterateSubkernel K μ n).bind T)

theorem actual_matchedRelease_infinite_mass (K:Kernel S S)(T:Kernel S Y)
    (hK:∀s,K s univ+T s univ≤1)(hDecay:∀s,K s univ≤1/7)
    (μ:Measure S)[IsFiniteMeasure μ]:
    (matchedReleaseCommonOutput K T μ) univ+
      (∑'j:ℕ,∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ j)=μ univ:=by
  let M:=iterateSubkernel K μ
  let A(n:ℕ):ℝ≥0∞:=((M n).bind T) univ
  let B(n:ℕ):ℝ≥0∞:=∫⁻s,matchedReleaseLoss K T s∂M n
  have hS:∀n:ℕ,(∑j∈Finset.range n,A j)+(∑j∈Finset.range n,B j)+(M n) univ=μ univ:=
    actual_matchedRelease_prefix_mass K T hK μ
  have hA: Tendsto (fun n:ℕ=>∑j∈Finset.range n,A j) atTop (𝓝 (∑'j,A j)):=
    (ENNReal.summable.hasSum.tendsto_sum_nat)
  have hB: Tendsto (fun n:ℕ=>∑j∈Finset.range n,B j) atTop (𝓝 (∑'j,B j)):=
    (ENNReal.summable.hasSum.tendsto_sum_nat)
  have hM:=actual_subkernel_survival_zero K (Kernel.measurable K) μ (measure_lt_top _ _) (by norm_num) hDecay
  have hL: Tendsto (fun n:ℕ=>(∑j∈Finset.range n,A j)+(∑j∈Finset.range n,B j)+(M n) univ) atTop
      (𝓝 ((∑'j,A j)+(∑'j,B j))):=by simpa only [add_zero] using (hA.add hB).add hM
  have he: (∑'j,A j)+(∑'j,B j)=μ univ:=tendsto_nhds_unique hL (by simp_rw [hS];exact tendsto_const_nhds)
  unfold matchedReleaseCommonOutput
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact he

/-- Projection of a dominated matched transition stays dominated
under arbitrary positive state distributions. This is what allows
the error sum to run over the unmodified representative process. -/
lemma actual_projected_bind_domination (p:S→X)(hp:Measurable p)
    (K:Kernel S S)(R:Kernel X X)(hR:∀s,Measure.map p (K s)≤R (p s))
    {μ:Measure S}{ν:Measure X}(hμ:Measure.map p μ≤ν):
    Measure.map p (μ.bind K)≤ν.bind R:=by
  apply Measure.le_iff.mpr;intro B hB
  rw [Measure.map_apply hp hB,Measure.bind_apply (hp hB) (Kernel.measurable K).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable R).aemeasurable]
  calc
    _≤∫⁻s,R (p s) B∂μ:=lintegral_mono (fun s=>by
      have h:=hR s B;rw [Measure.map_apply hp hB] at h;exact h)
    _=∫⁻x,R x B∂Measure.map p μ:=(lintegral_map (R.measurable_coe hB) hp).symm
    _≤_:=lintegral_mono' hμ le_rfl

lemma actual_matched_iterate_projection (p:S→X)(hp:Measurable p)
    (K:Kernel S S)(R:Kernel X X)(hR:∀s,Measure.map p (K s)≤R (p s))
    {μ:Measure S}{ν:Measure X}(hμ:Measure.map p μ≤ν)(n:ℕ):
    Measure.map p (iterateSubkernel K μ n)≤ iterateSubkernel R ν n:=by
  induction n with
  | zero=>exact hμ
  | succ n ih=>rw [iterateSubkernel_succ,iterateSubkernel_succ];exact actual_projected_bind_domination p hp K R hR ih

lemma actual_matched_terminal_domination (p:S→X)(hp:Measurable p)
    (K:Kernel S S)(R:Kernel X X)(T:Kernel S Y)(U:Kernel X Y)
    (hR:∀s,Measure.map p (K s)≤R (p s))(hT:∀s,T s≤U (p s))
    {μ:Measure S}{ν:Measure X}(hμ:Measure.map p μ≤ν):
    matchedReleaseCommonOutput K T μ≤Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U):=by
  apply Measure.le_iff.mpr;intro B hB
  unfold matchedReleaseCommonOutput
  rw [Measure.sum_apply _ hB,Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum;intro n
  rw [Measure.bind_apply hB (Kernel.measurable T).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable U).aemeasurable]
  calc
    _≤∫⁻s,U (p s) B∂iterateSubkernel K μ n:=lintegral_mono (fun s=>hT s B)
    _=∫⁻x,U x B∂Measure.map p (iterateSubkernel K μ n):=(lintegral_map (U.measurable_coe hB) hp).symm
    _≤_:=lintegral_mono' (actual_matched_iterate_projection p hp K R hR hμ n) le_rfl

lemma actual_matched_loss_domination (p:S→X)(hp:Measurable p)
    (K:Kernel S S)(R:Kernel X X)(T:Kernel S Y)(hR:∀s,Measure.map p (K s)≤R (p s))
    {μ:Measure S}{ν:Measure X}(hμ:Measure.map p μ≤ν)
    {cost:X→ℝ≥0∞}(hCost:Measurable cost)(hLoss:∀n:ℕ,∀ᵐs∂iterateSubkernel K μ n,matchedReleaseLoss K T s≤cost (p s)):
    (∑'n:ℕ,∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ n)≤
      ∑'n:ℕ,∫⁻x,cost x∂iterateSubkernel R ν n:=by
  apply ENNReal.tsum_le_tsum;intro n
  calc
    _≤∫⁻s,cost (p s)∂iterateSubkernel K μ n:=lintegral_mono_ae (hLoss n)
    _=∫⁻x,cost x∂Measure.map p (iterateSubkernel K μ n):=(lintegral_map hCost hp).symm
    _≤_:=lintegral_mono' (actual_matched_iterate_projection p hp K R hR hμ n) le_rfl

end Caloric.Actual
