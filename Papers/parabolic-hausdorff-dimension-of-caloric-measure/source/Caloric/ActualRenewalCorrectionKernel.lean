import Caloric.ActualRenewalFinalList

/-! True final-choice correction KERNEL on the time/environment
input of source Proposition2, rather than just a family of
weighted path measures. For a fixed incoming conditional spatial
law κ, the kernel is independent of the density f. The actual
uniform sample and true Wiener path are integrated together,
retaining the actual final contact phase, time, location. The
weighted experiment equals bind of this kernel for EVERY
nonnegative measurable f; source-adapted weights receive the
proved Lemma9 L1 factor. No future-dependent f-specific kernel
selection is made. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

abbrev RenewalSampleRandomness:=ℝ×SpatialPath 1

def renewalSampleRandomnessLaw:Measure RenewalSampleRandomness:=
  renewalUnitUniform.prod (wienerMeasure 1)

instance :IsProbabilityMeasure renewalSampleRandomnessLaw:=by
  unfold renewalSampleRandomnessLaw;infer_instance

def renewalParameterLaw (n:ℕ):Measure (RenewalIncomingParam n):=
  (renewalEnvironment (n+1)).prod (volume:Measure ℝ)

def renewalExperimentAssoc (n:ℕ):
    (RenewalIncomingParam n×RenewalSampleRandomness)≃ᵐ RenewalExperiment n:=
  MeasurableEquiv.prodAssoc

theorem renewalExperimentAssoc_measurePreserving (n:ℕ):
    MeasurePreserving (renewalExperimentAssoc n)
      ((renewalParameterLaw n).prod renewalSampleRandomnessLaw)
      (renewalExperimentLaw n):=
  measurePreserving_prodAssoc (renewalEnvironment (n+1)) (volume:Measure ℝ)
    renewalSampleRandomnessLaw

/-- Genuine experiment with arbitrary measurable incoming time
density is exactly the weighted input marginal product with true
independent sampler/Wiener randomness; no normalization needed. -/
theorem renewalWeightedExperiment_assoc {n:ℕ}
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f):
    Measure.map (renewalExperimentAssoc n)
      (((renewalParameterLaw n).withDensity f).prod renewalSampleRandomnessLaw)=
      renewalWeightedExperiment f:=by
  let T:=renewalExperimentAssoc n
  let ν:=renewalParameterLaw n
  let Q:=renewalSampleRandomnessLaw
  let P:=renewalExperimentLaw n
  have hT:=renewalExperimentAssoc_measurePreserving n
  ext A hA
  rw [Measure.map_apply T.measurable hA,prod_withDensity_left hf,
    withDensity_apply _ (T.measurable hA)]
  change (∫⁻v in T ⁻¹' A,f v.1∂ν.prod Q)=
    P.withDensity (fun v=>f (renewalExperimentParam v)) A
  rw [withDensity_apply _ hA,←lintegral_indicator (T.measurable hA),←lintegral_indicator hA]
  have he:((T ⁻¹' A).indicator (fun v=>f v.1))=
      (A.indicator (fun v=>f (renewalExperimentParam v)))∘T:=by
    funext v
    by_cases h:T v∈A
    · rw [indicator_of_mem (show v∈T ⁻¹' A from h)]
      change f v.1=A.indicator (fun v=>f (renewalExperimentParam v)) (T v)
      rw [indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (show v∉T ⁻¹' A from h)]
      change 0=A.indicator (fun v=>f (renewalExperimentParam v)) (T v)
      rw [indicator_of_notMem h]
  rw [he]
  exact hT.lintegral_comp_emb T.measurableEmbedding _

/-- Actual finite terminal correction, indexed by final oldest
level i, as a positive measurable subprobability kernel. It
takes the actual input environment/time and samples the original
conditionally distributed initial location and complete Wiener
path, retaining only the actual terminal list event. -/
def renewalActualFinalKernel {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    Kernel (RenewalIncomingParam n) (RenewalFamily (n+1)×RenewalReleaseState):=
  let T:=renewalExperimentAssoc n
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  ((Kernel.id ×ₖ Kernel.const (RenewalIncomingParam n) renewalSampleRandomnessLaw).restrict
    (T.measurable (renewalFinalListFinite_measurable hB ha κ hC x₀ i))).map
      (renewalExperimentRecord B a κ C x₀ 0∘T)

instance {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    IsFiniteKernel (renewalActualFinalKernel hB ha κ hC x₀ i):=by
  unfold renewalActualFinalKernel
  infer_instance

theorem renewalActualFinalKernel_apply {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))
    (v:RenewalIncomingParam n){E:Set (RenewalFamily (n+1)×RenewalReleaseState)}
    (hE:MeasurableSet E):
    renewalActualFinalKernel hB ha κ hC x₀ i v E=
      renewalSampleRandomnessLaw {q|
        renewalExperimentAssoc n (v,q)∈renewalFinalListFinite (B:=B) a κ C x₀ i∧
        renewalExperimentRecord B a κ C x₀ 0 (renewalExperimentAssoc n (v,q))∈E}:=by
  let T:=renewalExperimentAssoc n
  let F:=renewalExperimentRecord B a κ C x₀ 0∘T
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  have hF:Measurable F:=(renewalExperimentRecord_measurable hB ha κ hC x₀ 0).comp T.measurable
  have hA:MeasurableSet (T ⁻¹' A):=T.measurable (renewalFinalListFinite_measurable hB ha κ hC x₀ i)
  unfold renewalActualFinalKernel
  rw [Kernel.map_apply' _ hF _ hE,Kernel.restrict_apply' _ _ _ (hF hE),
    Kernel.id_prod_apply' _ _ ((hF hE).inter hA),Kernel.const_apply]
  congr 1
  ext q
  exact and_comm

theorem renewalActualFinalKernel_mass_bound {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))(v:RenewalIncomingParam n):
    renewalActualFinalKernel hB ha κ hC x₀ i v univ≤1:=by
  rw [renewalActualFinalKernel_apply hB ha κ hC x₀ i v MeasurableSet.univ]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

/-- Exact true final correction output on EVERY nonnegative
measurable f, using the same fixed underlying kernel. This is
the positive operator input needed by source interpolation. -/
theorem renewalActualFinalKernel_bind {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f):
    ((renewalParameterLaw n).withDensity f).bind (renewalActualFinalKernel hB ha κ hC x₀ i)=
      renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f:=by
  let μ:Measure (RenewalIncomingParam n):=(renewalParameterLaw n).withDensity f
  let Q:=renewalSampleRandomnessLaw
  let T:=renewalExperimentAssoc n
  let F:=renewalExperimentRecord B a κ C x₀ 0
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let K:=renewalActualFinalKernel hB ha κ hC x₀ i
  have hF:=renewalExperimentRecord_measurable hB ha κ hC x₀ 0
  have hA:=renewalFinalListFinite_measurable hB ha κ hC x₀ i
  have hK:Measurable K:=Kernel.measurable K
  have hMap:Measure.map (F∘T) ((μ.prod Q).restrict (T ⁻¹' A))=
      renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f:=by
    rw [←Measure.map_map hF T.measurable,←Measure.restrict_map T.measurable hA,
      renewalWeightedExperiment_assoc f hf]
    rfl
  rw [←hMap]
  ext E hE
  rw [Measure.bind_apply hE hK.aemeasurable,Measure.map_apply (hF.comp T.measurable) hE,
    Measure.restrict_apply ((hF.comp T.measurable) hE),
    Measure.prod_apply (((hF.comp T.measurable) hE).inter (T.measurable hA))]
  apply lintegral_congr
  intro v
  rw [renewalActualFinalKernel_apply hB ha κ hC x₀ i v hE]
  congr 1
  ext q
  exact and_comm

/-- Uniform exact Lemma9 total mass bound for the actual positive
correction kernel on all admissible adapted inputs. The scalar
weighted measure on the right is precisely the same phase/time
input norm. -/
theorem renewalActualFinalKernel_L1 {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (w₀:RenewalPhase)(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    (((renewalParameterLaw n).withDensity f).bind
      (renewalActualFinalKernel (by omega:0<2*K) ha κ hC.isClosed x₀ i)) univ≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((2*K:ℕ):ℝ)⁻¹))^(n-i.val))*
      ((renewalParameterLaw n).withDensity f) univ:=by
  have hB:0<2*K:=by omega
  rw [renewalActualFinalKernel_bind hB ha κ hC.isClosed x₀ i f hf]
  have H:=renewalActualFinalSubmeasure_L1_bound hK ha κ hκ hκInd hC hCn hx₀ w₀
    f hf hfPast hfInd hOlder i hi
  have hMass:(∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n)=
      ((renewalParameterLaw n).withDensity f) univ:=by
    have h:=congrArg (fun μ:Measure (RenewalExperiment n)=>μ univ)
      (renewalWeightedExperiment_assoc f hf)
    rw [Measure.map_apply (renewalExperimentAssoc n).measurable MeasurableSet.univ,preimage_univ,
      ←univ_prod_univ,Measure.prod_prod,show renewalSampleRandomnessLaw univ=1 from measure_univ,mul_one,
      renewalWeightedExperiment,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact h.symm
  rwa [hMass] at H


/-- Output coordinate, absolute time and finite group label
projection is permitted after the actual full terminal record.
It preserves total mass exactly, hence the same adapted input
L1 bound. The projected positive kernel is still fixed
independently of f. -/
theorem renewalActualFinalKernel_map_bind {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    {Y:Type*}[MeasurableSpace Y]
    (L:RenewalFamily (n+1)×RenewalReleaseState→ Y)(hL:Measurable L):
    ((renewalParameterLaw n).withDensity f).bind
      ((renewalActualFinalKernel hB ha κ hC x₀ i).map L)=
      Measure.map L (renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f):=by
  let ν:Measure (RenewalIncomingParam n):=(renewalParameterLaw n).withDensity f
  let K:=renewalActualFinalKernel hB ha κ hC x₀ i
  have hBind:=renewalActualFinalKernel_bind hB ha κ hC x₀ i f hf
  rw [←hBind,Measure.map_bind (Kernel.measurable K).aemeasurable hL.aemeasurable]
  congr 1
  funext v
  exact Kernel.map_apply K hL v

theorem renewalActualFinalKernel_map_mass {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    {Y:Type*}[MeasurableSpace Y]
    (L:RenewalFamily (n+1)×RenewalReleaseState→ Y)(hL:Measurable L):
    (((renewalParameterLaw n).withDensity f).bind
      ((renewalActualFinalKernel hB ha κ hC x₀ i).map L)) univ=
      renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f univ:=by
  rw [renewalActualFinalKernel_map_bind hB ha κ hC x₀ i f hf L hL,
    Measure.map_apply hL MeasurableSet.univ,preimage_univ]

end Caloric.Actual
