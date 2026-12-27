import Caloric.ActualHarmonicProbability
import Caloric.ActualRenewalNestedMarkov
import Caloric.ActualAllPoleBackwardBlock
import Caloric.ActualInteriorExitContinuity
import Caloric.ActualSelectionInfiniteClock

/-! True spatial exit law at all starts, spatial time invariance,
measurable kernel, nested stopped-kernel identity and weak interior
continuity. Reuses the genuine full Wiener stopped-frame law (not a
postulated elliptic Markov property). Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
set_option maxHeartbeats 2800000

theorem ellipticPole_continuous {n:ℕ}:Continuous (@harmonicPole n):=
  continuous_id.prodMk continuous_const

theorem ellipticCylinder_compl_nonempty {n:ℕ}{D:Set (Spatial n)}(h:Dᶜ.Nonempty):
    (harmonicCylinder D)ᶜ.Nonempty:=by
  obtain ⟨x,hx⟩:=h
  exact ⟨harmonicPole x,hx⟩

theorem ellipticCylinder_exitTime_eq {n:ℕ}(D:Set (Spatial n))(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n):
    exitTime c (harmonicCylinder D) z p=harmonicExitTime D z.1 p:=by
  unfold harmonicExitTime exitTime
  congr 1

theorem ellipticCylinder_exitPoint_fst {n:ℕ}(D:Set (Spatial n))(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n):
    (exitPoint c (harmonicCylinder D) z p).1=harmonicExitPoint D z.1 p:=by
  rw [exitPoint,ellipticCylinder_exitTime_eq,harmonicExitPoint_formula]
  rfl

theorem ellipticCylinder_pushforward {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (c:Clock)(z:SpaceTime n):
    Measure.map Prod.fst (caloricMeasure (wienerMeasure n) c (harmonicCylinder D) z)=
      harmonicMeasure D z.1:=by
  rw [caloricMeasure,harmonicMeasure,
    Measure.map_map measurable_fst (exitPoint_measurable (harmonicCylinder_open hD) z)]
  have hF:(fun p=>Prod.fst (exitPoint c (harmonicCylinder D) z p))=
      harmonicExitPoint D z.1:=funext (ellipticCylinder_exitPoint_fst D c z)
  rw [show Prod.fst∘exitPoint c (harmonicCylinder D) z=
    (fun p=>Prod.fst (exitPoint c (harmonicCylinder D) z p)) from rfl,hF]
  congr 1

theorem ellipticExitTime_finite_all {n:ℕ}(hn:0<n){D:Set (Spatial n)}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(x:Spatial n):
    ∀ᵐp∂wienerMeasure n,harmonicExitTime D x p≠⊤:=by
  by_cases hx:x∈D
  · exact harmonic_exit_finite_of_bounded hn hD hB hx
  · filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    have hT:=renewal_exitTime_zero_of_outside (harmonicCylinder_open hD)
      (z:=harmonicPole x) (show harmonicPole x∉harmonicCylinder D from hx) p hp
    change harmonicExitTime D x p=0 at hT
    rw [hT]
    exact ENNReal.zero_ne_top

theorem ellipticMeasure_probability_all {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(x:Spatial n):
    IsProbabilityMeasure (harmonicMeasure D x):=by
  constructor
  rw [harmonicMeasure_total hD x]
  exact (mem_ae_iff_prob_eq_one (finiteExitSet_measurable (harmonicCylinder_open hD)
    (harmonicPole x))).mp (ellipticExitTime_finite_all hn hD hB x)

theorem ellipticMeasure_outside_dirac {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {x:Spatial n}(hx:x∉D):harmonicMeasure D x=Measure.dirac x:=by
  have hT:∀ᵐp∂wienerMeasure n,harmonicExitTime D x p=0:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    exact renewal_exitTime_zero_of_outside (harmonicCylinder_open hD)
      (z:=harmonicPole x) hx p hp
  have hR:(wienerMeasure n).restrict {p|harmonicExitTime D x p≠∞}=wienerMeasure n:=
    Measure.restrict_eq_self_of_ae_mem (hT.mono fun p hp=>by simp [hp])
  have hP:harmonicExitPoint D x=ᵐ[wienerMeasure n](fun _=>x):=by
    filter_upwards [hT,wiener_zero_ae (wienerLaw_actual n)] with p ht hp
    simp [harmonicExitPoint_formula,ht,hp]
  rw [harmonicMeasure,hR,Measure.map_congr hP,Measure.map_const,measure_univ,one_smul]

theorem ellipticExitPoint_frontier {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {x:Spatial n}(hx:x∈D){p:SpatialPath n}(hp:p 0=0)(ht:harmonicExitTime D x p≠⊤):
    harmonicExitPoint D x p∈frontier D:=by
  have he:=exitPoint_mem_frontier (c:=.forward) (harmonicCylinder_open hD)
    (z:=harmonicPole x) hx hp ht
  rw [frontier,(harmonicCylinder_open hD).interior_eq] at he
  have hC:IsClosed (Prod.fst ⁻¹' closure D : Set (SpaceTime n)):=
    isClosed_closure.preimage continuous_fst
  have hSub:harmonicCylinder D⊆Prod.fst ⁻¹' closure D:=fun _ hy=>subset_closure hy
  rw [frontier,hD.interior_eq]
  exact ⟨closure_minimal hSub hC he.1,harmonic_exit_outside hD ht⟩

theorem ellipticMeasure_frontier_full {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {x:Spatial n}(hx:x∈D):harmonicMeasure D x (frontier D)ᶜ=0:=by
  rw [harmonicMeasure_apply hD x isClosed_frontier.measurableSet.compl]
  apply measure_mono_null (t:={p:SpatialPath n|p 0≠0})
  · intro p hp h0
    exact hp.1 (ellipticExitPoint_frontier hD hx h0 hp.2)
  · exact ae_iff.mp (wiener_zero_ae (wienerLaw_actual n))

def ellipticKernel {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D):Kernel (Spatial n) (Spatial n):=
  ((actualPhysicalHitKernel (harmonicCylinder_open hD)).map Prod.fst).comap
    harmonicPole ellipticPole_continuous.measurable

theorem ellipticKernel_eq {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)(x:Spatial n):
    ellipticKernel hD x=harmonicMeasure D x:=by
  rw [ellipticKernel,Kernel.comap_apply,Kernel.map_apply _ measurable_fst,
    actualPhysicalHitKernel_caloric]
  exact ellipticCylinder_pushforward hD .forward (harmonicPole x)

instance {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D):IsFiniteKernel (ellipticKernel hD):=by
  unfold ellipticKernel
  infer_instance

theorem ellipticKernel_nested {n:ℕ}{A D:Set (Spatial n)}(hA:IsOpen A)(hD:IsOpen D)
    (hC:Aᶜ.Nonempty)(hSub:A⊆D)(x:Spatial n):
    (harmonicMeasure A x).bind (ellipticKernel hD)=harmonicMeasure D x:=by
  let Ω:=harmonicCylinder D
  let V:=harmonicCylinder A
  let hΩ:=harmonicCylinder_open hD
  let hV:=harmonicCylinder_open hA
  let z:=harmonicPole x
  have hEq:=actualNestedPhysicalHitKernel_bind hV (ellipticCylinder_compl_nonempty hC)
    hΩ (show V⊆Ω from fun _ h=>hSub h) z
  ext S hS
  rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable]
  have hInner:(fun y:SpaceTime n=>ellipticKernel hD y.1 S)=
      (fun y=>actualPhysicalHitKernel hΩ y (Prod.fst ⁻¹' S)):=by
    funext y
    rw [ellipticKernel_eq,←ellipticCylinder_pushforward hD .forward y,
      Measure.map_apply measurable_fst hS,←actualPhysicalHitKernel_caloric hΩ y]
  have hM:Measurable (fun y:Spatial n=>ellipticKernel hD y S):=Kernel.measurable_coe _ hS
  have hAm:Measure.map Prod.fst (caloricMeasure (wienerMeasure n) .forward V z)=harmonicMeasure A x:=
    ellipticCylinder_pushforward hA .forward z
  rw [←hAm,lintegral_map hM measurable_fst]
  change (∫⁻y,ellipticKernel hD y.1 S ∂caloricMeasure (wienerMeasure n) .forward V z)=_
  rw [hInner,←actualPhysicalHitKernel_caloric hV z,
    ←Measure.bind_apply (hS.preimage measurable_fst) (Kernel.measurable _).aemeasurable,
    hEq,actualPhysicalHitKernel_caloric hΩ z,
    ←Measure.map_apply measurable_fst hS]
  exact congrArg (fun μ:Measure (Spatial n)=>μ S) (ellipticCylinder_pushforward hD .forward z)

def ellipticExitIntegral {n:ℕ}(D:Set (Spatial n))(g:Spatial n→ℝ≥0∞)(x:Spatial n):ℝ≥0∞:=
  ∫⁻y,g y∂harmonicMeasure D x

theorem ellipticExitIntegral_measurable {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {g:Spatial n→ℝ≥0∞}(hg:Measurable g):Measurable (ellipticExitIntegral D g):=by
  unfold ellipticExitIntegral
  simp_rw [←ellipticKernel_eq hD]
  exact hg.lintegral_kernel

theorem ellipticExitIntegral_nested {n:ℕ}{A D:Set (Spatial n)}(hA:IsOpen A)(hD:IsOpen D)
    (hC:Aᶜ.Nonempty)(hSub:A⊆D){g:Spatial n→ℝ≥0∞}(hg:Measurable g)(x:Spatial n):
    ellipticExitIntegral A (ellipticExitIntegral D g) x=ellipticExitIntegral D g x:=by
  unfold ellipticExitIntegral
  simp_rw [←ellipticKernel_eq hD]
  rw [←Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable,
    ellipticKernel_nested hA hD hC hSub,ellipticKernel_eq hD]

theorem ellipticExitIntegral_outside {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {g:Spatial n→ℝ≥0∞}(hg:Measurable g){x:Spatial n}(hx:x∉D):
    ellipticExitIntegral D g x=g x:=by
  rw [ellipticExitIntegral,ellipticMeasure_outside_dirac hD hx,lintegral_dirac' _ hg]

theorem ellipticInterior_event_liminf {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (hC:Dᶜ.Nonempty){x:Spatial n}(hx:x∈D)(xj:ℕ→Spatial n)
    (hConv:Tendsto xj atTop (𝓝 x)){E:Set (Spatial n)}(hE:MeasurableSet E):
    harmonicMeasure D x E≤liminf (fun j=>harmonicMeasure D (xj j) E) atTop:=by
  let Ω:=harmonicCylinder D
  let hΩ:=harmonicCylinder_open hD
  have h:=actual_forward_interior_event_liminf hΩ (ellipticCylinder_compl_nonempty hC)
    (harmonicPole x) (show harmonicPole x∈Ω from hx)
    (harmonicPole∘xj) (ellipticPole_continuous.continuousAt.tendsto.comp hConv)
    (hE.preimage measurable_fst)
  simp_rw [actualPhysicalHitKernel_caloric hΩ,
    ←Measure.map_apply measurable_fst hE,ellipticCylinder_pushforward hD .forward] at h
  exact h

theorem ellipticExitTest_continuousOn {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)(f:Spatial n→ᵇℝ):
    ContinuousOn (fun x=>∫y,f y∂harmonicMeasure D x) D:=by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro xj₀ hConv₀
  let xj (j:ℕ):Spatial n:=(xj₀ j).val
  have hConv:Tendsto xj atTop (𝓝 x.val):=continuous_subtype_val.continuousAt.tendsto.comp hConv₀
  let μ(j:ℕ):ProbabilityMeasure (Spatial n):=
    ⟨harmonicMeasure D (xj j),ellipticMeasure_probability_all hn hD hB _⟩
  let ν:ProbabilityMeasure (Spatial n):=
    ⟨harmonicMeasure D x.val,ellipticMeasure_probability_all hn hD hB _⟩
  have h:Tendsto μ atTop (𝓝 ν):=by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    exact ellipticInterior_event_liminf hD hC x.property xj hConv hG.measurableSet
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

#print axioms ellipticCylinder_pushforward
#print axioms ellipticMeasure_probability_all
#print axioms ellipticMeasure_outside_dirac
#print axioms ellipticMeasure_frontier_full
#print axioms ellipticKernel_nested
#print axioms ellipticExitIntegral_nested
#print axioms ellipticExitTest_continuousOn
end Caloric.Actual
