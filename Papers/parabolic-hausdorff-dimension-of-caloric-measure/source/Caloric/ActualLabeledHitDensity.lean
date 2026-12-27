import Caloric.ActualPhysicalJointScale
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! Conditional actual finite hit law with a countable group label.
Left RN time densities are chosen measurably in the actual clock
environment, with full time×label and clock×time×count measure
identities. The reverse implication global AC→a.e. conditional
AC is also actual, by finite equivalent reference and true
kernel Radon--Nikodym disintegration. This restores the next
stage's genuine causal choice from Prop2's global norm estimate.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {W E:Type*}[MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E]

def actualLabelSlice {W E:Type*}[MeasurableSpace W][MeasurableSpace E][MeasurableSingletonClass E]
    (κ:Kernel W (ℝ×E))(e:E):Kernel W (ℝ×E):=
  κ.restrict (MeasurableSet.univ.prod (measurableSet_singleton e))

def actualLabelTimeKernel (κ:Kernel W (ℝ×E))(e:E):Kernel W ℝ:=
  (actualLabelSlice κ e).fst

instance (κ:Kernel W (ℝ×E))[IsFiniteKernel κ](e:E):
    IsFiniteKernel (actualLabelTimeKernel κ e):=by
  unfold actualLabelTimeKernel actualLabelSlice
  infer_instance

theorem actualLabelTimeKernel_apply (κ:Kernel W (ℝ×E))(e:E)(w:W):
    actualLabelTimeKernel κ e w=Measure.map Prod.fst ((κ w).restrict (univ×ˢ{e})):=by
  rw [actualLabelTimeKernel,Kernel.fst_apply,actualLabelSlice,Kernel.restrict_apply]

theorem actualLabelTimeKernel_le (κ:Kernel W (ℝ×E))(e:E)(w:W):
    actualLabelTimeKernel κ e w≤κ.fst w:=by
  rw [actualLabelTimeKernel_apply,Kernel.fst_apply]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

/-- Full slice law, not just mass: the label is restored by
embedding its actual time marginal. -/
theorem actualLabelTimeKernel_slice (κ:Kernel W (ℝ×E))(e:E)(w:W):
    Measure.map (fun t:ℝ=>(t,e)) (actualLabelTimeKernel κ e w)=
      (κ w).restrict (univ×ˢ{e}):=by
  let A:Set (ℝ×E):=univ×ˢ{e}
  have hA:MeasurableSet A:=MeasurableSet.univ.prod (measurableSet_singleton e)
  have hF:Measurable (fun t:ℝ=>(t,e)):=measurable_id.prodMk measurable_const
  rw [actualLabelTimeKernel_apply,Measure.map_map hF measurable_fst]
  change Measure.map (fun z:ℝ×E=>(z.1,e)) ((κ w).restrict A)=(κ w).restrict A
  have hEq:(fun z:ℝ×E=>(z.1,e))=ᵐ[(κ w).restrict A]id:=by
    filter_upwards [ae_restrict_mem hA] with z hz
    exact Prod.ext rfl ((Set.mem_singleton_iff.mp hz.2).symm)
  rw [Measure.map_congr hEq,Measure.map_id]

theorem actualLabelTimeKernel_partition (κ:Kernel W (ℝ×E))(w:W):
    Measure.sum (fun e=>Measure.map (fun t:ℝ=>(t,e)) (actualLabelTimeKernel κ e w))=κ w:=by
  let A:E→Set (ℝ×E):=fun e=>univ×ˢ{e}
  have hA:∀e,MeasurableSet (A e):=fun e=>MeasurableSet.univ.prod (measurableSet_singleton e)
  have hDis:Pairwise (Disjoint on A):=by
    intro e e' he
    rw [Function.onFun,Set.disjoint_left]
    intro z hz hz'
    exact he ((Set.mem_singleton_iff.mp hz.2).symm.trans (Set.mem_singleton_iff.mp hz'.2))
  have hCover:⋃e,A e=univ:=by
    ext z
    simp [A]
  simp_rw [actualLabelTimeKernel_slice]
  change Measure.sum (fun e=>(κ w).restrict (A e))=κ w
  rw [←Measure.restrict_iUnion hDis hA,hCover,Measure.restrict_univ]

def actualLabelTimeDensity (κ:Kernel W (ℝ×E))(v:W×(ℝ×E)):ℝ≥0∞:=
  renewalLeftDensity (actualLabelTimeKernel κ v.2.2 v.1) v.2.1

theorem actualLabelTimeDensity_measurable (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]:
    Measurable (actualLabelTimeDensity κ):=by
  let G:(W×ℝ)×E→ℝ≥0∞:=fun v=>renewalLeftDensity (actualLabelTimeKernel κ v.2 v.1.1) v.1.2
  have hG:Measurable G:=by
    apply measurable_from_prod_countable_left
    intro e
    change Measurable (fun v:W×ℝ=>renewalLeftDensity (actualLabelTimeKernel κ e v.1) v.2)
    exact renewalKernel_leftDensity_measurable (actualLabelTimeKernel κ e)
  let T:W×(ℝ×E)→(W×ℝ)×E:=fun v=>((v.1,v.2.1),v.2.2)
  have hT:Measurable T:=(measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  change Measurable (G∘T)
  exact hG.comp hT

theorem actualLabelTimeDensity_slice (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    (w:W)(hAC:κ.fst w≪(volume:Measure ℝ))(e:E):
    actualLabelTimeKernel κ e w=volume.withDensity (fun t=>actualLabelTimeDensity κ (w,t,e)):=by
  let ν:=actualLabelTimeKernel κ e w
  have hν:ν≪(volume:Measure ℝ):=(actualLabelTimeKernel_le κ e w).absolutelyContinuous.trans hAC
  change ν=volume.withDensity (renewalLeftDensity ν)
  rw [withDensity_congr_ae (renewalLeftDensity_ae_rnDeriv ν hν),Measure.withDensity_rnDeriv_eq _ _ hν]

/-- Actual conditional time-label measure recovers exactly from
the single measurable left-RN density family. -/
theorem actualLabeledHit_density_at (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    (w:W)(hAC:κ.fst w≪(volume:Measure ℝ)):
    κ w=((volume:Measure ℝ).prod (Measure.count:Measure E)).withDensity
        (fun z=>actualLabelTimeDensity κ (w,z)):=by
  let ν:Measure (ℝ×E):=(volume:Measure ℝ).prod Measure.count
  let g:ℝ×E→ℝ≥0∞:=fun z=>actualLabelTimeDensity κ (w,z)
  have hg:Measurable g:=(actualLabelTimeDensity_measurable κ).comp (measurable_const.prodMk measurable_id)
  change κ w=ν.withDensity g
  apply Measure.ext_of_lintegral
  intro F hF
  have hG:Measurable (fun z=>g z*F z):=hg.mul hF
  rw [←actualLabelTimeKernel_partition κ w,lintegral_sum_measure]
  calc
    _=∑'e,∫⁻t,F (t,e)∂actualLabelTimeKernel κ e w:=by
      congr 1
      funext e
      have hE:Measurable (fun t:ℝ=>(t,e)):=measurable_id.prodMk measurable_const
      exact lintegral_map hF hE
    _=∑'e,∫⁻t,g (t,e)*F (t,e)∂volume:=by
      congr 1
      funext e
      have hE:Measurable (fun t:ℝ=>(t,e)):=measurable_id.prodMk measurable_const
      rw [actualLabelTimeDensity_slice κ w hAC e]
      exact lintegral_withDensity_eq_lintegral_mul _ (hg.comp hE) (hF.comp hE)
    _=∫⁻e,(∫⁻t,g (t,e)*F (t,e)∂volume)∂Measure.count:=(lintegral_count _).symm
    _=∫⁻z,(g z*F z)∂ν:=(lintegral_prod_symm' _ hG).symm
    _=_:=(lintegral_withDensity_eq_lintegral_mul _ hg hF).symm

/-- The whole clock×time×label reference density, with EXACT
conditional-law interpretation at each good realization. -/
theorem actualLabeledHit_joint_density (μ:Measure W)[SFinite μ]
    (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    (hAC:∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ)):
    μ⊗ₘκ=(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity
      (actualLabelTimeDensity κ):=by
  let ν:Measure (ℝ×E):=(volume:Measure ℝ).prod Measure.count
  let g:=actualLabelTimeDensity κ
  have hg:Measurable g:=actualLabelTimeDensity_measurable κ
  apply Measure.ext_of_lintegral
  intro F hF
  rw [Measure.lintegral_compProd hF,lintegral_withDensity_eq_lintegral_mul _ hg hF,
    lintegral_prod _ (hg.mul hF).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hAC] with w hw
  rw [actualLabeledHit_density_at κ w hw]
  have hW:Measurable (fun z:ℝ×E=>(w,z)):=measurable_const.prodMk measurable_id
  exact lintegral_withDensity_eq_lintegral_mul _ (hg.comp hW) (hF.comp hW)

/-- No uniform conditional density hypothesis is needed at the
next stage: global actual joint AC implies time-marginal AC at
almost every original clock. The finite equivalent reference
enables ordinary kernel RN disintegration even for Lebesgue×
count reference of infinite total mass. -/
theorem actualLabeledHit_conditional_ac (μ:Measure W)[SFinite μ]
    (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated W (ℝ×E)]
    (hAC:μ⊗ₘκ≪μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))):
    ∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ):=by
  let ν:Measure (ℝ×E):=(volume:Measure ℝ).prod Measure.count
  have hRef:μ.prod ν≪μ.prod ν.toFinite:=
    (Measure.AbsolutelyContinuous.refl μ).prod (absolutelyContinuous_toFinite ν)
  have hFinite:μ⊗ₘκ≪μ⊗ₘKernel.const W ν.toFinite:=by
    rw [Measure.compProd_const]
    exact hAC.trans hRef
  have hSect:=hFinite.kernel_of_compProd
  filter_upwards [hSect] with w hw
  have hFull:κ w≪ν:=(show κ w≪ν.toFinite from hw).trans (toFinite_absolutelyContinuous ν)
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h0
  rw [Kernel.fst_apply' _ _ hS]
  apply hFull
  have he:{p:ℝ×E|p.1∈S}=S×ˢuniv:=by ext p;simp
  rw [he]
  change (volume.prod (Measure.count:Measure E)) (S×ˢuniv)=0
  rw [Measure.prod_prod,h0,zero_mul]

/-- Match any global actual output density with the canonical
causal left-RN versions. In particular its proven Lq energy is
the energy of the next-stage input densities, not that of an
unrelated representative. -/
theorem actualLabeledHit_density_unique (μ:Measure W)[SigmaFinite μ]
    (κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated W (ℝ×E)]
    (g:W×(ℝ×E)→ℝ≥0∞)(hg:Measurable g)
    (hEq:μ⊗ₘκ=(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity g):
    let ν:=μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))
    (∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ))∧actualLabelTimeDensity κ=ᵐ[ν]g:=by
  intro ν
  have hAC:μ⊗ₘκ≪ν:=by
    rw [hEq]
    exact withDensity_absolutelyContinuous ν g
  have hSect:=actualLabeledHit_conditional_ac μ κ hAC
  have h:=actualLabeledHit_joint_density μ κ hSect
  have hD:ν.withDensity (actualLabelTimeDensity κ)=ν.withDensity g:=h.symm.trans hEq
  exact ⟨hSect,(withDensity_eq_iff_of_sigmaFinite
    (actualLabelTimeDensity_measurable κ).aemeasurable hg.aemeasurable).mp hD⟩

end Caloric.Actual
