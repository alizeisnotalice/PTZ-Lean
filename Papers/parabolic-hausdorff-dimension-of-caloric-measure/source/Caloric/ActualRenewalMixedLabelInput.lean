import Caloric.ActualLabeledRefinementEnergy

/-! Actual previous physical mixed hit, actual spatial label map,
and the actual past-adapted older-closed incoming time densities
of Lemma9 use the same canonical labelled time mass. Adding a
new independent clock and selecting the child spatial labels
does not change the corresponding input energy, except for the
rigorously proved parent→child refinement gain. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {W E:Type*}[MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E]

def actualLocationLabelKernel (κ:Kernel W (ℝ×ℝ))(L:ℝ→E):Kernel W (ℝ×E):=
  κ.map (fun z=>(z.1,L z.2))

instance (κ:Kernel W (ℝ×ℝ))[IsFiniteKernel κ](L:ℝ→E):
    IsFiniteKernel (actualLocationLabelKernel κ L):=by unfold actualLocationLabelKernel;infer_instance

theorem actualLocationLabelKernel_time_marginal (κ:Kernel W (ℝ×ℝ))(L:ℝ→E)(hL:Measurable L)(w:W):
    (actualLocationLabelKernel κ L).fst w=κ.fst w:=by
  have hF:Measurable (fun z:ℝ×ℝ=>(z.1,L z.2)):=measurable_fst.prodMk (hL.comp measurable_snd)
  rw [Kernel.fst_apply,actualLocationLabelKernel,Kernel.map_apply _ hF,
    Measure.map_map measurable_fst hF,Kernel.fst_apply]
  rfl

theorem actualLocationLabelKernel_slice (κ:Kernel W (ℝ×ℝ))(L:ℝ→E)(hL:Measurable L)(w:W)(e:E):
    actualLabelTimeKernel (actualLocationLabelKernel κ L) e w=
      (κ.restrict (MeasurableSet.univ.prod (hL (measurableSet_singleton e))) ).fst w:=by
  have hF:Measurable (fun z:ℝ×ℝ=>(z.1,L z.2)):=measurable_fst.prodMk (hL.comp measurable_snd)
  ext S hS
  have hSS:MeasurableSet {p:ℝ×ℝ|p.1∈S}:=measurable_fst hS
  rw [actualLabelTimeKernel_set _ _ _ hS,actualLocationLabelKernel,
    Kernel.map_apply' _ hF _ (hS.prod (measurableSet_singleton e)),
    Kernel.fst_apply' _ _ hS,Kernel.restrict_apply' _ _ _ hSS]
  congr 1
  ext z
  simp

/-- Forgetting the newest actual iid clock sends exactly the
whole original product environment to the older product law. -/
theorem renewalForgetNewest_measurePreserving (n:ℕ):
    MeasurePreserving (renewalForgetNewest (n:=n)) (renewalEnvironment (n+1)) (renewalEnvironment n):=by
  let T:=renewalSplitClock (Fin.last n)
  have hT:=renewalSplitClock_measurePreserving (Fin.last n)
  have he:renewalForgetNewest (n:=n)=Prod.snd∘T:=by
    funext w j
    change w j.castSucc=(T w).2 j
    have h:=renewalInsertClock_other (Fin.last n) (T w).2 (T w).1 j
    rw [Fin.succAbove_last] at h
    change (T.symm ((T w).1,(T w).2)) j.castSucc=(T w).2 j at h
    rw [Prod.eta,T.symm_apply_apply] at h
    exact h
  refine ⟨renewalForgetNewest_measurable,?_⟩
  rw [he,←Measure.map_map measurable_snd T.measurable,hT.map_eq,
    Measure.map_snd_prod,measure_univ,one_smul]

/-- Actual group-restricted previous hit density and canonical
label marginal agree a.e. at every good older realization, despite
the explicit causal older-closed zero modification. -/
theorem renewalMixedLabelInput_canonical_ae {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](label:ℝ→E)(hl:Measurable label)(e:E)
    (w:RenewalFamily (n+2))
    (hAC:(renewalMixedHitKernel hB ha hC 0 L η (renewalForgetNewest w)).fst≪(volume:Measure ℝ)):
    let r:Fin (n+2)→ℝ:=fun j=>renewalListScale B a j.val
    let J:=renewalMixedHitKernel (n:=n) hB ha hC 0 L η
    let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 L η (hl (measurableSet_singleton e))
    (fun t=>renewalOlderInputDensity r κ (w,t))=ᵐ[volume]
      (fun t=>actualLabelTimeDensity (actualLocationLabelKernel J label) (renewalForgetNewest w,t,e)):=by
  intro r J κ
  let g:=renewalForgetNewest w
  have hν:(κ g).fst≪(volume:Measure ℝ):=
    (renewalMixedGroupedHitKernel_time_le hB ha hC 0 L η (hl (measurableSet_singleton e)) g).absolutelyContinuous.trans hAC
  have hSupp:∀ᵐt∂(κ g).fst,renewalOlderAllClosed r (w,t):=by
    filter_upwards [renewalMixedGroupedHitKernel_closed_support hB ha hC 0 L hL η
      (hl (measurableSet_singleton e)) g] with t ht
    intro i
    exact ht i (Nat.zero_le i.val)
  have hTime:=renewalOlderInputDensity_law r κ w hν hSupp
  have hLabel:(actualLocationLabelKernel J label).fst g≪(volume:Measure ℝ):=by
    rwa [actualLocationLabelKernel_time_marginal J label hl g,renewalTimeMarginal_apply]
  have hSlice:actualLabelTimeKernel (actualLocationLabelKernel J label) e g=(κ g).fst:=
    (actualLocationLabelKernel_slice J label hl g e).trans (Kernel.fst_apply _ _)
  have he:(volume:Measure ℝ).withDensity (fun t=>renewalOlderInputDensity r κ (w,t))=
      volume.withDensity (fun t=>actualLabelTimeDensity (actualLocationLabelKernel J label) (g,t,e)):=
    hTime.trans (hSlice.symm.trans (actualLabelTimeDensity_slice _ _ hLabel _))
  have hf:Measurable (fun t=>renewalOlderInputDensity r κ (w,t)):=
    (renewalOlderInputDensity_measurable r κ).comp (measurable_const.prodMk measurable_id)
  have hg:Measurable (fun t=>actualLabelTimeDensity (actualLocationLabelKernel J label) (g,t,e)):=
    (actualLabelTimeDensity_measurable _).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).mp he

/-- The actual group incoming densities used for Lemma9 on the
one-more-clock environment. This is the precise input energy of
the correction operators, not a free density version. -/
def renewalMixedLabelInputDensity {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](label:ℝ→E)(hl:Measurable label)
    (v:RenewalFamily (n+2)×(ℝ×E)):ℝ≥0∞:=
  renewalOlderInputDensity (fun j=>renewalListScale B a j.val)
    (renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 L η (hl (measurableSet_singleton v.2.2)))
    (v.1,v.2.1)

theorem renewalMixedLabelInputDensity_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(L:Spatial 1→ℝ)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](label:ℝ→E)(hl:Measurable label):
    Measurable (renewalMixedLabelInputDensity (n:=n) hB ha hC L η label hl):=by
  let K:(RenewalFamily (n+2)×ℝ)×E→ℝ≥0∞:=fun v=>
    renewalOlderInputDensity (fun j=>renewalListScale B a j.val)
      (renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 L η (hl (measurableSet_singleton v.2))) v.1
  have hK:Measurable K:=by
    apply measurable_from_prod_countable_left
    intro e
    let R:Fin (n+2)→ℝ:=fun j=>renewalListScale B a j.val
    let J:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 L η (hl (measurableSet_singleton e))
    change Measurable (renewalOlderInputDensity R J)
    exact renewalOlderInputDensity_measurable R J
  let T:RenewalFamily (n+2)×(ℝ×E)→(RenewalFamily (n+2)×ℝ)×E:=fun v=>((v.1,v.2.1),v.2.2)
  have hT:Measurable T:=(measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  change Measurable (K∘T)
  exact hK.comp hT

/-- EXACT input energy across all actual clocks, with the new
independent clock integrated out. At no point is conditioning on
future proposals used to obtain the correction L1 factor. -/
theorem renewalMixedLabelInput_energy {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(L:Spatial 1→ℝ)(hL:Measurable L)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](label:ℝ→E)(hl:Measurable label)(q:ℝ)
    (hAC:∀ᵐw∂renewalEnvironment (n+1),(renewalMixedHitKernel hB ha hC 0 L η w).fst≪(volume:Measure ℝ)):
    let J:=renewalMixedHitKernel (n:=n) hB ha hC 0 L η
    let f:=renewalMixedLabelInputDensity (n:=n) hB ha hC L η label hl
    (∫⁻v,(f v)^q∂(renewalEnvironment (n+2)).prod ((volume:Measure ℝ).prod (Measure.count:Measure E)))=
      ∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel J label) w q∂renewalEnvironment (n+1):=by
  intro J f
  let ν:Measure (ℝ×E):=(volume:Measure ℝ).prod Measure.count
  let F:=fun w=>actualGroupTimeEnergy (actualLocationLabelKernel J label) w q
  have hF:Measurable F:=actualGroupTimeEnergy_measurable _ _
  have hf:Measurable f:=renewalMixedLabelInputDensity_measurable hB ha hC L η label hl
  have hForget:=renewalForgetNewest_measurePreserving (n+1)
  have hGood:∀ᵐw∂renewalEnvironment (n+2),(J (renewalForgetNewest w)).fst≪(volume:Measure ℝ):=
    ae_of_ae_map hForget.measurable.aemeasurable (hForget.map_eq.symm ▸ hAC)
  rw [lintegral_prod _ (hf.pow_const q).aemeasurable]
  calc
    _=∫⁻w,F (renewalForgetNewest w)∂renewalEnvironment (n+2):=by
      apply lintegral_congr_ae
      filter_upwards [hGood] with w hw
      let g:ℝ×E→ℝ≥0∞:=fun z=>actualLabelTimeDensity (actualLocationLabelKernel J label) (renewalForgetNewest w,z)
      have hg:Measurable g:=(actualLabelTimeDensity_measurable _).comp (measurable_const.prodMk measurable_id)
      have hf':Measurable (fun z:ℝ×E=>f (w,z)):=hf.comp (measurable_const.prodMk measurable_id)
      change (∫⁻z,(f (w,z))^q∂ν)=∫⁻z,(g z)^q∂ν
      rw [lintegral_prod_symm' _ (hf'.pow_const q),lintegral_prod_symm' _ (hg.pow_const q)]
      apply lintegral_congr
      intro e
      have he:=renewalMixedLabelInput_canonical_ae hB ha hC L hL η label hl e w hw
      exact lintegral_congr_ae (he.fun_comp (fun x:ℝ≥0∞=>x^q))
    _=∫⁻w,F w∂Measure.map renewalForgetNewest (renewalEnvironment (n+2)):=
      (lintegral_map hF hForget.measurable).symm
    _=_:=by rw [hForget.map_eq]

end Caloric.Actual
