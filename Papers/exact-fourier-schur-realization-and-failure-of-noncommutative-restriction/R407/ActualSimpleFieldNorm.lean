import R407.ActualSimpleFieldBlocks
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

include hD in
lemma coreSimpleCell_measure (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range)(ha:a.val≠0):
    volume (coreSimpleCell D q a)=orbitDomainMeasure D (q ⁻¹' {a.val}):=by
  unfold orbitDomainMeasure
  rw [Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
    (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume:Measure (RealMat d)) (q.measurableSet_fiber a.val)]
  congr 1
  unfold coreSimpleCell
  simp [ha]
  rfl

/-- Exact genuine trace moment for any finite-valued matrix-core function
whose nonzero values have finite-measure support. -/
theorem coreSimpleOp_moment_eq (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞)
    {p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (coreSimpleOp D hD q)=
      ∫⁻x:D,ENNReal.ofReal ((finitelySupportedSchattenPNorm p (q x))^p) ∂orbitDomainMeasure D :=by
  let F:=coreFieldLabels D q
  have hF:=coreFieldLabels_mem D q
  rw [coreSimpleOp_as_blocks D hD q F hF]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q) _ hp
    (coreSimpleCell_sub D q) (coreSimpleCell_finite D hD q hq)]
  let g:=fun a:Γ×Γ→₀ℂ=>ENNReal.ofReal ((finitelySupportedSchattenPNorm p a)^p)
  change _=∫⁻x:D,g (q x) ∂orbitDomainMeasure D
  rw [←show ((q.map g:SimpleFunc D ℝ≥0∞):D→ℝ≥0∞)=fun x=>g (q x) from rfl,
    ]
  rw [SimpleFunc.lintegral_eq_lintegral (q.map g) (orbitDomainMeasure D), SimpleFunc.map_lintegral]
  rw [←Finset.sum_attach q.range (fun a=>g a*orbitDomainMeasure D (q ⁻¹' {a}))]
  apply Finset.sum_congr rfl
  intro a ha
  change volume (coreSimpleCell D q a)*ENNReal.ofReal ((finiteSchatten p (matrixOnLabels a.val F))^p)=
    g a.val * orbitDomainMeasure D (q ⁻¹' {a.val})
  have he:finiteSchatten p (matrixOnLabels a.val F)=finitelySupportedSchattenPNorm p a.val:=by
    exact (finitelySupportedSchattenPNorm_on_labels hp a.val F (hF a)).symm
  rw [he]
  by_cases hz:a.val=0
  · have hzero:finitelySupportedSchattenPNorm p (0:Γ×Γ→₀ℂ)=0:=(finitelySupportedSchattenPNorm_definite hp _).mpr rfl
    simp [coreSimpleCell,hz,g,hzero,Real.zero_rpow hp.ne']
  · rw [coreSimpleCell_measure D hD q a hz,mul_comm]

/-- The simple-field operator really belongs to the bounded finite
trace-Lp core; all finite cells and their exact matrix moments are used. -/
lemma coreSimpleOp_moment_finite (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞)
    {p:ℝ}(hp:0<p):actualTraceMoment D hD p (coreSimpleOp D hD q)≠∞:=by
  let F:=coreFieldLabels D q
  rw [coreSimpleOp_as_blocks D hD q F (coreFieldLabels_mem D q)]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q) _ hp
    (coreSimpleCell_sub D q) (coreSimpleCell_finite D hD q hq)]
  exact (ENNReal.sum_lt_top.mpr (fun a _=>ENNReal.mul_lt_top (coreSimpleCell_finite D hD q hq a) ENNReal.ofReal_lt_top)).ne

section Bochner
variable (p:ℝ)[Fact (1≤p)]

def coreValueCompletion (a:Γ×Γ→₀ℂ):ActualSchattenCompletion Γ p:=
  @UniformSpace.Completion.coe' (ActualSchattenCore Γ p) _ a
lemma coreValueCompletion_norm (a:Γ×Γ→₀ℂ):‖coreValueCompletion p a‖=finitelySupportedSchattenPNorm p a:=
  by unfold coreValueCompletion; exact @UniformSpace.Completion.norm_coe (ActualSchattenCore Γ p) _ a
lemma coreValueCompletion_zero :coreValueCompletion (Γ:=Γ) p 0=0:=by
  unfold coreValueCompletion
  exact UniformSpace.Completion.coe_zero (α:=ActualSchattenCore Γ p)
lemma coreValueCompletion_add (a b:Γ×Γ→₀ℂ):coreValueCompletion p (a+b)=coreValueCompletion p a+coreValueCompletion p b:=by
  unfold coreValueCompletion
  exact @UniformSpace.Completion.coe_add (ActualSchattenCore Γ p) _ _ _ a b
lemma coreValueCompletion_smul (c:ℂ)(a:Γ×Γ→₀ℂ):coreValueCompletion p (c•a)=c•coreValueCompletion p a:=by
  unfold coreValueCompletion
  exact @UniformSpace.Completion.coe_smul ℂ (ActualSchattenCore Γ p) _ _ _ c a

def coreSimpleValue (q:CoreSimpleFn (Γ:=Γ) D):SimpleFunc D (ActualSchattenCompletion Γ p):=
  q.map (coreValueCompletion p)

lemma coreSimpleValue_memLp (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    MemLp (coreSimpleValue D p q) (schattenLpExponent p) (orbitDomainMeasure D):=by
  apply SimpleFunc.memLp_of_finite_measure_preimage
  intro y hy
  apply (measure_mono _).trans_lt hq
  intro x hx
  change q x≠0
  intro hzero
  change coreValueCompletion p (q x)=y at hx
  rw [hzero,coreValueCompletion_zero] at hx
  exact hy hx.symm

def coreSimpleBochner (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (coreSimpleValue_memLp D p q hq).toLp (coreSimpleValue D p q)

/-- Exact norm agreement with the genuine Bochner Lp of Schatten class
fields on the full finite-valued common simple core. -/
theorem coreSimpleBochner_norm_eq (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    ‖coreSimpleBochner D p q hq‖=actualTracePNorm D hD p (coreSimpleOp D hD q):=by
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  unfold coreSimpleBochner actualTracePNorm
  rw [Lp.norm_toLp]
  unfold schattenLpExponent
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    ←ENNReal.toReal_rpow,coreSimpleOp_moment_eq D hD q hq hp]
  congr 1
  apply congrArg (fun u:ℝ≥0∞=>u.toReal)
  apply lintegral_congr
  intro x
  change ‖coreValueCompletion p (q x)‖ₑ ^ p=ENNReal.ofReal ((finitelySupportedSchattenPNorm p (q x))^p)
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,coreValueCompletion_norm]

end Bochner
end
end R407
