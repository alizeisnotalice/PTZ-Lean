import R407.ActualHaarSimpleEnergy
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (D:Set (RealMat d))(hD:MeasurableSet D)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma fiberFamily_add_actual (a b:ProductL2 (I:=Γ) (volume:Measure (RealMat d))):
    fiberFamily volume (a+b)=fiberFamily volume a+fiberFamily volume b:=by
  apply (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).injective
  rw [assemble_fiberFamily,map_add,assemble_fiberFamily,assemble_fiberFamily]
lemma fiberFamily_smul_actual (c:ℂ)(a:ProductL2 (I:=Γ) (volume:Measure (RealMat d))):
    fiberFamily volume (c•a)=c•fiberFamily volume a:=by
  apply (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).injective
  rw [assemble_fiberFamily,map_smul,assemble_fiberFamily]
lemma partialCoefficients_add_actual (a b:ProductL2 (I:=Γ) (volume:Measure (RealMat d)))(g:Γ):
    partialCoefficients d (a+b) g=partialCoefficients d a g+partialCoefficients d b g:=by
  have h:=congrArg (fun f:FiberFamily (I:=Γ) (volume:Measure (RealMat d))=>f g) (fiberFamily_add_actual a b)
  change fiberLp volume (a+b) g=fiberLp volume a g+fiberLp volume b g at h
  unfold partialCoefficients
  rw [h,LinearIsometryEquiv.map_add]
lemma partialCoefficients_smul_actual (c:ℂ)(a:ProductL2 (I:=Γ) (volume:Measure (RealMat d)))(g:Γ):
    partialCoefficients d (c•a) g=c•partialCoefficients d a g:=by
  have h:=congrArg (fun f:FiberFamily (I:=Γ) (volume:Measure (RealMat d))=>f g) (fiberFamily_smul_actual c a)
  change fiberLp volume (c•a) g=c•fiberLp volume a g at h
  unfold partialCoefficients
  rw [h,LinearIsometryEquiv.map_smul]

lemma actualHaarField_add (f g:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (f+g) x t s)=ᵐ[volume] fun x=>actualHaarField ρ f x t s+actualHaarField ρ g x t s:=by
  let γ:=t*s⁻¹
  have h:=Lp.coeFn_add (partialCoefficients d (actualHaarToProduct ρ f) γ) (partialCoefficients d (actualHaarToProduct ρ g) γ)
  rw [←partialCoefficients_add_actual,←LinearIsometryEquiv.map_add] at h
  exact (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae h
lemma actualHaarField_smul (c:ℂ)(f:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (c•f) x t s)=ᵐ[volume] fun x=>c*actualHaarField ρ f x t s:=by
  let γ:=t*s⁻¹
  have h:=Lp.coeFn_smul c (partialCoefficients d (actualHaarToProduct ρ f) γ)
  rw [←partialCoefficients_smul_actual,←LinearIsometryEquiv.map_smul] at h
  exact (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae h

include hD e he hdis in
/-- Genuine Haar L² inverse of every finite simple matrix field. -/
theorem actualHaarCoreVector_exists (q:FiniteCoreSimple (Γ:=Γ) D):
    ∃ f:HaarHilbert (actualHaar ρ),∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]
      (fun x=>coreRawField D q.val x t s):=by
  apply actual_coefficient_recovery ρ hD e he hdis (coreRawField D q.val) (coreRawField_measurable D hD q.val)
  rw [coreRawField_energy D hD q]
  exact lt_top_iff_ne_top.mpr (coreSimpleOp_moment_finite D hD q.val q.property (by norm_num:0<(2:ℝ)))

def actualHaarCoreVector (q:FiniteCoreSimple (Γ:=Γ) D):HaarHilbert (actualHaar ρ):=
  Classical.choose (actualHaarCoreVector_exists ρ D hD e he hdis q)
lemma actualHaarCoreVector_spec (q:FiniteCoreSimple (Γ:=Γ) D)(t s:Γ):
    (fun x=>actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q) x t s)=ᵐ[volume.restrict D]
      (fun x=>coreRawField D q.val x t s):=Classical.choose_spec (actualHaarCoreVector_exists ρ D hD e he hdis q) t s

lemma actualHaarCoreVector_norm (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖actualHaarCoreVector ρ D hD e he hdis q‖=actualTracePNorm D hD 2 (coreSimpleOp D hD q.val):=by
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  have hpl:=actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f)
  rw [LinearIsometryEquiv.norm_map] at hpl
  have heq:(∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualHaarField ρ f x t s‖ₑ^2 ∂volume)=
      ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖coreRawField D q.val x t s‖ₑ^2 ∂volume:=by
    apply lintegral_congr_ae
    have hx:∀ᵐ x∂volume.restrict D,∀t s:Γ,actualHaarField ρ f x t s=coreRawField D q.val x t s:=
      ae_all_iff.mpr (fun t=>ae_all_iff.mpr (actualHaarCoreVector_spec ρ D hD e he hdis q t))
    filter_upwards [hx] with x hx
    simp_rw [hx]
  change (∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualHaarField ρ f x t s‖ₑ^2 ∂volume)=ENNReal.ofReal (‖f‖^2) at hpl
  rw [heq,coreRawField_energy D hD q] at hpl
  unfold actualTracePNorm
  rw [hpl,ENNReal.toReal_ofReal (sq_nonneg _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num [Real.rpow_one]
  rfl

lemma actualHaarCoreVector_add (q r:FiniteCoreSimple (Γ:=Γ) D):
    actualHaarCoreVector ρ D hD e he hdis (q+r)=actualHaarCoreVector ρ D hD e he hdis q+actualHaarCoreVector ρ D hD e he hdis r:=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have ha:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actualHaarField_add ρ (actualHaarCoreVector ρ D hD e he hdis q) (actualHaarCoreVector ρ D hD e he hdis r) t s)
  filter_upwards [ha,actualHaarCoreVector_spec ρ D hD e he hdis (q+r) t s,
    actualHaarCoreVector_spec ρ D hD e he hdis q t s,actualHaarCoreVector_spec ρ D hD e he hdis r t s,
    ae_restrict_mem hD] with x h1 h2 h3 h4 hx
  rw [h2,h1,h3,h4]
  simp [coreRawField,hx]

lemma actualHaarCoreVector_smul (c:ℂ)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualHaarCoreVector ρ D hD e he hdis (c•q)=c•actualHaarCoreVector ρ D hD e he hdis q:=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have ha:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actualHaarField_smul ρ c (actualHaarCoreVector ρ D hD e he hdis q) t s)
  filter_upwards [ha,actualHaarCoreVector_spec ρ D hD e he hdis (c•q) t s,
    actualHaarCoreVector_spec ρ D hD e he hdis q t s,ae_restrict_mem hD] with x h1 h2 h3 hx
  rw [h2,h1,h3]
  simp [coreRawField,hx]

def actualHaarCoreMap :FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]HaarHilbert (actualHaar ρ) where
  toFun:=actualHaarCoreVector ρ D hD e he hdis
  map_add':=actualHaarCoreVector_add ρ D hD e he hdis
  map_smul':=actualHaarCoreVector_smul ρ D hD e he hdis

/-- Physical multiplication by the constant-in-vector symbol equals
actual sparse Schur multiplication on the complete common simple core. -/
theorem actualHaarCoreMap_schur (m:Γ→ℂ){C:ℝ}(hm:∀g,‖m g‖≤C)(q:FiniteCoreSimple (Γ:=Γ) D):
    haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis q)=actualHaarCoreMap ρ D hD e he hdis (sparseSchurSimple D m q):=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have h:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actual_L2_Schur_intertwine ρ m hm (actualHaarCoreVector ρ D hD e he hdis q) t s)
  filter_upwards [h,actualHaarCoreVector_spec ρ D hD e he hdis q t s,
    actualHaarCoreVector_spec ρ D hD e he hdis (sparseSchurSimple D m q) t s,ae_restrict_mem hD] with x h1 h2 h3 hx
  change actualHaarField ρ (haarLabelMul ρ m hm (actualHaarCoreVector ρ D hD e he hdis q)) x t s=
    actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis (sparseSchurSimple D m q)) x t s
  change actualHaarField ρ _ x t s=m (t*s⁻¹)*actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q) x t s at h1
  rw [h1,h2,h3]
  simp [coreRawField,hx,sparseSchurSimple]

end
end R407
