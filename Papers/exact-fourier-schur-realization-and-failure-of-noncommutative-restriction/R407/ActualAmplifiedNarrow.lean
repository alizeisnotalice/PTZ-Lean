import R407.ActualAmplifiedAverage
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

def ampNarrow (r:ℝ)(hr:0<r):AmpPhysicalHaar ρ K→L[ℂ]AmpPhysicalHaar ρ K where
  toLinearMap:={
    toFun:=fun f i j=>haarNarrow ρ r hr (f i j)
    map_add':=by intro f g;funext i j;change _=haarNarrow ρ r hr (f i j)+haarNarrow ρ r hr (g i j);exact map_add _ _ _
    map_smul':=by intro c f;funext i j;change haarNarrow ρ r hr (c•f i j)=c•haarNarrow ρ r hr (f i j);exact (haarNarrow ρ r hr).map_smul c (f i j)}
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (haarNarrow ρ r hr).continuous.comp ((continuous_apply j).comp (continuous_apply i))
lemma ampNarrow_norm_bound (r:ℝ)(hr:0<r)(f:AmpPhysicalHaar ρ K):
    ‖ampNarrow ρ r hr f‖ ≤(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by
  have hpos:0≤(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by positivity
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro j
  change ‖haarNarrow ρ r hr (f i j)‖≤_
  rw [haarNarrow_norm]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (by positivity)

theorem ampPhysicalMul_narrow (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:AmpPhysicalHaar ρ K):
    ampPhysicalMul ρ M hM hC (ampNarrow ρ r hr f)=
      ampNarrow ρ r hr (ampPhysicalMul ρ (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  funext i j
  exact haarGeneralMul_narrow ρ r hr M hM hC (f i j)

theorem ampPhysicalMul_rescaled_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)(r:ℕ→ℝ)(hr:Tendsto r atTop (𝓝 0))(f:AmpPhysicalHaar ρ K):
    Tendsto (fun n=>ampPhysicalMul ρ (rescaledSymbol (r n) M) (hM.comp (scaleProduct_measurable (r n))) (fun z=>hC _) f)
      atTop (𝓝 (ampPhysicalMul ρ (fun z=>M (0,z.2)) ((measurable_of_countable (fun g=>M (0,g))).comp measurable_snd)
          (fun z=>hC (0,z.2)) f)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact haarGeneralMul_rescaled_limit ρ M hM hMc hC0 hC r hr (f i j)

variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset (Γ×K))
/-- Matrix amplification indicator test narrows entry by entry in the
genuine Haar space. The sparse labels stay unchanged. -/
theorem ampNarrow_indicator (r:ℝ)(hr:0<r)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(A:Matrix F F ℂ):
    ampNarrow ρ r hr (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A))=
      ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A):=by
  funext i j
  let q:=ampSimpleSlice D i j (indicatorMatrixCore D hD E hE hEf F A)
  let q':=ampSimpleSlice D i j (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A)
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  change haarNarrow ρ r hr f=actualHaarCoreVector ρ D hD e he hdis q'
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have h1:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D)) (haarNarrow_field_ae ρ r hr f t s)
  have h2:=(scaleRestrict_QMP D hD hr hHom).ae (actualHaarCoreVector_spec ρ D hD e he hdis q t s)
  filter_upwards [h1,h2,actualHaarCoreVector_spec ρ D hD e he hdis q' t s,ae_restrict_mem hD] with x hx1 hx2 hx3 hx
  change actualHaarField ρ (haarNarrow ρ r hr f) x t s=actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q') x t s
  rw [hx1,hx2,hx3]
  have hxr:r•x∈D:=(hHom r hr x).mpr hx
  unfold coreRawField
  rw [dif_pos hxr,dif_pos hx]
  unfold q q'
  rw [ampSimpleSlice_apply,ampSimpleSlice_apply,indicatorMatrixCore_apply,indicatorMatrixCore_apply,narrowCell_mem hr E x]

variable (p:ℝ)[Fact (1≤p)]
theorem ampHaarAverage_indicatorMatrix (hE0:volume (D∩E)≠0)(A:Matrix F F ℂ):
    ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F
      (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A))=matrixToSchattenL p F A:=by
  change matrixToSchattenL p F (ampHaarAverageMatrix D hD ρ hDX hU hdis E hE hEf F
    (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A)))=_
  congr 1
  ext i j
  unfold ampHaarAverageMatrix
  change ((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf i.val.1 j.val.1⁻¹,
    actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis
      (ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)))⟫_ℂ=A i j
  rw [coreSimple_Haar_cell_inner D hD ρ hDX hU hdis e he]
  have hInt:(∫x in ((↑):D→RealMat d)⁻¹' E,(ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)).val x (i.val.1,j.val.1)∂orbitDomainMeasure D)=
      ∫x in ((↑):D→RealMat d)⁻¹' E,A i j ∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    have hx':x.val∈E:=hx
    change (ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)).val x (i.val.1,j.val.1)=A i j
    rw [ampSimpleSlice_apply,indicatorMatrixCore_apply,if_pos hx']
    exact matrixToCore_on F A i j
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  have hz:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hc:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hz.ne'
  rw [RCLike.real_smul_eq_coe_mul,←mul_assoc]
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*A i j=A i j
  rw [inv_mul_cancel₀ hc,one_mul]

end
end R407
