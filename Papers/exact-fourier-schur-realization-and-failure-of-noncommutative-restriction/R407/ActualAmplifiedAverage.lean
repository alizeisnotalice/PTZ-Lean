import R407.ActualAmplifiedHaarCore
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 5500000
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
variable (p:ℝ)[Fact (1≤p)]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset (Γ×K))

def ampHaarAverageMatrix (f:AmpPhysicalHaar ρ K):Matrix F F ℂ:=
  fun i j=>((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf i.val.1 j.val.1⁻¹,
    actualOrbitHilbertEquiv ρ D hD hDX hU hdis (f i.val.2 j.val.2)⟫_ℂ

def ampHaarAverageMatrixL :AmpPhysicalHaar ρ K→L[ℂ]Matrix F F ℂ where
  toLinearMap:={
    toFun:=ampHaarAverageMatrix D hD ρ hDX hU hdis E hE hEf F
    map_add':=by intro f g;ext i j;simp [ampHaarAverageMatrix,inner_add_right,mul_add]
    map_smul':=by intro c f;ext i j;simp [ampHaarAverageMatrix,inner_smul_right,mul_assoc,mul_left_comm] }
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_const.mul (continuous_const.inner ((actualOrbitHilbertEquiv ρ D hD hDX hU hdis).continuous.comp
      ((continuous_apply j.val.2).comp (continuous_apply i.val.2))))

def ampHaarAverageL :AmpPhysicalHaar ρ K→L[ℂ]ActualSchattenCompletion (Γ×K) p:=
  (matrixToSchattenL p F).comp (ampHaarAverageMatrixL D hD ρ hDX hU hdis E hE hEf F)

/-- Genuine trace average for the matrix-valued simple input recovers
the corresponding averaged physical Haar coefficients of the actual
matrix entry, with no free-action assumption on the matrix labels. -/
lemma ampHaarAverage_on_simple (hE0:volume (D∩E)≠0)(q:FiniteCoreSimple (Γ:=Γ×K) D):
    ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F (ampHaarCoreMap D hD ρ hdis e he q)=
      localTraceAverageL D hD p E hE hEf F hE0 ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p):=by
  rw [localTraceAverageL_on_core]
  change matrixToSchattenL p F (ampHaarAverageMatrix D hD ρ hDX hU hdis E hE hEf F (ampHaarCoreMap D hD ρ hdis e he q))=
    matrixToSchattenL p F (localTraceAverageMatrix D hD p E hE hEf F (coreSimpleTraceMap D hD p q))
  congr 1
  ext i j
  let T:=coreSimpleOp D hD q.val
  change ((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf i.val.1 j.val.1⁻¹,
     actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i.val.2 j.val.2 q))⟫_ℂ=
     ⟪normalizedOrbitLocalBasis D hD E hE hEf i.val,T (normalizedOrbitLocalBasis D hD E hE hEf j.val)⟫_ℂ
  unfold normalizedOrbitLocalBasis
  rw [ContinuousLinearMap.map_smul,inner_smul_left,inner_smul_right,coreSimple_row_inner,coreSimple_Haar_cell_inner]
  have hInt:(∫ x in ((↑):D→RealMat d)⁻¹' E,(ampSimpleSlice D i.val.2 j.val.2 q).val x (i.val.1,j.val.1) ∂orbitDomainMeasure D)=
    ∫x in ((↑):D→RealMat d)⁻¹' E,q.val x (i.val,j.val)∂orbitDomainMeasure D:=by rfl
  rw [hInt]
  let a:=Real.sqrt (volume (D∩E)).toReal
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have ha:0<a:=Real.sqrt_pos.mpr hv
  have ha2:a^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv.le
  change ((volume (D∩E)).toReal:ℂ)⁻¹*_= (starRingEnd ℂ ((a:ℂ)⁻¹))*((a:ℂ)⁻¹*_)
  rw [show starRingEnd ℂ ((a:ℂ)⁻¹)=((a:ℂ)⁻¹) by simp [Complex.star_def],←mul_assoc]
  have hC:(a:ℂ)⁻¹*(a:ℂ)⁻¹=((volume (D∩E)).toReal:ℂ)⁻¹:=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←ha2,pow_two,mul_inv]
  rw [hC]

omit [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ] [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K] in
private theorem amp_continuous_pair_agreement {U X Y Z:Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (P:U→ₗ[ℂ](X×Y)) (L:X→Z) (A:Y→Z) (hL:Continuous L) (hA:Continuous A)
    (h:∀q,L (P q).1=A (P q).2) {x:X}{y:Y}
    (hxy:(x,y)∈closure (↑(LinearMap.range P):Set (X×Y))):L x=A y:=by
  have hc:IsClosed {z:X×Y|L z.1=A z.2}:=
    isClosed_eq (hL.comp continuous_fst) (hA.comp continuous_snd)
  have hs:(↑(LinearMap.range P):Set (X×Y))⊆{z|L z.1=A z.2}:=by
    rintro _ ⟨q,rfl⟩
    exact h q
  exact closure_minimal hs hc hxy

theorem ampCommonGraph_localAverage (hE0:volume (D∩E)≠0)(f:AmpPhysicalHaar ρ K)(T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hp:(f,T)∈ampActualCommonGraph D hD ρ hdis e he p):
    ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F f=localTraceAverageL D hD p E hE hEf F hE0 T:=by
  let P:=ampActualHaarTracePair (K:=K) D hD ρ hdis e he p
  let L:=ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F
  let A:=localTraceAverageL D hD p E hE hEf F hE0
  have hq (q:FiniteCoreSimple (Γ:=Γ×K) D):L (P q).1=A (P q).2:=
    ampHaarAverage_on_simple D hD ρ hDX hU hdis e he p E hE hEf F hE0 q
  exact amp_continuous_pair_agreement P L A L.continuous A.continuous hq hp

/-- Uniform actual matrix amplification Hilbert receiver bound (the
sup of finitely many Haar entry norms suffices). -/
theorem ampHaarAverageL_bound (hE0:volume (D∩E)≠0)(f:AmpPhysicalHaar ρ K):
    ‖ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F f‖≤
      ‖matrixToSchattenL p F‖*(Real.sqrt (volume (D∩E)).toReal)⁻¹*‖f‖:=by
  let v:=Real.sqrt (volume (D∩E)).toReal
  have hvol:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<v:=Real.sqrt_pos.mpr hvol
  have hv2:v^2=(volume (D∩E)).toReal:=Real.sq_sqrt hvol.le
  let A:=ampHaarAverageMatrix D hD ρ hDX hU hdis E hE hEf F f
  have hEntry (i j:F):‖A i j‖≤v⁻¹*‖f‖:=by
    unfold A ampHaarAverageMatrix
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hvol.le]
    have h:=norm_inner_le_norm (𝕜:=ℂ) (orbitCellBasis D hD E hE hEf i.val.1 j.val.1⁻¹)
      (actualOrbitHilbertEquiv ρ D hD hDX hU hdis (f i.val.2 j.val.2))
    rw [orbitCellBasis_norm D hD E hE hEf,LinearIsometryEquiv.norm_map] at h
    have hf:‖f i.val.2 j.val.2‖≤‖f‖:=(norm_le_pi_norm (f i.val.2) j.val.2).trans (norm_le_pi_norm f i.val.2)
    have h':=mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hf hv.le)) (inv_nonneg.mpr hvol.le)
    calc
      _≤(volume (D∩E)).toReal⁻¹*(v*‖f‖):=h'
      _=v⁻¹*‖f‖:=by rw [←hv2];field_simp;ring
  have hA:‖A‖≤v⁻¹*‖f‖:=(Matrix.norm_le_iff (mul_nonneg (inv_nonneg.mpr hv.le) (norm_nonneg f))).mpr hEntry
  change ‖matrixToSchattenL p F A‖≤_
  exact ((matrixToSchattenL p F).le_opNorm A).trans ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by rw [mul_assoc]))

end
end R407
