import R407.ActualHermitianCompression
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma orbitLocalBasis_pairing (t s:Γ):
    ⟪orbitLocalBasis D hD E hE hEf t,orbitLocalBasis D hD E hE hEf s⟫_ℂ=
      if t=s then ((volume (D∩E)).toReal:ℂ) else 0 := by
  rw [L2.inner_def]
  let a:=orbitLocalBasis D hD E hE hEf t
  let b:=orbitLocalBasis D hD E hE hEf s
  by_cases h:t=s
  · subst s
    rw [if_pos rfl]
    have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D)
      (f:=fun q=>⟪orbitLocalBasis D hD E hE hEf t q,orbitLocalBasis D hD E hE hEf t q⟫_ℂ)
      (g:=(localizedBasisSet D E t).indicator (fun _=>(1:ℂ))) (by
        filter_upwards [orbitLocalBasis_ae D hD E hE hEf t] with q hq
        rw [hq]
        by_cases hh:q∈localizedBasisSet D E t <;> simp [hh,RCLike.inner_apply])
    rw [he,integral_indicator (localizedBasisSet_measurable D hE t),integral_const,Measure.real,
      Measure.restrict_apply_univ,localizedBasisSet_measure D hD]
    simp
  · rw [if_neg h]
    have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D)
      (f:=fun q=>⟪a q,b q⟫_ℂ) (g:=fun _=>0) (by
        filter_upwards [orbitLocalBasis_ae D hD E hE hEf t,orbitLocalBasis_ae D hD E hE hEf s] with q hq hq'
        change a q=_ at hq
        change b q=_ at hq'
        rw [hq,hq']
        by_cases ht:q∈localizedBasisSet D E t
        · have hs:q∉localizedBasisSet D E s:=by
            intro hs
            exact h (ht.1.2.symm.trans hs.1.2)
          simp [ht,hs]
        · simp [ht])
    simpa using he

def normalizedOrbitLocalBasis (t:Γ) : orbitHilbert (Γ:=Γ) D :=
  ((Real.sqrt (volume (D∩E)).toReal)⁻¹:ℂ) • orbitLocalBasis D hD E hE hEf t

lemma normalizedOrbitLocalBasis_pairing (hE0:volume (D∩E)≠0) (t s:Γ):
    ⟪normalizedOrbitLocalBasis D hD E hE hEf t,normalizedOrbitLocalBasis D hD E hE hEf s⟫_ℂ=
      if t=s then 1 else 0 := by
  unfold normalizedOrbitLocalBasis
  rw [inner_smul_left,inner_smul_right,orbitLocalBasis_pairing]
  have hf:(volume (D∩E):ℝ≥0∞)≠∞:=((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 hf
  have hq:0<Real.sqrt (volume (D∩E)).toReal:=Real.sqrt_pos.mpr hv
  have hq2:Real.sqrt (volume (D∩E)).toReal ^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv.le
  by_cases h:t=s
  · rw [if_pos h,if_pos h]
    change ((star ((↑(Real.sqrt (volume (D∩E)).toReal):ℂ)⁻¹))*
      ((↑(Real.sqrt (volume (D∩E)).toReal):ℂ)⁻¹*(↑(volume (D∩E)).toReal:ℂ)))=1
    rw [show star (((Real.sqrt (volume (D∩E)).toReal:ℂ))⁻¹)=((Real.sqrt (volume (D∩E)).toReal:ℂ))⁻¹ by simp [Complex.star_def]]
    simp only [←Complex.ofReal_inv,←Complex.ofReal_mul]
    congr 1
    field_simp
  · simp [h]

lemma normalizedOrbitLocalBasis_orthonormal {I:Type*}(ι:I↪Γ)
    (hE0:volume (D∩E)≠0) :
    Orthonormal ℂ (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [normalizedOrbitLocalBasis_pairing D hD E hE hEf hE0]
  simp only [ι.injective.eq_iff]

def localAverageCompression {I:Type*} (ι:I↪Γ) (T:OrbitOp (Γ:=Γ) D):Matrix I I ℂ :=
  matrixCompression (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) T

lemma normalized_local_quad (T:OrbitOp (Γ:=Γ) D) (hE0:volume (D∩E)≠0) (t:Γ):
    (volume (D∩E)).toReal*Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf t,
      T (normalizedOrbitLocalBasis D hD E hE hEf t)⟫_ℂ=
      Complex.re ⟪orbitLocalBasis D hD E hE hEf t,T (orbitLocalBasis D hD E hE hEf t)⟫_ℂ := by
  let v:=orbitLocalBasis D hD E hE hEf t
  let a:=Real.sqrt (volume (D∩E)).toReal
  have hf:(volume (D∩E):ℝ≥0∞)≠∞:=((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 hf
  have ha:0<a:=Real.sqrt_pos.mpr hv
  have ha2:a^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv.le
  change (volume (D∩E)).toReal*Complex.re ⟪((a:ℂ)⁻¹)•v,T (((a:ℂ)⁻¹)•v)⟫_ℂ=_
  rw [map_smul,inner_smul_left,inner_smul_right]
  change (volume (D∩E)).toReal*Complex.re ((star ((↑a:ℂ)⁻¹))*((↑a:ℂ)⁻¹*⟪v,T v⟫_ℂ))=_
  rw [show star ((a:ℂ)⁻¹)=(a:ℂ)⁻¹ by simp [Complex.star_def]]
  simp only [←Complex.ofReal_inv,Complex.re_ofReal_mul]
  rw [←ha2]
  change _=Complex.re ⟪v,T v⟫_ℂ
  field_simp
  ring

/-- Actual local finite matrix average p-moment budget for any selfadjoint
operator, in terms of the genuine global Plancherel trace expression. -/
theorem actual_local_hermitian_compression_trace_budget {I:Type*}[Fintype I]
    (ι:I↪Γ) (T:OrbitOp (Γ:=Γ) D)(hT:IsSelfAdjoint T) {p:ℝ}(hp:1≤p)
    (hE0:volume (D∩E)≠0):
    ENNReal.ofReal ((volume (D∩E)).toReal *
      ∑i:I,|(matrixCompression_hermitian (fun i=>normalizedOrbitLocalBasis D hD E hE hEf (ι i)) T hT).eigenvalues i|^p)
      ≤localizedTraceWeight D hD (cfc (fun t:ℝ=>|t|^p) T) := by
  let A:=cfc (fun t:ℝ=>|t|^p) T
  have hh:=actual_hermitian_compression_budget _ (normalizedOrbitLocalBasis_orthonormal D hD E hE hEf ι hE0) T hT hp
  change _≤∑i:I,Complex.re ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),A (normalizedOrbitLocalBasis D hD E hE hEf (ι i))⟫_ℂ at hh
  have hA:0≤A:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (abs_nonneg _) _)
  let S:localizedE d:=⟨E,hE,hEf⟩
  apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg))
  rw [Finset.mul_sum]
  simp_rw [normalized_local_quad D hD E hE hEf A hE0]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_positive_quad A hA _)]
  let f:Γ→ℝ≥0∞:=fun t=>ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E hE hEf t,A (orbitLocalBasis D hD E hE hEf t)⟫_ℂ)
  change (∑i:I,f (ι i))≤_
  rw [←Finset.sum_map Finset.univ ι f]
  change localTraceSum D hD A S (Finset.univ.map ι)≤_
  exact (le_iSup (localTraceSum D hD A S) _).trans (le_iSup (fun S=>⨆F,localTraceSum D hD A S F) S)

end
end R407
