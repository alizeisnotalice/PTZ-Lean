import R407.ActualCornerWitness
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def localizedBasisSet (S:Set (RealMat d)) (t:Γ) : Set ((D×Γ)×Γ) :=
  ((((↑):D→RealMat d)⁻¹' S) ×ˢ {t}) ×ˢ {1}

lemma localizedBasisSet_measurable {S:Set (RealMat d)} (hS:MeasurableSet S) (t:Γ) :
    MeasurableSet (localizedBasisSet D S t) :=
  ((measurable_subtype_coe hS).prod (measurableSet_singleton t)).prod (measurableSet_singleton 1)

include hD in
lemma localizedBasisSet_measure (S:Set (RealMat d)) (t:Γ) :
    orbitProductMeasure (Γ:=Γ) D (localizedBasisSet D S t)=volume (D∩S) := by
  unfold orbitProductMeasure localizedBasisSet
  rw [Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,Measure.count_singleton,mul_one,mul_one]
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  · intro hx
    exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩

def orbitLocalBasis (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) :
    orbitHilbert (Γ:=Γ) D :=
  indicatorConstLp 2 (localizedBasisSet_measurable D hS t)
    (by rw [localizedBasisSet_measure D hD S t];exact (measure_mono inter_subset_right).trans_lt hSf |>.ne) 1

lemma orbitLocalBasis_ae (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) :
    (orbitLocalBasis D hD S hS hSf t:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (fun _=>1) :=
  indicatorConstLp_coeFn

def localizedE (d:ℕ) := {S:Set (RealMat d)//MeasurableSet S ∧ (volume:Measure (RealMat d)) S<∞}

/-- Actual positive localized trace expression on the orbit representation.
This uses genuine Hilbert scalar products of the diagonal local basis
vectors and not a postulated field trace. Full normal/tracial extension is
a separate remaining theorem. -/
def localizedTraceWeight (Y:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) : ℝ≥0∞ :=
  ⨆ (S:localizedE d) (F:Finset Γ),
    ∑ t∈F, ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)

lemma corner_localized_inner (E S:Set (RealMat d)) (hE:MeasurableSet E) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t₀ t:Γ) :
    ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S hS hSf t,
      orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S hS hSf t)⟫_ℂ) =
      if t=t₀ then volume (D∩(E∩S)) else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf t
  let Y:=orbitCornerProj D hD E hE t₀
  have h1:=orbitLocalBasis_ae D hD S hS hSf t
  have h2:=orbitCornerProj_ae D hD E hE t₀ f
  rw [L2.inner_def]
  change ENNReal.ofReal (Complex.re (∫p:((D×Γ)×Γ),⟪f p,Y f p⟫_ℂ ∂orbitProductMeasure (Γ:=Γ) D)) = _
  have heq : (∫p:((D×Γ)×Γ),⟪f p,Y f p⟫_ℂ ∂orbitProductMeasure (Γ:=Γ) D) =
      if t=t₀ then ((orbitProductMeasure (Γ:=Γ) D (localizedBasisSet D (E∩S) t)).toReal:ℂ) else 0 := by
    by_cases ht:t=t₀
    · subst t₀
      rw [if_pos rfl]
      have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D) (f:=fun p=>⟪f p,Y f p⟫_ℂ)
        (g:=(localizedBasisSet D (E∩S) t).indicator (fun _=>(1:ℂ))) (by
          filter_upwards [h1,h2] with p hp1 hp2
          change Y f p=if p.1.2=t∧p.1.1.val∈E then f p else 0 at hp2
          change f p=(localizedBasisSet D S t).indicator (fun _=>1) p at hp1
          rw [RCLike.inner_apply,hp2,hp1]
          by_cases hs:p.1.1.val∈S <;> by_cases hE':p.1.1.val∈E <;>
            by_cases ht':p.1.2=t <;> by_cases hr:p.2=1 <;>
            simp [localizedBasisSet,hs,hE',ht',hr])
      rw [he,integral_indicator (localizedBasisSet_measurable D (hE.inter hS) t),
        integral_const,Measure.real,Measure.restrict_apply_univ]
      simp
    · rw [if_neg ht]
      have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D) (f:=fun p=>⟪f p,Y f p⟫_ℂ)
        (g:=fun _=>0) (by
          filter_upwards [h1,h2] with p hp1 hp2
          change Y f p=if p.1.2=t₀∧p.1.1.val∈E then f p else 0 at hp2
          change f p=(localizedBasisSet D S t).indicator (fun _=>1) p at hp1
          rw [RCLike.inner_apply,hp2,hp1]
          by_cases hv:p.1.2=t
          · have hn:p.1.2≠t₀:=fun hh=>ht (hv.symm.trans hh)
            simp [hn]
          · simp [localizedBasisSet,hv])
      simpa using he
  rw [heq]
  by_cases ht:t=t₀
  · rw [if_pos ht,if_pos ht,Complex.ofReal_re,localizedBasisSet_measure D hD]
    exact ENNReal.ofReal_toReal ((measure_mono (show D∩(E∩S)⊆S from fun _ h=>h.2.2)).trans_lt hSf).ne
  · rw [if_neg ht,if_neg ht,Complex.zero_re,ENNReal.ofReal_zero]

theorem localizedTraceWeight_corner (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hED:E⊆D) (hEf:(volume:Measure (RealMat d)) E<∞) (t₀:Γ) :
    localizedTraceWeight D hD (orbitCornerProj D hD E hE t₀)=volume E := by
  apply le_antisymm
  · unfold localizedTraceWeight
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    simp_rw [corner_localized_inner]
    by_cases ht:t₀∈F
    · rw [Finset.sum_eq_single_of_mem t₀ ht]
      · simp only [if_pos rfl]
        exact measure_mono (fun _ h=>h.2.1)
      · intro b hb hne
        simp [hne]
    · rw [Finset.sum_eq_zero]
      · exact zero_le _
      · intro b hb
        have hne:b≠t₀:=fun h=>ht (h▸hb)
        simp [hne]
  · unfold localizedTraceWeight
    let S:localizedE d:=⟨E,hE,hEf⟩
    calc
      volume E = ∑t∈({t₀}:Finset Γ), ENNReal.ofReal (Complex.re ⟪
        orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
        orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ) := by
          simp only [Finset.sum_singleton,corner_localized_inner,if_pos rfl,if_true,S,inter_self,inter_eq_right.mpr hED]
      _ ≤ _ := by
        let J:localizedE d→Finset Γ→ℝ≥0∞:=fun S' F=>∑t∈F, ENNReal.ofReal (Complex.re ⟪
          orbitLocalBasis D hD S'.val S'.property.1 S'.property.2 t,
          orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S'.val S'.property.1 S'.property.2 t)⟫_ℂ)
        change J S {t₀}≤⨆S',⨆F,J S' F
        exact (le_iSup (J S) {t₀}).trans (le_iSup (fun S'=>⨆F,J S' F) S)

end
end R407
