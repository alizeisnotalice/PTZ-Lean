import R256.ActualPositivePullout

/-! Genuine finite sparse averaging (arbitrary deterministic-level
adapted masks with disjoint good subsets). W6 for p≥2 in bilinear form
with bounded nonnegative input pair, all constants explicit and no
dependence on the number of nodes or horizon. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

def actualSparseAveraging {ι : Type*} [Fintype ι] (μ : Measure Ω)
    (filt : Filtration ℕ ‹_›) (n : ι→ℕ) (A : ι→Set Ω) (f : Ω→ℝ) (x : Ω) : ℝ :=
  ∑ j : ι,(A j).indicator (μ[f|filt (n j)]) x

theorem actual_sparse_node_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A)
    (f g : Ω→ℝ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x in A,ENNReal.ofReal (μ[f|m] x*g x) ∂μ)=
      ∫⁻ x in A,ENNReal.ofReal (μ[f|m] x*μ[g|m] x) ∂μ := by
  let u := A.indicator (fun x=>max (μ[f|m] x) 0)
  have hum : Measurable[m] u := (stronglyMeasurable_condExp.measurable.max measurable_const).indicator hA
  have hu0 (x : Ω) : 0≤u x := by by_cases H : x∈A <;> simp [u,H]
  have H := actual_condExp_nonneg_pullout μ hm u g hum hu0 hgi hgn
  have hF := condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall hfn)
  rw [←lintegral_indicator (hm _ hA),←lintegral_indicator (hm _ hA)]
  have he (v : Ω→ℝ) : A.indicator (fun x=>ENNReal.ofReal (μ[f|m] x*v x))=ᵐ[μ]
      fun x=>ENNReal.ofReal (u x*v x) := by
    filter_upwards [hF] with x hx
    change 0≤μ[f|m] x at hx
    by_cases h : x∈A <;> simp [h,u,max_eq_left hx]
  rw [lintegral_congr_ae (he g),lintegral_congr_ae (he (μ[g|m]))]
  exact H.symm

theorem actual_sparse_weighted_family_pge2 {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ ‹_›)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hpow : Integrable (fun x=>(σ x:ℝ)^(2-p)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F G : Ω→ℝ) (hFm : Measurable F) (hGm : Measurable G)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (hFb : ∀ x,F x≤T) (hGb : ∀ x,G x≤T) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x*((w x:ℝ)*G x)) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      ((ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1)))*(∫⁻ x,ENNReal.ofReal (G x^(p/(p-1)))
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))))^(1/(p/(p-1)))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let g := fun x=>(w x:ℝ)*G x
  let L := fun j=>μ[f|filt (n j)]
  let R := fun j=>μ[g|filt (n j)]
  let P := fun j=>ν[F|filt (n j)]
  let B := fun j=>η[G|filt (n j)]
  let M := actualDoobMax ν filt F N
  let J := actualDoobMax η filt G N
  let Z := fun x=>ENNReal.ofReal (M x*J x*(σ x:ℝ)^(2-p))
  let C := (2:ℝ)^(p-1)*Q
  have hC : 0≤C := by dsimp [C]; positivity
  have hfi : Integrable f μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hw).mp hG
  have hf0 (x : Ω) : 0≤f x := mul_nonneg (σ x).coe_nonneg (hFn x)
  have hg0 (x : Ω) : 0≤g x := mul_nonneg (w x).coe_nonneg (hGn x)
  have hgm : Measurable g := hw.coe_nnreal_real.mul hGm
  have hL0 (j : ι) : ∀ᵐ x ∂μ,0≤L j x := condExp_nonneg (Eventually.of_forall hf0)
  have hR0 (j : ι) : ∀ᵐ x ∂μ,0≤R j x := condExp_nonneg (Eventually.of_forall hg0)
  have hLmeas (j:ι) : Measurable (L j) := (stronglyMeasurable_condExp.mono (filt.le (n j))).measurable
  have hnode (j:ι) :
      (∫⁻ x in A j,ENNReal.ofReal (L j x*g x) ∂μ)≤ENNReal.ofReal C*(∫⁻ x in E j,Z x ∂μ) := by
    rw [actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) f g hfi hgi hf0 hg0]
    have H := actual_sparse_weighted_node μ (filt.le (n j)) (A j) (E j) (hA j) (hE j) (hEA j)
      (hbudget j) σ w hσ hw hσp hwp hσi hwi hp hQ hT hpow (hAp (n j) (hn j))
      F G hF hG hFn hGn hFb hGb
    have hPB1 := actual_weighted_condExp_bdd μ (filt.le (n j)) σ hσ hσp F hF hFn hFb
    have hPB2 := actual_weighted_condExp_bdd μ (filt.le (n j)) w hw hwp G hG hGn hGb
    have hPBbd : ∀ᵐ x ∂μ,‖P j x*B j x‖≤T*T := by
      filter_upwards [hPB1,hPB2] with x h1 h2
      change 0≤P j x ∧ P j x≤T at h1
      change 0≤B j x ∧ B j x≤T at h2
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_mul h1.2 h2.2 h2.1 hT
    have hPBm : AEStronglyMeasurable (fun x=>P j x*B j x) μ :=
      ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono (filt.le (n j))).aestronglyMeasurable
    have hPBi : Integrable (fun x=>P j x*B j x*(σ x:ℝ)^(2-p)) μ :=
      hpow.bdd_mul' hPBm hPBbd
    have hPBn : ∀ᵐ x ∂μ,0≤P j x*B j x*(σ x:ℝ)^(2-p) := by
      filter_upwards [hPB1,hPB2] with x h1 h2
      exact mul_nonneg (mul_nonneg h1.1 h2.1) (Real.rpow_nonneg (σ x).coe_nonneg _)
    have hLRn : ∀ᵐ x ∂μ,0≤L j x*R j x := by
      filter_upwards [hL0 j,hR0 j] with x h1 h2 using mul_nonneg h1 h2
    rw [←ofReal_integral_eq_lintegral_ofReal H.1 (ae_restrict_of_ae hLRn)]
    calc
      _ ≤ ENNReal.ofReal (C*(∫ x in E j,P j x*B j x*(σ x:ℝ)^(2-p) ∂μ)) :=
        ENNReal.ofReal_le_ofReal H.2
      _ = ENNReal.ofReal C*(∫⁻ x in E j,ENNReal.ofReal (P j x*B j x*(σ x:ℝ)^(2-p)) ∂μ) :=
        by rw [ENNReal.ofReal_mul hC,ofReal_integral_eq_lintegral_ofReal hPBi.integrableOn (ae_restrict_of_ae hPBn)]
      _ ≤ _ := by
        apply mul_le_mul_left'
        apply lintegral_mono_ae
        apply ae_restrict_of_ae
        filter_upwards [hPB1,hPB2] with x h1 h2
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (actualDoobMax_ge ν filt F N (n j) (hn j) x)
          (actualDoobMax_ge η filt G N (n j) (hn j) x) h2.1 (actualDoobMax_nonneg ν filt F N x))
          (Real.rpow_nonneg (σ x).coe_nonneg _)
  have hsplit :
      (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
        ∑ j:ι,∫⁻ x in A j,ENNReal.ofReal (L j x*g x) ∂μ := by
    have he : (fun x=>ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x))=ᵐ[μ]
        fun x=>∑ j:ι,(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)) x := by
      filter_upwards [ae_all_iff.mpr hL0] with x hx
      have hh (j:ι) : 0≤(A j).indicator (L j) x*g x :=
        mul_nonneg (by by_cases H : x∈A j <;> simp [H,hx j]) (hg0 x)
      unfold actualSparseAveraging
      rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _=>hh j)]
      apply Finset.sum_congr rfl
      intro j _
      by_cases H : x∈A j <;> simp [H,L]
    rw [lintegral_congr_ae he,lintegral_finset_sum (f:=fun j=> (A j).indicator (fun x=>ENNReal.ofReal (L j x*g x))) (Finset.univ)
      (fun j _=>(ENNReal.measurable_ofReal.comp ((hLmeas j).mul hgm)).indicator (filt.le (n j) _ (hA j)))]
    apply Finset.sum_congr rfl
    intro j _
    exact lintegral_indicator (filt.le (n j) _ (hA j)) _
  change (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)≤_
  rw [hsplit]
  calc
    _ ≤ ∑ j:ι,ENNReal.ofReal C*(∫⁻ x in E j,Z x ∂μ) := Finset.sum_le_sum (fun j _=>hnode j)
    _ = ENNReal.ofReal C*(∑ j:ι,∫⁻ x in E j,Z x ∂μ) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal C*(∫⁻ x,Z x ∂μ) := by
      apply mul_le_mul_left'
      rw [←tsum_fintype,←lintegral_iUnion hE hd]
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := mul_le_mul_left' (actual_weighted_doob_holder μ filt σ w hσ hw hσp hwp
       (by linarith : 1<p) hdual F G hFm hGm hF hG hFn hGn N) _

end
end R256.Actual
