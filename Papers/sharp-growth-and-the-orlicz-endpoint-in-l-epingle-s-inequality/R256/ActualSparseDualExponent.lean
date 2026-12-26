import R256.ActualSparseWeightedNorm

/-! Symmetry of the actual original-filtration sparse pairing, and
the exact dual-weight characteristic transfer for 1<p<2. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sparse_pairing_sum {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f g : Ω→ℝ) (hgm : AEMeasurable g μ) (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
      ∑ j:ι,∫⁻ x in A j,ENNReal.ofReal (μ[f|filt (n j)] x*g x) ∂μ := by
  let L := fun j=>μ[f|filt (n j)]
  have hL0 (j:ι) : ∀ᵐ x ∂μ,0≤L j x := condExp_nonneg (Eventually.of_forall hfn)
  have hLmeas (j:ι) : Measurable (L j) := (stronglyMeasurable_condExp.mono (filt.le (n j))).measurable
  have he : (fun x=>ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x))=ᵐ[μ]
      fun x=>∑ j:ι,(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)) x := by
    filter_upwards [ae_all_iff.mpr hL0] with x hx
    have hh (j:ι) : 0≤(A j).indicator (L j) x*g x :=
      mul_nonneg (by by_cases H : x∈A j <;> simp [H,hx j]) (hgn x)
    unfold actualSparseAveraging
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _=>hh j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : x∈A j <;> simp [H,L]
  rw [lintegral_congr_ae he,lintegral_finset_sum' (f:=fun j=>(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)))
    (Finset.univ) (fun j _=>(((hLmeas j).aemeasurable.mul hgm).ennreal_ofReal).indicator (filt.le (n j) _ (hA j)))]
  apply Finset.sum_congr rfl
  intro j _
  exact lintegral_indicator (filt.le (n j) _ (hA j)) _

theorem actual_sparse_pairing_symm {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f g : Ω→ℝ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
      ∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A g x*f x) ∂μ := by
  rw [actual_sparse_pairing_sum μ filt n A hA f g hgi.aestronglyMeasurable.aemeasurable hfn hgn,
    actual_sparse_pairing_sum μ filt n A hA g f hfi.aestronglyMeasurable.aemeasurable hgn hfn]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) f g hfi hgi hfn hgn,
    actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) g f hgi hfi hgn hfn]
  simp_rw [mul_comm]

theorem actual_dual_power_weight {p : ℝ} (hp : 1<p) {σ w : ℝ}
    (hσ : 0<σ) (hdual : w=σ^(1-p)) : σ=w^(1-p/(p-1)) := by
  have hp' : p-1≠0 := ne_of_gt (sub_pos.mpr hp)
  have H : (1-p)*(1-p/(p-1))=1 := by field_simp [hp']
  rw [hdual,←Real.rpow_mul hσ.le,H,Real.rpow_one]

theorem actual_Ap_dual_receiver (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q) (k : ℕ)
    (hAp : ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*(μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q) :
    ∀ᵐ x ∂μ,μ[fun x=>(σ x:ℝ)|filt k] x*(μ[fun x=>(w x:ℝ)|filt k] x)^(p/(p-1)-1)≤Q^(1/(p-1)) := by
  let S := μ[fun x=>(σ x:ℝ)|filt k]
  let W := μ[fun x=>(w x:ℝ)|filt k]
  have hS : 0≤ᵐ[μ] S := condExp_nonneg (Eventually.of_forall (fun x=>(σ x).coe_nonneg))
  have hW : 0≤ᵐ[μ] W := condExp_nonneg (Eventually.of_forall (fun x=>(w x).coe_nonneg))
  filter_upwards [hAp,hS,hW] with x hx hs hw
  change W x*S x^(p-1)≤Q at hx
  change 0≤S x at hs
  change 0≤W x at hw
  change S x*W x^(p/(p-1)-1)≤Q^(1/(p-1))
  have hp' := sub_pos.mpr hp
  have H := Real.rpow_le_rpow (mul_nonneg hw (Real.rpow_nonneg hs _)) hx (one_div_nonneg.mpr hp'.le)
  rw [Real.mul_rpow hw (Real.rpow_nonneg hs _),←Real.rpow_mul hs,
    show (p-1)*(1/(p-1))=1 by field_simp [hp'.ne'],Real.rpow_one,mul_comm] at H
  rw [show p/(p-1)-1=1/(p-1) by field_simp [hp'.ne']]
  exact H

theorem actual_sparse_weighted_norm_plt2_bounded {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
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
    {p Q T : ℝ} (hp1 : 1<p) (hp2 : p<2) (hQ : 0≤Q) (hT : 0≤T)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x *
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal ((2:ℝ)^(p/(p-1)-1)*Q^(1/(p-1)))*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let S := actualSparseAveraging μ filt n A f
  let r := p/(p-1)
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp1
  have hr0 := hpq.symm.pos
  have hp' : 0<p-1 := sub_pos.mpr hp1
  have hr2 : 2≤r := (le_div_iff₀ hp').2 (by linarith)
  have hrp : r/(r-1)=p := by
    have H : r-1=1/(p-1) := by dsimp [r]; field_simp [hp'.ne']
    rw [H]
    dsimp [r]
    field_simp [hp'.ne']
  let Q' := Q^(1/(p-1))
  have hQ' : 0≤Q' := Real.rpow_nonneg hQ _
  have hdual' (x : Ω) : (σ x:ℝ)=(w x:ℝ)^(1-r) :=
    actual_dual_power_weight hp1 (by exact_mod_cast hσp x) (hdual x)
  have hpow := actual_sigma_negative_power_integrable μ w σ hw hwp hσi hr2 hdual'
  have hAp' (k : ℕ) (hk : k≤N) :
      ∀ᵐ x ∂μ,μ[fun x=>(σ x:ℝ)|filt k] x*(μ[fun x=>(w x:ℝ)|filt k] x)^(r-1)≤Q' :=
    actual_Ap_dual_receiver μ filt σ w hσi hwi hp1 hQ k (hAp k hk)
  let C := ENNReal.ofReal ((2:ℝ)^(r-1)*Q')*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r))^(1/r)
  have hSm := actualSparseAveraging_measurable μ filt n A hA f
  have hfi : Integrable f μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hf0 (x : Ω) : 0≤f x := mul_nonneg (σ x).coe_nonneg (hFn x)
  change (∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤C
  apply actual_positive_Lp_from_pairing η (fun x=>max 0 (S x))
    (measurable_const.max hSm) (fun x=>le_max_left _ _) hpq C
  intro G hGm hGn hGb
  obtain ⟨T',hGb'⟩ := hGb
  let T'' := max T (max 0 T')
  have hT'' : 0≤T'' := (le_max_left _ _).trans (le_max_right _ _)
  have hGbound (x:Ω) : G x≤T'' := (hGb' x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFbound (x:Ω) : F x≤T'' := (hFb x).trans (le_max_left _ _)
  have hGi : Integrable G η := (integrable_const T'').mono' hGm.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hGn x)];exact hGbound x))
  let g := fun x=>(w x:ℝ)*G x
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hw).mp hGi
  have hg0 (x : Ω) : 0≤g x := mul_nonneg (w x).coe_nonneg (hGn x)
  rw [actual_nonneg_weighted_pair μ w hw S G hSm hGm hGn]
  change (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)≤_
  rw [actual_sparse_pairing_symm μ filt n A hA f g hfi hgi hf0 hg0]
  have H := actual_sparse_weighted_family_pge2 μ filt N n hn A E hA hE hEA hd hbudget w σ hw hσ
    hwp hσp hwi hσi hr2 hQ' hT'' hpow hdual' hAp' G F hGm hFm hGi hF hGn hFn hGbound hFbound
  apply H.trans
  rw [hrp]
  change ENNReal.ofReal ((2:ℝ)^(r-1)*Q')*
    ((ENNReal.ofReal (actualDoobFactor r)*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η))^(1/r)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p))≤
    C*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η)^(1/r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/r)]
  dsimp [C]
  exact le_of_eq (by ac_rfl)


end
end R256.Actual
