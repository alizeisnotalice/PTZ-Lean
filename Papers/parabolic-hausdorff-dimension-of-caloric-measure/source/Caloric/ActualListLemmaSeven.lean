import Caloric.ActualListJointRow

/-! Literal source Lemma 7 strong 3/2 conditional output with the
actual physical normalized finite clock list and arbitrary measurable
compact-group input-location probability kernels, and all positive
subkernels of this very actual joint transport. This final receiver
must be kernel checked together with its entire actual proof closure. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def listEnergy {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ≥0∞):ℝ≥0∞:=
  ∫⁻x,(f x)^(3/2:ℝ)∂μ

def listLqNorm {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ≥0∞):ℝ≥0∞:=
  (listEnergy μ f)^(2/3:ℝ)

lemma literal_list_norm_coefficient {L:ℝ}(hL:1≤L):
    (ENNReal.ofReal (2^90*L^3))^(2/3:ℝ)≤ENNReal.ofReal (2^100*L^4) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity :0≤(2:ℝ)^90*L^3) (by norm_num :0≤(2/3:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have he:((2:ℝ)^90)^(2/3:ℝ)=(2:ℝ)^60 := by
    rw [←Real.rpow_natCast_mul (by norm_num :0≤(2:ℝ)) 90 (2/3:ℝ),show ((90:ℕ):ℝ)*(2/3)=((60:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have hLpow:(L^3)^(2/3:ℝ)=L^2:=by
    rw [←Real.rpow_natCast_mul (show 0≤L by linarith) 3 (2/3:ℝ),show ((3:ℕ):ℝ)*(2/3)=((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [he,hLpow]
  have hL2:1≤L^2:=by nlinarith
  have hL4:L^2≤L^4:=by nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg L)]
  exact mul_le_mul (by norm_num : (2:ℝ)^60≤2^100) hL4 (sq_nonneg L) (by positivity)

theorem actual_list_lemma_7_positive_subkernel {K n k:ℕ}(hK:16≤K)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:ListInput n k,∀ᵐx∂κ i,x∈actualSpatialGroup ρ i.2.2)
    (R:Measure (ListOutput n k×ListInput n k))(hR:R≤actualListJointTransport (2*K) ρ κ)
    {f:ListInput n k→ℝ≥0∞}(hf:Measurable f):
    let L:=√(normalizedListScale (2*K) (n+1):ℝ)
    ∃g:ListOutput n k→ℝ≥0∞,Measurable g ∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=(listOutputReference n k).withDensity g ∧
      listLqNorm (listOutputReference n k) g≤ENNReal.ofReal (2^100*L^4)*listLqNorm (listInputReference n k) f := by
  dsimp
  let B:=2*K
  let L:=√(normalizedListScale B (n+1):ℝ)
  let A:=listJointRowMajorant (n:=n) (k:=k) B
  let C₀:=ENNReal.ofReal (2^90*L^3)
  let ν:=listOutputReference n k
  let μ:=listInputReference n k
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B (n+1):ℝ) from normalizedListScale_ge_one (by unfold B;omega))
  have hA:Measurable A:=listJointRowMajorant_measurable B
  have hAF:∀ᵐy∂ν,A y≠⊤:=ae_of_all _ (listJointRowMajorant_finite B)
  have hRow:R.fst≤ν.withDensity A:=
    (Measure.map_mono hR measurable_fst).trans (actual_list_joint_row hK hk hρ hSmall hSepρ κ hSupp)
  have hCol(h:ListInput n k→ℝ≥0∞)(hh:Measurable h):
      (∫⁻w,A w.1^(3/2-1:ℝ)*h w.2∂R)≤C₀*(∫⁻x,h x∂μ) := by
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    exact (lintegral_mono' hR le_rfl).trans (actual_list_joint_column hK hk hρ hSmall hSepρ κ hSupp h hh)
  obtain ⟨g,hg,hEq,hen⟩:=actual_positive_transport_energy R ν μ hA hAF hRow
    (p:=3/2) (by norm_num) C₀ hCol hf
  refine ⟨g,hg,hEq,?_⟩
  unfold listLqNorm listEnergy
  apply (ENNReal.rpow_le_rpow hen (by norm_num :0≤(2/3:ℝ))).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact mul_le_mul' (literal_list_norm_coefficient hL) le_rfl

/-- The full actual positive joint transport. No hidden row, column,
survival or conditional renewal premise remains in this declaration. -/
theorem actual_list_lemma_7 {K n k:ℕ}(hK:16≤K)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:ListInput n k,∀ᵐx∂κ i,x∈actualSpatialGroup ρ i.2.2)
    {f:ListInput n k→ℝ≥0∞}(hf:Measurable f):
    let L:=√(normalizedListScale (2*K) (n+1):ℝ)
    ∃g:ListOutput n k→ℝ≥0∞,Measurable g ∧
      Measure.map Prod.fst ((actualListJointTransport (2*K) ρ κ).withDensity (f∘Prod.snd))=
        (listOutputReference n k).withDensity g ∧
      listLqNorm (listOutputReference n k) g≤ENNReal.ofReal (2^100*L^4)*listLqNorm (listInputReference n k) f :=
  actual_list_lemma_7_positive_subkernel hK hk hρ hSmall hSepρ κ hSupp _ le_rfl hf

end Caloric.Actual
