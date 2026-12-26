import R369.ActualFullCB
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
variable {J:Type} [Fintype J]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma ampTerm_add (m:ℂ) (ψ:E) (φ:F)
    (A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X Y:HilbertTuple J E):
    ampTerm m ψ φ A (X+Y)=ampTerm m ψ φ A X+ampTerm m ψ φ A Y:=by
  have hC:ampCoord ψ (fun j=>(X+Y) j)=ampCoord ψ (fun j=>X j)+ampCoord ψ (fun j=>Y j):=by
    ext j
    change inner ℂ ψ (X j+Y j)=inner ℂ ψ (X j)+inner ℂ ψ (Y j)
    rw [inner_add_right]
  ext j
  change (m*(A (ampCoord ψ (fun j=>(X+Y) j))) j) • φ=
      (m*(A (ampCoord ψ (fun j=>X j))) j) • φ+(m*(A (ampCoord ψ (fun j=>Y j))) j) • φ
  rw [hC,map_add]
  change (m*((A (ampCoord ψ (fun j=>X j))) j+(A (ampCoord ψ (fun j=>Y j))) j)) • φ=_
  rw [mul_add,add_smul]

lemma ampTerm_smul (m c:ℂ) (ψ:E) (φ:F)
    (A:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X:HilbertTuple J E):
    ampTerm m ψ φ A (c • X)=c • ampTerm m ψ φ A X:=by
  have hC:ampCoord ψ (fun j=>(c • X) j)=c • ampCoord ψ (fun j=>X j):=by
    ext j
    change inner ℂ ψ (c • X j)=c*inner ℂ ψ (X j)
    rw [inner_smul_right]
  ext j
  change (m*(A (ampCoord ψ (fun j=>(c • X) j))) j) • φ=
      c • ((m*(A (ampCoord ψ (fun j=>X j))) j) • φ)
  rw [hC,map_smul,smul_smul]
  change (m*(c*(A (ampCoord ψ (fun j=>X j))) j)) • φ=_
  congr 1;ring

def fullAmpLinear (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1):
    HilbertTuple J E→ₗ[ℂ]HilbertTuple J F where
  toFun:=fullAmpApply m ψ φ A
  map_add':=by
    intro X Y
    unfold fullAmpApply
    simp_rw [ampTerm_add]
    exact (ampTerm_series_summable m ψ φ h A hA X).tsum_add (ampTerm_series_summable m ψ φ h A hA Y)
  map_smul':=by
    intro c X
    unfold fullAmpApply
    simp_rw [ampTerm_smul]
    exact ((ampTerm_series_summable m ψ φ h A hA X).hasSum.const_smul c).tsum_eq

lemma fullAmpLinear_bound (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1)
    (X:HilbertTuple J E):
    ‖fullAmpLinear m ψ φ h A hA X‖≤(seriesCost m ψ φ).toReal*‖X‖:=by
  let T:=fullAmpLinear m ψ φ h A hA
  let C:ℝ:=(seriesCost m ψ φ).toReal
  have hC:0≤C:=ENNReal.toReal_nonneg
  by_cases hx:X=0
  · rw [hx,map_zero];simp
  let X':=(‖X‖:ℂ)⁻¹ • X
  have hx':‖X'‖=1:=by unfold X';rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hXX:(‖X‖:ℂ) • X'=X:=by
    unfold X';rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]
  have hT:‖T X'‖≤C:=by
    apply unitInner_norm_le (𝕜:=ℂ) _ hC
    intro Y hy
    exact fullAmp_pair_bound m ψ φ h A hA X' Y hx'.le hy
  change ‖T X‖≤C*‖X‖
  rw [←hXX,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hXX,mul_comm C]
  exact mul_le_mul_of_nonneg_left hT (norm_nonneg _)

/-- Actual continuous linear operator at every matrix level, constructed
from the norm-convergent sum on true finite Hilbert direct sums. -/
def fullAmpOperator (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1):
    HilbertTuple J E→L[ℂ]HilbertTuple J F:=
  (fullAmpLinear m ψ φ h A hA).mkContinuous (seriesCost m ψ φ).toReal
    (fullAmpLinear_bound m ψ φ h A hA)

lemma fullAmpOperator_apply (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1) (X:HilbertTuple J E):
    fullAmpOperator m ψ φ h A hA X=fullAmpApply m ψ φ A X:=rfl

def actualAmplifiedNorm (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤):ℝ≥0∞:=
  ⨆ (J:Type) (hJ:Fintype J) (A:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1}),
    ENNReal.ofReal ‖fullAmpOperator m ψ φ h A.1 A.2‖

/-- The cb norm as a supremum of actual Hilbert-space operator norms, not
just a bilinear formalization. -/
theorem actualAmplifiedNorm_eq_cost (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤):
    actualAmplifiedNorm m ψ φ h=seriesCost m ψ φ:=by
  apply le_antisymm
  · apply iSup_le;intro J;apply iSup_le;intro hJ;apply iSup_le;intro A
    rw [←ENNReal.ofReal_toReal h.ne]
    apply ENNReal.ofReal_le_ofReal
    exact ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (fullAmpLinear_bound m ψ φ h A.1 A.2)
  · rw [←seriesCBActual_eq_cost m ψ φ h]
    apply iSup_le;intro J;apply iSup_le;intro hJ;apply iSup_le;intro A;apply iSup_le;intro X;apply iSup_le;intro Y
    rw [←fullAmpOperator_apply m ψ φ h A.1 A.2]
    have hx:‖X.1‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp X.2
    have hy:‖Y.1‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp Y.2
    have H:‖inner ℂ Y.1 (fullAmpOperator m ψ φ h A.1 A.2 X.1)‖≤‖fullAmpOperator m ψ φ h A.1 A.2‖:=calc
      _≤‖Y.1‖*‖fullAmpOperator m ψ φ h A.1 A.2 X.1‖:=norm_inner_le_norm _ _
      _≤‖fullAmpOperator m ψ φ h A.1 A.2 X.1‖:=mul_le_of_le_one_left (norm_nonneg _) hy
      _≤‖fullAmpOperator m ψ φ h A.1 A.2‖*‖X.1‖:=(fullAmpOperator m ψ φ h A.1 A.2).le_opNorm _
      _≤_:=mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg (fullAmpOperator m ψ φ h A.1 A.2)) hx
    apply (ENNReal.ofReal_le_ofReal H).trans
    unfold actualAmplifiedNorm
    exact (le_iSup (fun A:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1}=>ENNReal.ofReal ‖fullAmpOperator m ψ φ h A.1 A.2‖) A).trans
        ((le_iSup (fun hJ:Fintype J=>⨆ (A:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1}),ENNReal.ofReal ‖fullAmpOperator m ψ φ h A.1 A.2‖) hJ).trans
         (le_iSup (fun J:Type=>⨆ (hJ:Fintype J) (A:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1}),ENNReal.ofReal ‖fullAmpOperator m ψ φ h A.1 A.2‖) J))

end
end R369.Actual
