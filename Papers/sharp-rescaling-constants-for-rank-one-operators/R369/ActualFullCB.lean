import R369.ActualAmpTerm
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {J:Type} [Fintype J]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual norm limit of an infinite matrix-level operator, on the
genuine Hilbert direct sums of the original spaces. -/
def fullAmpApply (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F)
    (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X:HilbertTuple J E):HilbertTuple J F:=
  ∑' i,ampTerm (m i) (ψ i) (φ i) (A i) X

lemma fullAmp_pair_bound (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F)
    (h:seriesCost m ψ φ<⊤) (A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (hA:∀ i,‖A i‖≤1)
    (X:HilbertTuple J E) (Y:HilbertTuple J F) (hX:‖X‖≤1) (hY:‖Y‖≤1):
    ‖inner ℂ Y (fullAmpApply m ψ φ A X)‖≤(seriesCost m ψ φ).toReal:=by
  have hEq:ENNReal.ofReal (seriesCost m ψ φ).toReal=seriesCost m ψ φ:=ENNReal.ofReal_toReal h.ne
  have hs:=ampTerm_series_summable m ψ φ h A hA X
  have hT:Tendsto (fun s:Finset ℕ=>‖inner ℂ Y (∑ i∈s,ampTerm (m i) (ψ i) (φ i) (A i) X)‖)
      atTop (𝓝 ‖inner ℂ Y (fullAmpApply m ψ φ A X)‖):=
    (((innerSL ℂ Y).continuous.tendsto _).comp hs.hasSum).norm
  apply le_of_tendsto' hT
  intro s
  rw [finite_ampTerm_pair]
  have hB:‖ampPair (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) (fun i=>A i.1) (fun j=>X j) (fun j=>Y j)‖≤
      finiteCB (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1):=by
    apply le_csSup (ampValues_bddAbove _ _ _)
    exact ⟨J,inferInstance,fun i=>A i.1,fun j=>X j,fun j=>Y j,fun i=>hA i.1,by rw [←tuple_norm_sq X];nlinarith [norm_nonneg X],
       by rw [←tuple_norm_sq Y];nlinarith [norm_nonneg Y],rfl⟩
  apply hB.trans
  rw [finiteCB_eq_cost]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by rw [hEq];exact series_finite_cost_le m ψ φ s)

def seriesCBActual (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ (J:Type) (hJ:Fintype J),
    ⨆ (A:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1})
      (X:closedBall (0:HilbertTuple J E) 1) (Y:closedBall (0:HilbertTuple J F) 1),
      ENNReal.ofReal ‖inner ℂ Y.1 (fullAmpApply m ψ φ A.1 X.1)‖

lemma seriesCBActual_upper (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤):
    seriesCBActual m ψ φ≤seriesCost m ψ φ:=by
  apply iSup_le;intro J;apply iSup_le;intro hJ
  apply iSup_le;intro A;apply iSup_le;intro X;apply iSup_le;intro Y
  rw [←ENNReal.ofReal_toReal h.ne]
  apply ENNReal.ofReal_le_ofReal
  exact fullAmp_pair_bound m ψ φ h A.1 A.2 X.1 Y.1
    (by rw [←dist_zero_right];exact mem_closedBall.mp X.2)
    (by rw [←dist_zero_right];exact mem_closedBall.mp Y.2)

lemma ampTerm_zero (m:ℂ) (ψ:E) (φ:F) (X:HilbertTuple J E):
    ampTerm m ψ φ (0:EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) X=0:=by
  ext j
  simp [ampTerm]

lemma fullAmp_zero_extension (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F)
    (s:Finset ℕ) (A:↥s→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J) (X:HilbertTuple J E):
    fullAmpApply m ψ φ (fun i=>if h:i∈s then A ⟨i,h⟩ else 0) X=
    ∑ i∈s,ampTerm (m i) (ψ i) (φ i) (if h:i∈s then A ⟨i,h⟩ else 0) X:=by
  unfold fullAmpApply
  apply tsum_eq_sum
  intro i hi
  simp only [dif_neg hi,ampTerm_zero]

lemma finiteCB_le_full (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ)
    (hTop:seriesCBActual m ψ φ≠⊤):
    ENNReal.ofReal (finiteCB (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))≤seriesCBActual m ψ φ:=by
  rw [←ENNReal.ofReal_toReal hTop]
  apply ENNReal.ofReal_le_ofReal
  apply csSup_le (ampValues_nonempty _ _ _)
  intro r hr
  obtain ⟨J,hJ,A,X,Y,hA,hX,hY,rfl⟩:=hr
  let X':HilbertTuple J E:=(WithLp.equiv 2 (J→E)).symm X
  let Y':HilbertTuple J F:=(WithLp.equiv 2 (J→F)).symm Y
  have hx:‖X'‖≤1:=by
    have H:‖X'‖^2≤1:=by rw [tuple_norm_sq];exact hX
    nlinarith [norm_nonneg X']
  have hy:‖Y'‖≤1:=by
    have H:‖Y'‖^2≤1:=by rw [tuple_norm_sq];exact hY
    nlinarith [norm_nonneg Y']
  let A':ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J:=fun i=>if h:i∈s then A ⟨i,h⟩ else 0
  have hA' (i:ℕ):‖A' i‖≤1:=by
    unfold A';split_ifs with hi
    · exact hA _
    · simp
  have hEq:inner ℂ Y' (fullAmpApply m ψ φ A' X')=
      ampPair (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) A X Y:=by
    unfold A'
    rw [fullAmp_zero_extension,finite_ampTerm_pair]
    have he:(fun i:↥s=>if h:i.1∈s then A ⟨i.1,h⟩ else 0)=A:=by funext i;simp [i.2]
    rw [he]
    rfl
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hTop,←hEq]
  unfold seriesCBActual
  apply le_iSup_of_le J
  apply le_iSup_of_le hJ
  apply le_iSup_of_le (⟨A',hA'⟩:{A:ℕ→EuclideanSpace ℂ J→L[ℂ] EuclideanSpace ℂ J//∀ i,‖A i‖≤1})
  apply le_iSup_of_le (⟨X',by rw [mem_closedBall,dist_zero_right];exact hx⟩:closedBall (0:HilbertTuple J E) 1)
  exact le_iSup (fun y:closedBall (0:HilbertTuple J F) 1=>ENNReal.ofReal ‖inner ℂ y.1 (fullAmpApply m ψ φ A' X')‖) (⟨Y',by rw [mem_closedBall,dist_zero_right];exact hy⟩:closedBall (0:HilbertTuple J F) 1)

/-- Full matrix-level cb equality for the actual infinite multiplier. -/
theorem seriesCBActual_eq_cost (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesCost m ψ φ<⊤):
    seriesCBActual m ψ φ=seriesCost m ψ φ:=by
  apply le_antisymm (seriesCBActual_upper m ψ φ h)
  rw [←seriesCBFinite_eq_cost]
  unfold seriesCBFinite
  apply iSup_le
  intro s
  exact finiteCB_le_full m ψ φ s ((seriesCBActual_upper m ψ φ h).trans_lt h).ne

end
end R369.Actual
