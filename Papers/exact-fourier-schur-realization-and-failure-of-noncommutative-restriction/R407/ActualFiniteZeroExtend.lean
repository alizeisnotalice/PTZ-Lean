import R407.ActualSchattenNorm
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I J:Type*} [Fintype I] [Fintype J]
variable (e:J↪I)

def inclusionMatrix : Matrix I J ℂ := fun i j=>if i=e j then 1 else 0

lemma inclusionMatrix_iso : (inclusionMatrix e)ᴴ*inclusionMatrix e=1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij:i=j
  · subst j
    rw [Finset.sum_eq_single (e i)]
    · simp [inclusionMatrix]
    · intro k hk hne; simp [inclusionMatrix,hne]
    · simp
  · rw [Matrix.one_apply_ne hij]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h1:k=e i <;> by_cases h2:k=e j
    · exact False.elim (hij (e.injective (h1.symm.trans h2)))
    · simp [inclusionMatrix,h1,h2,hij]
    · simp [inclusionMatrix,h1]
    · simp [inclusionMatrix,h1]

def matrixZeroExtend (A:Matrix J J ℂ) : Matrix I I ℂ :=
  inclusionMatrix e*A*(inclusionMatrix e)ᴴ

lemma matrixZeroExtend_on (A:Matrix J J ℂ) (i j:J) :
    matrixZeroExtend e A (e i) (e j)=A i j := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp only [Matrix.conjTranspose_apply,inclusionMatrix,if_pos rfl,map_one,mul_one]
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [inclusionMatrix]
    · intro k hk hki; simp [inclusionMatrix,e.injective.eq_iff,Ne.symm hki]
    · simp
  · intro s hs hne
    have h:e j≠e s:=fun he=>hne (e.injective he.symm)
    simp [inclusionMatrix,h]
  · simp

lemma matrixZeroExtend_off_row (A:Matrix J J ℂ) (i j:I) (hi:i∉Set.range e):
    matrixZeroExtend e A i j=0 := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have h:(inclusionMatrix e*A) i k=0:=by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have hn:i≠e s:=fun h=>hi ⟨s,h.symm⟩
    simp [inclusionMatrix,hn]
  rw [h,zero_mul]

lemma matrixZeroExtend_off_col (A:Matrix J J ℂ) (i j:I) (hj:j∉Set.range e):
    matrixZeroExtend e A i j=0 := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hn:j≠e k:=fun h=>hj ⟨k,h.symm⟩
  simp [inclusionMatrix,hn]

/-- Actual nonunital star-algebra zero extension along a genuine isometric
coordinate inclusion. -/
def matrixZeroExtendHom:Matrix J J ℂ→⋆ₙₐ[ℂ]Matrix I I ℂ where
  toFun:=matrixZeroExtend e
  map_zero':=by simp [matrixZeroExtend]
  map_add':=by intro A B;simp [matrixZeroExtend,Matrix.mul_add,Matrix.add_mul]
  map_mul':=by
    intro A B
    unfold matrixZeroExtend
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (inclusionMatrix e)ᴴ (inclusionMatrix e) (B*(inclusionMatrix e)ᴴ),inclusionMatrix_iso,Matrix.one_mul]
  map_smul':=by intro r A;simp [matrixZeroExtend,Matrix.mul_smul,Matrix.smul_mul]
  map_star':=by
    intro A
    unfold matrixZeroExtend
    change inclusionMatrix e*Aᴴ*(inclusionMatrix e)ᴴ=(inclusionMatrix e*A*(inclusionMatrix e)ᴴ)ᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma matrixZeroExtend_trace (A:Matrix J J ℂ) :
    Matrix.trace (matrixZeroExtend e A)=Matrix.trace A := by
  unfold matrixZeroExtend
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,inclusionMatrix_iso,Matrix.one_mul]

lemma matrixZeroExtend_cfc (A:Matrix J J ℂ) (hA:IsSelfAdjoint A) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0):
    matrixZeroExtend e (cfc f A)=cfc f (matrixZeroExtend e A) := by
  let φ:=matrixZeroExtendHom e
  let L:Matrix J J ℂ→ₗ[ℂ]Matrix I I ℂ:=
    {toFun:=φ,map_add':=fun a b=>map_add φ a b,map_smul':=fun c a=>map_smul φ c a}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA (hA.map φ)
  rw [cfcₙ_eq_cfc hf.continuousOn hf0,cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

/-- Exact finite Schatten p norm invariance when extending by zero along an
arbitrary finite injective label map. This is the consistency needed to
construct the actual finite-rank Schatten core over countable Γ. -/
theorem finiteSchatten_zero_extend (A:Matrix J J ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (matrixZeroExtend e A)=finiteSchatten p A := by
  let φ:=matrixZeroExtendHom e
  have he:φ (star A*A)=star (φ A)*φ A:=by rw [map_mul,map_star]
  change matrixZeroExtend e (star A*A)=star (matrixZeroExtend e A)*matrixZeroExtend e A at he
  have hf:Continuous (fun t:ℝ=>t^(p/2)):=Real.continuous_rpow_const (by positivity)
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p _) (finiteSchatten_nonneg p _) hp.ne').mp
  rw [finiteSchatten_pow_trace _ hp,finiteSchatten_pow_trace A hp,←he,
    ←matrixZeroExtend_cfc e _ (IsSelfAdjoint.star_mul_self A) _ hf (Real.zero_rpow (by positivity)),
    matrixZeroExtend_trace]
end
end R407
