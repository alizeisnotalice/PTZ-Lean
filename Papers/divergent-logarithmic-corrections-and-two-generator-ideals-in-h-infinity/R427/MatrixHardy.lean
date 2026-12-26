import R427.VectorLowMass

/-! Genuine finite-dimensional independent-output Hardy mass budget. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {l : ℕ}

lemma vectorTaylorCoeff_scalar_projection {f : ℂ→E} (hf : DifferentiableOn ℂ f unitDisk)
    (L : E→L[ℂ] ℂ) (n : ℕ) :
    vectorTaylorCoeff (fun z=>L (f z)) n=L (vectorTaylorCoeff f n) := by
  have hd : DifferentiableOn ℂ (fun z=>L (f z)) unitDisk :=
    L.differentiable.comp_differentiableOn hf
  have he := scalar_series_unique (fun j=>L (vectorTaylorCoeff f j))
    (vectorTaylorCoeff (fun z=>L (f z))) (fun z=>L (f z)) ?_ ?_
  · exact (congrFun he n).symm
  · intro z hz
    apply (L.hasSum (vector_taylor_hasSum hf hz)).congr_fun
    intro j
    rw [map_smul,smul_eq_mul,mul_comm]
  · intro z hz
    apply (vector_taylor_hasSum hd hz).congr_fun
    intro j; rw [smul_eq_mul,mul_comm]

def outputRow (τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin l))) (i : Fin l) (z : ℂ) : E→L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp (τ z)

lemma outputRow_diff {τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin l))}
    (hτ : DifferentiableOn ℂ τ unitDisk) (i : Fin l) :
    DifferentiableOn ℂ (outputRow τ i) unitDisk :=
  (differentiableOn_const (c:=EuclideanSpace.proj i)).clm_comp hτ

lemma outputRow_coeff {τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin l))}
    (hτ : DifferentiableOn ℂ τ unitDisk) (h : ℕ→E) (m n : ℕ) (i : Fin l) :
    vectorTaylorCoeff (fun z=>outputRow τ i z (vectorFiniteHardyPolynomial h m z)) n=
      (vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) n) i := by
  have hg : DifferentiableOn ℂ (vectorFiniteHardyPolynomial h m) unitDisk :=
    (vectorFiniteHardyPolynomial_diff h m).differentiableOn
  exact vectorTaylorCoeff_scalar_projection (fun z hz=>(hτ z hz).clm_apply (hg z hz))
    (EuclideanSpace.proj i) n

lemma matrix_norm_sq (v : EuclideanSpace ℂ (Fin l)) : ‖v‖^2=∑ i,‖v i‖^2 := by
  exact PiLp.norm_sq_eq_of_L2 _ v

/-- Actual finite-block input polynomial and all finite output prefixes.
The only analytic assumptions are genuine pointwise operator norm and row
norm gates. The low/high Hardy budget is a conclusion. -/
theorem actual_matrix_weighted_energy {τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin l))}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : Fin l→ℕ→ℝ) (hw : ∀ i j,0≤w i j) (hws : ∀ i,Summable (w i))
    (htotal : ∀ i,∑' j,w i j≤1)
    {p θ : ℝ} (hp : 2≤p) (hθ : 0<θ)
    (hτnorm : ∀ z∈unitDisk,‖τ z‖≤1)
    (hrow : ∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(radialProfile (w i) ‖z‖)^(p/2))
    (h : ℕ→E) (m K : ℕ) :
    ∑ i,weightedPrefixEnergy (cumulativeMass (w i))
      (fun j=>‖(vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j) i‖^2) K ≤
      (θ⁻¹+289*(l:ℝ)*(3*θ)^(p-2))*vectorFiniteHardyEnergy h m := by
  classical
  let s := fun i=>cumulativeMass (w i)
  let y := fun j=>vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j
  let e := vectorFiniteHardyEnergy h m
  let B := (3*θ)^(p-2)
  let low := fun i : Fin l=>(range K).filter (fun n=>0<s i n ∧ s i n<θ)
  let high := fun i : Fin l=>(range K).filter (fun n=>0<s i n ∧ θ≤s i n)
  have hlow : ∀ i,∑ j∈low i,‖y j i‖^2/s i j ≤ 289*B*e := by
    intro i
    have H := vector_low_mass_energy (outputRow_diff hτ i) (w i) (hw i) (hws i) (htotal i)
      hp hθ (hrow i) h m K
    simpa only [outputRow_coeff hτ h m,low,s,y,B,e] using H
  have hhigh : ∑ i,∑ j∈high i,‖y j i‖^2/s i j ≤ θ⁻¹*e := by
    have H : ∑ j∈range K,‖y j‖^2≤e := by
      cases K with
      | zero => exact by simp [e,vectorFiniteHardyEnergy]; positivity
      | succ n => exact vector_contractive_prefix_energy hτ hτnorm h n m
    calc
      _ ≤ ∑ i,∑ j∈high i,θ⁻¹*‖y j i‖^2 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j hj
        have hs : θ≤s i j := (mem_filter.mp hj).2.2
        rw [div_eq_mul_inv,mul_comm (‖y j i‖^2)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hθ hs) (sq_nonneg _)
      _ ≤ ∑ i,∑ j∈range K,θ⁻¹*‖y j i‖^2 := by
        apply sum_le_sum
        intro i _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>mul_nonneg (inv_nonneg.mpr hθ.le) (sq_nonneg _))
      _ = θ⁻¹*∑ j∈range K,‖y j‖^2 := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [← mul_sum,← matrix_norm_sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hθ.le)
  have hf : ∀ i,weightedPrefixEnergy (s i) (fun j=>‖y j i‖^2) K =
      (∑ j∈low i,‖y j i‖^2/s i j)+(∑ j∈high i,‖y j i‖^2/s i j) := by
    intro i
    unfold weightedPrefixEnergy low high
    rw [← sum_filter_add_sum_filter_not ((range K).filter (fun n=>0<s i n)) (fun n=>s i n<θ)]
    simp only [filter_filter,not_lt]
  change ∑ i,weightedPrefixEnergy (s i) (fun j=>‖y j i‖^2) K ≤ (θ⁻¹+289*(l:ℝ)*B)*e
  simp_rw [hf,sum_add_distrib]
  have hlowtotal : ∑ i,∑ j∈low i,‖y j i‖^2/s i j ≤ (l:ℝ)*(289*B*e) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>hlow i)
  nlinarith [add_le_add hlowtotal hhigh]

theorem actual_matrix_zero_outputs {τ : ℂ→(E→L[ℂ] EuclideanSpace ℂ (Fin l))}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : Fin l→ℕ→ℝ) (hw : ∀ i j,0≤w i j) (hws : ∀ i,Summable (w i))
    (htotal : ∀ i,∑' j,w i j≤1) {p : ℝ} (hp : 2≤p)
    (hrow : ∀ i z,z∈unitDisk → ‖outputRow τ i z‖≤(radialProfile (w i) ‖z‖)^(p/2))
    (h : ℕ→E) (m n : ℕ) (i : Fin l) (hs : cumulativeMass (w i) n=0) :
    (vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) n) i=0 := by
  rw [← outputRow_coeff hτ h m]
  exact vector_zero_mass_outputs (outputRow_diff hτ i) (w i) (hw i) (hws i) (htotal i)
    hp (hrow i) h m n hs

end
end R427
