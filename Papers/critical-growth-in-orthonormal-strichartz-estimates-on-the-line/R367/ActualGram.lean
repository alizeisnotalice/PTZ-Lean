import Mathlib
namespace R367
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Genuine finite orthonormal compression of an arbitrary bounded operator.
The positive eigenvalue output vectors are explicitly normalized; no
spectral majorization of the original operator is postulated. -/
theorem gram_prefix_transfer (L : E→L[ℂ] F) (B : ℝ) (hB : 0 ≤ B)
    (hupper : ∀ (ι:Type) [Fintype ι], ∀ g : ι→F, Orthonormal ℂ g →
      ∑ i, ‖L.adjoint (g i)‖^4 ≤ B*Real.log (1+(Fintype.card ι:ℝ)))
    {N : ℕ} (f : Fin N→E) (hf : Orthonormal ℂ f) :
    ∑ i,‖L (f i)‖^4 ≤ B*Real.log (1+(N:ℝ)) := by
  let V := EuclideanSpace ℂ (Fin N)
  let b : OrthonormalBasis (Fin N) ℂ V := EuclideanSpace.basisFun (Fin N) ℂ
  let J0 : V→ₗ[ℂ] E := b.toBasis.constr ℂ f
  have hJ0 (i : Fin N) : J0 (b i)=f i := by
    exact b.toBasis.constr_basis ℂ f i
  have hbO : Orthonormal ℂ (b.toBasis : Fin N→V) := b.orthonormal
  have hc : (J0 ∘ b.toBasis : Fin N→E) = f := funext hJ0
  have hcomp : Orthonormal ℂ (J0 ∘ b.toBasis) := hc.symm ▸ hf
  let J : V→ₗᵢ[ℂ] E := J0.isometryOfOrthonormal (v:=b.toBasis) hbO hcomp
  have hJ (i:Fin N) : J (b i)=f i := hJ0 i
  let L0 : V→L[ℂ] F := L.comp J.toContinuousLinearMap
  let A : V→L[ℂ] V := L0.adjoint.comp L0
  have hAsym : A.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (L0.adjoint (L0 x)) y = inner ℂ x (L0.adjoint (L0 y))
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  have hdim : Module.finrank ℂ V = N := by simp [V]
  let e : OrthonormalBasis (Fin N) ℂ V := hAsym.eigenvectorBasis hdim
  let μ : Fin N→ℝ := hAsym.eigenvalues hdim
  have he (i:Fin N) : A (e i) = (μ i:ℂ)•e i := hAsym.apply_eigenvectorBasis hdim i
  have hinner (x y : V) : inner ℂ (L0 x) (L0 y) = inner ℂ x (A y) := by
    exact (ContinuousLinearMap.adjoint_inner_right L0 x (L0 y)).symm
  have hμ (i:Fin N) : ‖L0 (e i)‖^2 = μ i := by
    have hh := congrArg Complex.re (hinner (e i) (e i))
    rw [inner_self_eq_norm_sq_to_K,he,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one] at hh
    simpa [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] using hh
  have hμ0 (i:Fin N) : 0 ≤ μ i := (hμ i) ▸ sq_nonneg _
  have h_diag (x:V) (hx:‖x‖=1) : ‖L0 x‖^4 ≤ ‖A x‖^2 := by
    have hh := norm_inner_le_norm (𝕜:=ℂ) x (A x)
    rw [← hinner,inner_self_eq_norm_sq_to_K,hx,one_mul] at hh
    have hh' : ‖L0 x‖^2 ≤ ‖A x‖ := by simpa using hh
    nlinarith [pow_le_pow_left₀ (sq_nonneg ‖L0 x‖) hh' 2]
  have h_sum : ∑ j,‖A (b j)‖^2 = ∑ i,μ i ^ 2 := by
    have he0 (j:Fin N) := e.sum_sq_norm_inner (A (b j))
    simp_rw [← he0]
    have heij (j i:Fin N) : ‖inner ℂ (e i) (A (b j))‖^2 = μ i ^ 2 * ‖inner ℂ (e i) (b j)‖^2 := by
      have hh := hAsym (e i) (b j)
      change inner ℂ (A (e i)) (b j)=inner ℂ (e i) (A (b j)) at hh
      rw [← hh,he,inner_smul_left,norm_mul,mul_pow]
      simp [Complex.norm_real,abs_of_nonneg (hμ0 i)]
    simp_rw [heij]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_sum]
    have hflip (j:Fin N) : ‖inner ℂ (e i) (b j)‖=‖inner ℂ (b j) (e i)‖ := by
      rw [← inner_conj_symm (b j) (e i)]
      exact (RCLike.norm_conj _).symm
    simp_rw [hflip]
    rw [b.sum_sq_norm_inner,e.orthonormal.norm_eq_one,one_pow,mul_one]
  let I := {i:Fin N // 0<μ i}
  let g : I→F := fun i=>((Real.sqrt (μ i.1))⁻¹:ℂ)•L0 (e i.1)
  have hsqrt2 (i:I) : Real.sqrt (μ i.1) ^2 = μ i.1 := Real.sq_sqrt (hμ0 _)
  have hsqrtp (i:I) : 0<Real.sqrt (μ i.1) := Real.sqrt_pos.2 i.2
  have hg : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro i j
    have heij : inner ℂ (e i.1) (e j.1)=if i=j then 1 else 0 := by
      have h := (orthonormal_iff_ite.1 e.orthonormal) i.1 j.1
      by_cases hij : i=j
      · subst j; simp at h ⊢; exact h
      · have hne : i.1 ≠ j.1 := fun h=>hij (Subtype.ext h)
        simpa [hij,hne] using h
    change inner ℂ (((Real.sqrt (μ i.1))⁻¹:ℂ)•L0 (e i.1))
      (((Real.sqrt (μ j.1))⁻¹:ℂ)•L0 (e j.1)) = _
    rw [inner_smul_left,inner_smul_right,hinner,he,inner_smul_right,heij]
    split_ifs with hij
    · subst j
      simp only [map_inv,Complex.conj_ofReal,mul_one]
      have hh : (↑(Real.sqrt (μ i.1)):ℂ)^2=(μ i.1:ℂ) := by exact_mod_cast hsqrt2 i
      rw [← hh,pow_two]
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (hsqrtp i))]
    · simp
  have hμ_adj (i:I) : μ i.1 ^ 2 ≤ ‖L.adjoint (g i)‖^4 := by
    have hjnorm : ‖J (e i.1)‖=1 := by rw [J.norm_map,e.orthonormal.norm_eq_one]
    have hh := norm_inner_le_norm (𝕜:=ℂ) (J (e i.1)) (L.adjoint (g i))
    rw [ContinuousLinearMap.adjoint_inner_right,hjnorm,one_mul] at hh
    change ‖inner ℂ (L0 (e i.1)) (((Real.sqrt (μ i.1))⁻¹:ℂ)•L0 (e i.1))‖ ≤ _ at hh
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hsqrtp i),norm_pow] at hh
    simp only [RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),hμ] at hh
    have heq : (Real.sqrt (μ i.1))⁻¹ * μ i.1 = Real.sqrt (μ i.1) := by
      field_simp [ne_of_gt (hsqrtp i)]
    rw [heq] at hh
    have h1 := pow_le_pow_left₀ (hsqrtp i).le hh 2
    rw [hsqrt2] at h1
    nlinarith [pow_le_pow_left₀ (hμ0 i.1) h1 2]
  have h_eq : (∑ i:Fin N,μ i ^2) = ∑ i:I,μ i.1 ^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N=>0<μ i)]
    rw [show ∑ i∈Finset.univ.filter (fun i:Fin N=>¬0<μ i), μ i ^2=0 by
      apply Finset.sum_eq_zero
      intro i hi
      have hz : μ i=0 := le_antisymm (le_of_not_gt (Finset.mem_filter.1 hi).2) (hμ0 i)
      rw [hz,zero_pow (by norm_num)],add_zero]
    exact Finset.sum_subtype (Finset.univ.filter (fun i:Fin N=>0<μ i)) (fun i=>by simp) (fun i=>μ i^2)
  have hCard : Fintype.card I ≤ N := by
    simpa using Fintype.card_subtype_le (fun i:Fin N=>0<μ i)
  calc
    _ = ∑ i,‖L0 (b i)‖^4 := by
      exact Finset.sum_congr rfl fun i _=>by change ‖L (f i)‖^4=‖L (J (b i))‖^4; rw [hJ]
    _ ≤ ∑ i,‖A (b i)‖^2 := Finset.sum_le_sum fun i _=>h_diag _ (b.orthonormal.norm_eq_one _)
    _ = ∑ i,μ i ^2 := h_sum
    _ = ∑ i:I,μ i.1 ^2 := h_eq
    _ ≤ ∑ i:I,‖L.adjoint (g i)‖^4 := Finset.sum_le_sum fun i _=>hμ_adj i
    _ ≤ B * Real.log (1+(Fintype.card I:ℝ)) := hupper I g hg
    _ ≤ _ := by gcongr

end
end R367
