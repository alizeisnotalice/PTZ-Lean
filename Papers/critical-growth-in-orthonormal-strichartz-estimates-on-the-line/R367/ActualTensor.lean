import R367.ActualPairingBound
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
universe u v
variable {X : Type u} [MeasurableSpace X] (σ : Measure X)

lemma lp_sq_mem_iff (g : X→ℂ) (hg : AEStronglyMeasurable g σ) :
    MemLp g 2 σ ↔ (∫⁻ z, ‖g z‖ₑ^2 ∂σ) ≠ ⊤ := by
  simp only [MemLp,hg,true_and,lt_top_iff_ne_top]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),eLpNorm',ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]
  simp only [ne_eq,ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0:ℝ)<1/2)]

lemma lp_sq_norm (g : X→ℂ) (hg : MemLp g 2 σ) :
    ‖hg.toLp g‖^2 = (∫⁻ z,‖g z‖ₑ^2 ∂σ).toReal := by
  rw [Lp.norm_toLp,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),eLpNorm',ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]
  rw [← ENNReal.toReal_rpow,
    ← Real.rpow_natCast _ (2:ℕ),← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

lemma lp_inner_integral (F G : X→ℂ) (hF : MemLp F 2 σ) (hG : MemLp G 2 σ) :
    inner ℂ (hF.toLp F) (hG.toLp G) = ∫ x, G x*star (F x) ∂σ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x hf hg
  simp [hf,hg,RCLike.inner_apply]

variable [SFinite σ]

def diagonalTensor (g : X→ℂ) : X×X→ℂ := fun z=>g z.1 * star (g z.2)

lemma diagonalTensor_measurable (g : X→ℂ) (hg : Measurable g) : Measurable (diagonalTensor g) :=
  (hg.comp measurable_fst).mul (continuous_star.measurable.comp (hg.comp measurable_snd))

lemma diagonalTensor_mem (g : X→ℂ) (hg : Measurable g) (h2 : MemLp g 2 σ) :
    MemLp (diagonalTensor g) 2 (σ.prod σ) := by
  apply (lp_sq_mem_iff _ _ (diagonalTensor_measurable g hg).aestronglyMeasurable).2
  have hfin := (lp_sq_mem_iff σ g hg.aestronglyMeasurable).1 h2
  have h := product_energy σ g hg Set.univ Set.univ
  simp only [Measure.restrict_univ] at h
  simp only [diagonalTensor,enorm_mul]
  simp_rw [show ∀ z:ℂ,‖star z‖ₑ=‖z‖ₑ by intro z; rw [← ofReal_norm,norm_star,ofReal_norm]]
  rw [h]
  exact ENNReal.mul_ne_top hfin hfin

/-- The actual rank-one diagonal tensors of an orthonormal family are
orthonormal in the product L² space. -/
theorem diagonalTensor_orthonormal {ι:Type v}
    (g : ι→X→ℂ) (hg : ∀ i,Measurable (g i)) (h2 : ∀ i,MemLp (g i) 2 σ)
    (ho : Orthonormal ℂ (fun i=>(h2 i).toLp (g i))) :
    Orthonormal ℂ (fun i=>(diagonalTensor_mem σ (g i) (hg i) (h2 i)).toLp (diagonalTensor (g i))) := by
  rw [orthonormal_iff_ite] at ho ⊢
  intro i j
  rw [lp_inner_integral]
  have he : (fun z:X×X=>diagonalTensor (g j) z * star (diagonalTensor (g i) z)) =
      (fun z=> (g j z.1 * star (g i z.1)) * star (g j z.2 * star (g i z.2))) := by
    funext z
    simp only [diagonalTensor,star_mul,star_star]
    ring
  rw [he,integral_prod_mul (μ:=σ) (ν:=σ) (fun x=>g j x*star (g i x)) (fun x=>star (g j x*star (g i x)))]
  change (∫ x,g j x*star (g i x) ∂σ) * (∫ y,(starRingEnd ℂ) (g j y*star (g i y)) ∂σ) = _
  rw [integral_conj,← lp_inner_integral σ _ _ (h2 i) (h2 j),ho i j]
  split_ifs <;> simp

/-- No singular values are assumed here: Bessel applied to the true product
kernel and the actual rank-one diagonal tensors. -/
theorem actual_kernel_bessel {ι:Type v} (s : Finset ι)
    (g : ι→X→ℂ) (hg : ∀ i,Measurable (g i)) (h2 : ∀ i,MemLp (g i) 2 σ)
    (ho : Orthonormal ℂ (fun i=>(h2 i).toLp (g i)))
    (H : X×X→ℂ) (hH : MemLp H 2 (σ.prod σ)) :
    ∑ i∈s, ‖∫ z, H z * (star (g i z.1)*g i z.2) ∂σ.prod σ‖^2 ≤
      (∫⁻ z,‖H z‖ₑ^2 ∂σ.prod σ).toReal := by
  have ht := diagonalTensor_orthonormal σ g hg h2 ho
  have h := ht.sum_inner_products_le (hH.toLp H) (s:=s)
  simp_rw [lp_inner_integral,diagonalTensor,star_mul,star_star] at h
  rw [lp_sq_norm] at h
  have he (i:ι) (z:X×X) : H z * (g i z.2 * star (g i z.1)) = H z * (star (g i z.1) * g i z.2) := by ring
  simp_rw [he] at h
  exact h

end
end R367
