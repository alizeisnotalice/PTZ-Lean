import AcuteSets.PackingVolume
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators Matrix
variable {d : ℕ}

/-- Actual normalized second moment, not abstract covariance data. -/
def directionalMoment (C : Set (Point d)) (v : Point d) : ℝ :=
  (volume.real C)⁻¹ * ∫ x in C, ⟪v,x⟫_ℝ^2

/-- A genuine body of positive volume has strictly positive second
moment in every nonzero direction. The kernel hyperplane is Haar-null. -/
theorem directionalMoment_pos {C : Set (Point d)} (hC : IsCompact C)
    (hCpos : 0<volume.real C) {v : Point d} (hv : v≠0) :
    0<directionalMoment C v := by
  let L := innerₗ (Point d) v
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hm : v∈LinearMap.ker L := h.symm ▸ Submodule.mem_top
    have he : ⟪v,v⟫_ℝ=0 := LinearMap.mem_ker.mp hm
    exact hv (inner_self_eq_zero.mp he)
  have hz : volume (LinearMap.ker L : Set (Point d))=0 :=
    Measure.addHaar_submodule volume _ hk
  have hf : Continuous (fun x : Point d => ⟪v,x⟫_ℝ^2) :=
    (continuous_const.inner continuous_id).pow 2
  have hi : IntegrableOn (fun x : Point d => ⟪v,x⟫_ℝ^2) C volume :=
    hf.continuousOn.integrableOn_compact hC
  have hs : Function.support (fun x : Point d => ⟪v,x⟫_ℝ^2)∩C =
      C \ (LinearMap.ker L : Set (Point d)) := by
    ext x
    simp [Function.mem_support,LinearMap.mem_ker,L,and_comm]
  have hpos : 0 < ∫ x in C, ⟪v,x⟫_ℝ^2 := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x => sq_nonneg _)) hi).mpr
    rw [hs,measure_diff_null hz]
    exact ENNReal.toReal_pos_iff.mp hCpos |>.1
  exact mul_pos (inv_pos.mpr hCpos) hpos

/-- The full-dimensional hypothesis used in packing is sufficient for
actual volume positivity. -/
theorem body_volume_positive {C : Set (Point d)} (hC : IsCompact C)
    (hint : (interior C).Nonempty) : 0<volume.real C := by
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hint).trans_le
    (measure_mono interior_subset)).ne' hC.measure_ne_top

/-- Matrix entries are actual normalized integrals of coordinate
products over the original body, not free entries. -/
def momentMatrix (C : Set (Point d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (volume.real C)⁻¹ * ∫ x in C, x i*x j

theorem momentMatrix_hermitian (C : Set (Point d)) :
    (momentMatrix C).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial,momentMatrix]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_comm (x j) (x i))

theorem coord_continuous (i : Fin d) : Continuous (fun x : Point d => x i) :=
  (continuous_apply i).comp (coord d).continuous

/-- Finite expansion of the actual quadratic integral. This is the
exact relation needed to turn positive directional moments into an
invertible covariance matrix by the pinned Mathlib PosDef API. -/
theorem momentMatrix_quadratic {C : Set (Point d)} (hC : IsCompact C)
    (v : Point d) :
    star (coord d v) ⬝ᵥ (momentMatrix C *ᵥ coord d v) = directionalMoment C v := by
  classical
  have hi (i j : Fin d) : IntegrableOn (fun x : Point d => x i*x j) C volume :=
    ((coord_continuous i).mul (coord_continuous j)).continuousOn.integrableOn_compact hC
  have hij (i j : Fin d) :
      IntegrableOn (fun x : Point d => v i*v j*(x i*x j)) C volume :=
    (hi i j).const_mul _
  unfold directionalMoment
  change (∑ i : Fin d, v i*(∑ j : Fin d,(volume.real C)⁻¹*(∫ x in C, x i*x j)*v j)) =
    (volume.real C)⁻¹ * ∫ x in C, ⟪v,x⟫_ℝ^2
  simp_rw [Finset.mul_sum]
  calc
    (∑ i : Fin d, ∑ j : Fin d, (coord d v) i *
        ((volume.real C)⁻¹ * (∫ x in C, x i*x j) * (coord d v) j)) =
        (volume.real C)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
          ∫ x in C, v i*v j*(x i*x j) := by
      simp_rw [integral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change v i*((volume.real C)⁻¹ * (∫ x in C, x i*x j)*v j)=_
      ring
    _ = (volume.real C)⁻¹ * ∫ x in C, ⟪v,x⟫_ℝ^2 := by
      congr 1
      have hinner (i : Fin d) : (∑ j : Fin d, ∫ x in C, v i*v j*(x i*x j)) =
          ∫ x in C, ∑ j : Fin d, v i*v j*(x i*x j) :=
        (integral_finset_sum _ (fun j _ => hij i j)).symm
      simp_rw [hinner]
      rw [←integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hij i j))]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        simp only [PiLp.inner_apply,RCLike.inner_apply]
        simp only [RCLike.conj_to_real]
        rw [pow_two,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring)

/-- Positive definiteness is a consequence of true volume positivity
and the actual moment integrals. -/
theorem momentMatrix_posDef {C : Set (Point d)} (hC : IsCompact C)
    (hCpos : 0<volume.real C) : (momentMatrix C).PosDef := by
  refine ⟨momentMatrix_hermitian C,?_⟩
  intro a ha
  let v := (coord d).symm a
  have hv : v≠0 := by
    intro he
    apply ha
    calc
      a = coord d v := ((coord d).apply_symm_apply a).symm
      _ = 0 := by rw [he,map_zero]
  have h := directionalMoment_pos hC hCpos hv
  rw [←momentMatrix_quadratic hC,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

/-- The actual moment matrix admits an invertible factor.
Its inverse transpose is the whitening matrix. Transport of normalized
volume and the resulting covariance identity remain separate. -/
theorem momentMatrix_factor {C : Set (Point d)} (hC : IsCompact C)
    (hCpos : 0<volume.real C) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B ∧ momentMatrix C = Bᴴ*B :=
  Matrix.PosDef.posDef_iff_eq_conjTranspose_mul_self.mp (momentMatrix_posDef hC hCpos)

end AcuteSets
