import R506.SphereGrid
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A genuine rotation/reflection carrying both a pole and its orthogonal
fringe direction to prescribed target directions simultaneously. -/
theorem align_two (p q u v : V) (hp : ‖p‖=‖u‖) (hq : ‖q‖=‖v‖)
    (hpq : ⟪p,q⟫_ℝ=0) (huv : ⟪u,v⟫_ℝ=0) :
    ∃ e : V ≃ₗᵢ[ℝ] V, e p = u ∧ e q = v := by
  let A : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (p-u))ᗮ.reflection
  have hA : A p = u := Submodule.reflection_sub hp
  let B : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (A q-v))ᗮ.reflection
  have hB : B (A q) = v := Submodule.reflection_sub ((A.norm_map q).trans hq)
  have hBu : B u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,huv,← hA,A.inner_map_map,hpq]
    simp
  exact ⟨A.trans B,by change B (A p)=u; rw [hA,hBu],hB⟩

/-- Near the pole, the chart really lies within twice its transverse radius.
The bound is uniform in the ambient dimension. -/
theorem chart_near_pole {k : ℕ} (R : ℝ) (v : Coordinates k) (hv : ‖v‖ ≤ R) :
    ‖sphereChart R v - R • EuclideanSpace.single (0:Fin (k+1)) (1:ℝ)‖ ≤ 2*‖v‖ := by
  have hR := (norm_nonneg _).trans hv
  have hh := Real.sq_sqrt (by nlinarith [mul_self_le_mul_self (norm_nonneg v) hv] : 0 ≤ R^2-‖v‖^2)
  let t := Real.sqrt (R^2-‖v‖^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=R^2-‖v‖^2 := hh
  have htr : t ≤ R := by nlinarith [sq_nonneg ‖v‖]
  have hdiff : R-t ≤ ‖v‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (norm_nonneg v)]
  have sqd : ‖sphereChart R v - R • EuclideanSpace.single (0:Fin (k+1)) (1:ℝ)‖^2 =
       (t-R)^2 + ‖v‖^2 := by
    rw [norm_sub_sq_real,chart_on_sphere _ hv,real_inner_smul_right,EuclideanSpace.inner_single_right,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,EuclideanSpace.norm_single,chart_zero]
    simp; dsimp [t] at *; nlinarith [hh]
  nlinarith [sq_nonneg ‖v‖,mul_self_le_mul_self (sub_nonneg.mpr htr) hdiff,
    norm_nonneg (sphereChart R v - R • EuclideanSpace.single (0:Fin (k+1)) (1:ℝ))]

/-- Dot product of the selected tangent direction with a chart position is
exactly its selected grid coordinate, independently of all other coordinates. -/
theorem chart_phase {k : ℕ} (e : Coordinates (k+1) ≃ₗᵢ[ℝ] Coordinates (k+1))
    (R : ℝ) (v : Coordinates k) (j : Fin k) :
    ⟪(2*R) • e (EuclideanSpace.single j.succ (1:ℝ)), e (sphereChart R v)⟫_ℝ = 2*R*v j := by
  rw [real_inner_smul_left,e.inner_map_map,EuclideanSpace.inner_single_left,chart_succ]; simp

end PTZ.R506
