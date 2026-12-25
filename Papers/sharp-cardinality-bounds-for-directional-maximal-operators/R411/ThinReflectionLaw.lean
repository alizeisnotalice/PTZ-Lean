import R411.ThinRandomRank
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def thinReflection {m : ℕ} (u : DVec m) : DVec m ≃ₗᵢ[ℝ] DVec m :=
  (Submodule.span ℝ {u})ᗮ.reflection

lemma thinReflection_formula {m : ℕ} (u x : DVec m) :
    thinReflection u x=x-(2*(inner ℝ u x/‖u‖^2))•u := by
  rw [thinReflection,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  rw [neg_sub]
  congr 1
  rw [← smul_smul]
  norm_cast

/-- Reflections act transitively on each genuine unit sphere. -/
lemma thinReflection_transitive {m : ℕ} (x y : DVec m) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    thinReflection (x-y) x=y := by
  by_cases h : x=y
  · subst y
    simp [thinReflection_formula]
  have hp : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have H : 2*inner ℝ (x-y) x=‖x-y‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hx,hy,real_inner_comm y x]
    ring
  rw [thinReflection_formula]
  have H' : 2*(inner ℝ (x-y) x/‖x-y‖^2)=1 := by
    rw [← mul_div_assoc,H,div_self (by positivity)]
  rw [H',one_smul,sub_sub_cancel]

lemma thinReflection_frame_adjoint {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m)
    (u : DVec k) (x : DVec m) :
    ContinuousLinearMap.adjoint L.toContinuousLinearMap (thinReflection (L u) x)=
      thinReflection u (ContinuousLinearMap.adjoint L.toContinuousLinearMap x) := by
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  change J (thinReflection (L u) x)=thinReflection u (J x)
  rw [thinReflection_formula,thinReflection_formula,map_sub,map_smul,thinFrame_adjoint_left_inverse,L.norm_map]
  have hI : inner ℝ (L u) x=inner ℝ u (J x) := by
    exact (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap u x).symm
  rw [hI]

/-- True measure preservation of simultaneous isometric rotation of every
row, for normalized product ball measure. -/
theorem thinRandomRows_rotation_preserving {r m : ℕ} (L : DVec m ≃ₗᵢ[ℝ] DVec m) :
    MeasurePreserving (fun w : Fin r→DVec m=>fun i=>L (w i)) (thinRandomRowsMeasure r m) (thinRandomRowsMeasure r m) := by
  let μ := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
  let A := thinRandomRowsBall r m
  let R (w : Fin r→DVec m) := fun i=>L (w i)
  have hR : MeasurePreserving R μ μ := by
    exact measurePreserving_pi _ _ (fun _=>L.measurePreserving)
  have hA : MeasurableSet A := (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_ball))
  have hpre : R ⁻¹' A=A := by
    ext z
    simp only [mem_preimage,A,thinRandomRowsBall,mem_univ_pi,mem_ball,dist_zero_right,R,L.norm_map]
  have hR' := hR.restrict_preimage hA
  rw [hpre] at hR'
  refine ⟨hR.measurable,?_⟩
  change Measure.map R ((μ A)⁻¹ • μ.restrict A)=(μ A)⁻¹ • μ.restrict A
  rw [Measure.map_smul,hR'.map_eq]

end
end R411
