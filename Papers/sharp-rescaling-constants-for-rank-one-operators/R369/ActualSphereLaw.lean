import R369.ActualGaussRadial
import R356.ActualScalarUpper
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- True norm of an orthogonal coordinate projection of the genuine
probability sphere. -/
def angularProjectionMean {a d:ℕ} (I:Fin a↪Fin d):ℝ:=
  ∫ u:UnitSphere d,‖gaussProjection I u.1‖ ∂sphereProb d

theorem angularProjection_formula {a d:ℕ} (hd:0<d) (I:Fin a↪Fin d):
    angularProjectionMean I=gaussExpectedNorm a/gaussExpectedNorm d:=by
  have hM:=gaussProjection_measure I
  have hI:Integrable (fun x=>‖gaussProjection I x‖) (gaussCoeff d):=
    (hM.integrable_comp continuous_norm.aestronglyMeasurable).mpr (gaussCoeff_norm_integrable a)
  have hHom (r:ℝ) (hr:0<r) (x:Space d):‖gaussProjection I (r • x)‖=r*‖gaussProjection I x‖:=by
    have he:gaussProjection I (r • x)=r • gaussProjection I x:=by
      apply PiLp.ext;intro i;rfl
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have h:=gauss_hom_expectation hd hI hHom
  have hG:(∫ x,‖gaussProjection I x‖ ∂gaussCoeff d)=gaussExpectedNorm a:=by
    unfold gaussExpectedNorm
    rw [←hM.map_eq,integral_map hM.measurable.aemeasurable continuous_norm.aestronglyMeasurable]
  rw [hG] at h
  exact (eq_div_iff (gaussExpectedNorm_pos hd).ne').mpr (by rw [mul_comm];exact h.symm)

def prefixOne (d:ℕ) (hd:0<d):Fin 1↪Fin d:=Fin.castLEEmb hd
def prefixTwo (d:ℕ) (hd:2≤d):Fin 2↪Fin d:=Fin.castLEEmb hd

lemma prefixOne_norm {d:ℕ} (hd:0<d) (x:Space d):
    ‖gaussProjection (prefixOne d hd) x‖=|x ⟨0,hd⟩|:=by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one,gaussProjection_apply,prefixOne,Fin.castLEEmb_apply,Real.norm_eq_abs,sq_abs]
  exact Real.sqrt_sq_eq_abs _

lemma prefixTwo_norm {d:ℕ} (hd:2≤d) (x:Space d):
    ‖gaussProjection (prefixTwo d hd) x‖=Real.sqrt ((x ⟨0,by omega⟩)^2+(x ⟨1,by omega⟩)^2):=by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two,gaussProjection_apply,prefixTwo,Fin.castLEEmb_apply,Real.norm_eq_abs,sq_abs]
  rfl

lemma sphere_real_coord_law {d:ℕ} (hd:0<d) (v:Space d) (hv:‖v‖=1) (f:ℝ→ℝ):
    (∫ u:UnitSphere d,f ⟪v,u.1⟫_ℝ ∂sphereProb d)=
      ∫ u:UnitSphere d,f (u.1 ⟨0,hd⟩) ∂sphereProb d:=by
  let i:Fin d:=⟨0,hd⟩
  let u:UnitSphere d:=⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨O,hO⟩:=sphere_axis_to_point i u
  have H:=(sphereProb_invariant O).integral_comp (sphereIsometry O).measurableEmbedding
    (fun u:UnitSphere d=>f ⟪v,u.1⟫_ℝ)
  change (∫ u:UnitSphere d,f ⟪v,O u.1⟫_ℝ ∂sphereProb d)=_ at H
  have hI (u:UnitSphere d):⟪v,O u.1⟫_ℝ=u.1 i:=by
    rw [←show O (sphereAxis i)=v from hO,O.inner_map_map,real_inner_comm,sphereAxis_inner]
  simp_rw [hI] at H
  exact H.symm

lemma sphere_scalar_second {d:ℕ} (hd:0<d) (v:Space d):
    (∫ u:UnitSphere d,⟪v,u.1⟫_ℝ^2 ∂sphereProb d)=‖v‖^2/(d:ℝ):=by
  by_cases hv:v=0
  · subst v;simp
  let w:=‖v‖⁻¹ • v
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he:‖v‖ • w=v:=by unfold w;rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hL:=sphere_real_coord_law hd w hw (fun x=>x^2)
  have hC:(∫ u:UnitSphere d,(u.1 ⟨0,hd⟩)^2 ∂sphereProb d)=(d:ℝ)⁻¹:=by
    simpa [pow_two] using sphere_coord_pair_moment hd ⟨0,hd⟩ ⟨0,hd⟩
  change (∫ u:UnitSphere d,⟪w,u.1⟫_ℝ^2 ∂sphereProb d)=_ at hL
  rw [hC] at hL
  conv_lhs => rw [←he]
  simp_rw [real_inner_smul_left,mul_pow]
  rw [integral_const_mul,hL,div_eq_mul_inv]

lemma sphere_scalar_first {d:ℕ} (hd:0<d) (v:Space d):
    (∫ u:UnitSphere d,|⟪v,u.1⟫_ℝ| ∂sphereProb d)=
      angularProjectionMean (prefixOne d hd)*‖v‖:=by
  by_cases hv:v=0
  · subst v;simp
  let w:=‖v‖⁻¹ • v
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he:‖v‖ • w=v:=by unfold w;rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hL:=sphere_real_coord_law hd w hw abs
  change (∫ u:UnitSphere d,|⟪w,u.1⟫_ℝ| ∂sphereProb d)=_ at hL
  have hC:(∫ u:UnitSphere d,|u.1 ⟨0,hd⟩| ∂sphereProb d)=angularProjectionMean (prefixOne d hd):=by
    unfold angularProjectionMean
    simp_rw [prefixOne_norm hd]
  rw [hC] at hL
  conv_lhs=>rw [←he]
  simp_rw [real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [integral_const_mul,hL,mul_comm]

end
end R369.Actual
