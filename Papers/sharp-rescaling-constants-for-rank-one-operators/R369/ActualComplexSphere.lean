import R369.ActualSphereLaw
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

abbrev ComplexEuc (d:ℕ):=EuclideanSpace ℂ (Fin d)
local instance complexEucRealInner (d:ℕ):InnerProductSpace ℝ (ComplexEuc d):=
  InnerProductSpace.rclikeToReal ℂ _

lemma complexEuc_finrank (d:ℕ):Module.finrank ℝ (ComplexEuc d)=2*d:=by
  rw [←Module.finrank_mul_finrank ℝ ℂ (ComplexEuc d),Complex.finrank_real_complex,finrank_euclideanSpace_fin]

def complexRealIso (d:ℕ):Space (2*d)≃ₗᵢ[ℝ] ComplexEuc d:=
  ((stdOrthonormalBasis ℝ (ComplexEuc d)).reindex (finCongr (complexEuc_finrank d))).repr.symm

/-- Actual unitary-invariant complex sphere measure obtained from the real
Euclidean probability sphere via a real-linear isometry. -/
def complexSphereDirection (d:ℕ) (u:UnitSphere (2*d)):ComplexEuc d:=complexRealIso d u.1
lemma complexSphereDirection_norm {d:ℕ} (u:UnitSphere (2*d)):‖complexSphereDirection d u‖=1:=by
  rw [complexSphereDirection,(complexRealIso d).norm_map,sphere_unit_norm]
lemma complexSphereDirection_continuous (d:ℕ):Continuous (complexSphereDirection d):=
  (complexRealIso d).continuous.comp continuous_subtype_val

lemma complex_real_inner_re {d:ℕ} (x y:ComplexEuc d):
    inner ℝ x y=(inner ℂ x y).re:=rfl
lemma complex_real_inner_im {d:ℕ} (x y:ComplexEuc d):
    inner ℝ (Complex.I • x) y=(inner ℂ x y).im:=by
  rw [complex_real_inner_re,inner_smul_left]
  simp [Complex.mul_re,Complex.conj_I]

lemma real_frame_isometry {d:ℕ} {i j:Fin d} (hij:i≠j) {x y:Space d}
    (hx:‖x‖=1) (hy:‖y‖=1) (hxy:⟪x,y⟫_ℝ=0):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U (sphereAxis i)=x ∧ U (sphereAxis j)=y := by
  let w:Fin d→Space d:=fun k=>if k=i then x else y
  let s:Set (Fin d):={i,j}
  have hw:Orthonormal ℝ (s.restrict w) := by
    classical
    rw [orthonormal_iff_ite]
    intro a b
    have ha:a.1=i∨a.1=j:=by exact (Set.mem_insert_iff.mp a.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    have hb:b.1=i∨b.1=j:=by exact (Set.mem_insert_iff.mp b.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,ite_true,hab,ite_true,real_inner_self_eq_norm_sq,hx,one_pow]
    · have hab:a≠b:=by intro h;apply hij;rw [←ha,←hb,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,hxy]
    · have hab:a≠b:=by intro h;apply hij;rw [←hb,←ha,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,real_inner_comm x y,hxy]
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,if_neg (Ne.symm hij),hab,ite_true,real_inner_self_eq_norm_sq,hy,one_pow]
  obtain ⟨B,hB⟩:=hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank ℝ (Space d)=Fintype.card (Fin d))
  refine ⟨B.repr.symm,?_,?_⟩
  · unfold sphereAxis
    rw [B.repr_symm_single,hB i (by simp [s])]
    simp [w]
  · unfold sphereAxis
    rw [B.repr_symm_single,hB j (by simp [s])]
    simp [w,Ne.symm hij]

lemma complexSphere_projected_norm_law {d:ℕ} (hd:0<d) (v:ComplexEuc d) (hv:‖v‖=1) (f:ℝ→ℝ):
    (∫ u:UnitSphere (2*d),f ‖inner ℂ v (complexSphereDirection d u)‖ ∂sphereProb (2*d))=
      ∫ u:UnitSphere (2*d),f ‖gaussProjection (prefixTwo (2*d) (by omega)) u.1‖ ∂sphereProb (2*d):=by
  let i:Fin (2*d):=⟨0,by omega⟩
  let j:Fin (2*d):=⟨1,by omega⟩
  have hij:i≠j:=by intro H;have h:=congrArg Fin.val H;norm_num [i,j] at h
  let e:=complexRealIso d
  let a:=e.symm v
  let b:=e.symm (Complex.I • v)
  have ha:‖a‖=1:=by unfold a;rw [e.symm.norm_map,hv]
  have hb:‖b‖=1:=by unfold b;rw [e.symm.norm_map,norm_smul,Complex.norm_I,hv,one_mul]
  have hab:⟪a,b⟫_ℝ=0:=by
    unfold a b
    rw [e.symm.inner_map_map,complex_real_inner_re,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [hv]
  obtain ⟨O,hOi,hOj⟩:=real_frame_isometry hij ha hb hab
  have H:=(sphereProb_invariant O).integral_comp
    (sphereIsometry O).measurableEmbedding
    (fun u:UnitSphere (2*d)=>f ‖inner ℂ v (complexSphereDirection d u)‖)
  change (∫ u:UnitSphere (2*d),f ‖inner ℂ v (e (O u.1))‖ ∂sphereProb (2*d))=_ at H
  have hRe (x:Space (2*d)):(inner ℂ v (e (O x))).re=x i:=by
    rw [←complex_real_inner_re,←e.symm.inner_map_map,e.symm_apply_apply]
    change ⟪a,O x⟫_ℝ=x i
    rw [←hOi,O.inner_map_map,real_inner_comm,sphereAxis_inner]
  have hIm (x:Space (2*d)):(inner ℂ v (e (O x))).im=x j:=by
    rw [←complex_real_inner_im,←e.symm.inner_map_map,e.symm_apply_apply]
    change ⟪b,O x⟫_ℝ=x j
    rw [←hOj,O.inner_map_map,real_inner_comm,sphereAxis_inner]
  have hNorm (x:Space (2*d)):‖inner ℂ v (e (O x))‖=‖gaussProjection (prefixTwo (2*d) (by omega)) x‖:=by
    rw [Complex.norm_def,Complex.normSq_apply, hRe,hIm,prefixTwo_norm]
    congr 1
    dsimp [i,j];ring
  simp_rw [hNorm] at H
  exact H.symm

lemma complexSphere_first {d:ℕ} (hd:0<d) (v:ComplexEuc d):
    (∫ u:UnitSphere (2*d),‖inner ℂ v (complexSphereDirection d u)‖ ∂sphereProb (2*d))=
      angularProjectionMean (prefixTwo (2*d) (by omega))*‖v‖:=by
  by_cases hv:v=0
  · subst v;simp
  let w:=((‖v‖:ℂ)⁻¹) • v
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (norm_pos_iff.mpr hv),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he:(‖v‖:ℂ) • w=v:=by unfold w;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hv),one_smul]
  have hL:=complexSphere_projected_norm_law hd w hw id
  change (∫ u:UnitSphere (2*d),‖inner ℂ w (complexSphereDirection d u)‖ ∂sphereProb (2*d))=
    angularProjectionMean (prefixTwo (2*d) (by omega)) at hL
  conv_lhs=>rw [←he]
  simp_rw [inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [integral_const_mul,hL,mul_comm]

lemma complexSphere_second {d:ℕ} (hd:0<d) (v:ComplexEuc d):
    (∫ u:UnitSphere (2*d),‖inner ℂ v (complexSphereDirection d u)‖^2 ∂sphereProb (2*d))=
      ‖v‖^2/(d:ℝ):=by
  let e:=complexRealIso d
  let a:=e.symm v
  let b:=e.symm (Complex.I • v)
  have ha:‖a‖=‖v‖:=e.symm.norm_map _
  have hb:‖b‖=‖v‖:=by unfold b;rw [e.symm.norm_map,norm_smul,Complex.norm_I,one_mul]
  have hI (u:UnitSphere (2*d)):
      ‖inner ℂ v (complexSphereDirection d u)‖^2=⟪a,u.1⟫_ℝ^2+⟪b,u.1⟫_ℝ^2:=by
    rw [Complex.norm_def,Real.sq_sqrt (Complex.normSq_nonneg _),Complex.normSq_apply]
    unfold a b complexSphereDirection
    rw [←e.inner_map_map (e.symm v) u.1,←e.inner_map_map (e.symm (Complex.I • v)) u.1,
      e.apply_symm_apply,e.apply_symm_apply,complex_real_inner_re,complex_real_inner_im]
    dsimp [e];ring
  simp_rw [hI]
  have hIa:Integrable (fun u:UnitSphere (2*d)=>⟪a,u.1⟫_ℝ^2) (sphereProb (2*d)):=
    probability_sphere_integrable (by omega) (((innerSL ℝ a).continuous.comp continuous_subtype_val).pow 2)
  have hIb:Integrable (fun u:UnitSphere (2*d)=>⟪b,u.1⟫_ℝ^2) (sphereProb (2*d)):=
    probability_sphere_integrable (by omega) (((innerSL ℝ b).continuous.comp continuous_subtype_val).pow 2)
  rw [integral_add hIa hIb,sphere_scalar_second (by omega) a,sphere_scalar_second (by omega) b,ha,hb]
  push_cast
  ring

end
end R369.Actual
