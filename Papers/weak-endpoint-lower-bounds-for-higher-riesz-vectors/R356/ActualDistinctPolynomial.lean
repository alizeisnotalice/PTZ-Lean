import R356.ActualHigherL2
import R356.DistinctCoords
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def coordProduct {d:ℕ} (S:Finset (Fin d)) (x:Space d):ℝ:=∏ j∈S,x j
lemma coordProduct_hom {d:ℕ} (S:Finset (Fin d)):SphereHom S.card (coordProduct S):=by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [coordProduct] using (sphereHom_const (d:=d) 1)
  | insert i S hi IH=>
    have he:coordProduct (insert i S)=fun x=>x i*coordProduct S x:=by
      funext x;simp [coordProduct,hi,Finset.prod_insert]
    rw [he,card_insert_of_notMem hi,add_comm]
    exact sphereHom_mul (sphereHom_coord i) IH

lemma coordProduct_partial {d:ℕ} (S:Finset (Fin d)) (i:Fin d):
    spherePartial (coordProduct S) i=if i∈S then coordProduct (S.erase i) else fun _=>0:=by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hE:coordProduct (∅:Finset (Fin d))=fun _=>1:=by funext x;simp [coordProduct]
    rw [hE]
    simp only [Finset.notMem_empty,if_false]
    funext x
    unfold spherePartial
    rw [fderiv_const_apply]
    rfl
  | insert j S hj IH=>
    funext x
    have he:coordProduct (insert j S)=fun x=>x j*coordProduct S x:=by
      funext y;simp [coordProduct,hj,Finset.prod_insert]
    rw [he,spherePartial_mul (sphere_coord_proj_differentiable j x)
      ((coordProduct_hom S).smooth.differentiable (by simp) x),spherePartial_coord,IH]
    by_cases hij:i=j
    · subst j
      simp [hj,erase_insert]
    · have hj':j≠i:=Ne.symm hij
      by_cases hi:i∈S
      · rw [if_neg hj',if_pos hi,if_pos (mem_insert_of_mem hi),erase_insert_of_ne hj']
        simp [coordProduct,Finset.prod_insert (show j∉S.erase i from fun h=>hj (mem_erase.mp h).2)]
      · simp [hj',hi,hij]

lemma coordProduct_harmonic {d:ℕ} (S:Finset (Fin d)):SphereHarmonic S.card (coordProduct S):=by
  refine ⟨coordProduct_hom S,?_⟩
  intro x
  unfold sphereLaplacian
  apply sum_eq_zero
  intro i _
  rw [coordProduct_partial]
  by_cases hi:i∈S
  · rw [if_pos hi,coordProduct_partial,if_neg (notMem_erase i S)]
  · simp [hi,spherePartial]

def actualDistinctPoly {d k:ℕ} (I:Fin k ↪ Fin d) (x:Space d):ℝ:=∏ a:Fin k,x (I a)

lemma actualDistinct_eq_coordProduct {d k:ℕ} (I:Fin k↪Fin d):
    actualDistinctPoly I=coordProduct (univ.map I):=by
  funext x
  simp [coordProduct,actualDistinctPoly,prod_map]

theorem actualDistinct_harmonic {d k:ℕ} (I:Fin k↪Fin d):SphereHarmonic k (actualDistinctPoly I):=by
  rw [actualDistinct_eq_coordProduct]
  simpa using coordProduct_harmonic (univ.map I)

lemma distinct_vector_sq {d k:ℕ} (x:Space d):
    ‖polyVector (actualDistinctPoly (d:=d) (k:=k)) x‖^2=R356.distinctVecSqLen (k:=k) (fun i=>x i):=by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
  unfold R356.distinctVecSqLen
  simp only [polyVector_apply,Real.norm_eq_abs,sq_abs,actualDistinctPoly,R356.distinctCoordPoly]

theorem distinct_vector_bounds {d k:ℕ} (u:UnitSphere d):
    1-(Nat.choose k 2:ℝ)*∑ i:Fin d,(u.1 i)^4≤‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖^2 ∧
      ‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖^2≤1:=by
  rw [distinct_vector_sq]
  exact ⟨R356.distinctVecSqLen_ge_union_bound _ (sphere_coord_sq_sum u),
    R356.distinctVecSqLen_le_one _ (sphere_coord_sq_sum u)⟩

lemma distinct_multiplier_norm_le {d k:ℕ} (hk:0<k) (I:Fin k↪Fin d) (x:Space d):
    ‖harmonicMultiplier k (actualDistinctPoly I) x‖≤1:=by
  by_cases hx:x=0
  · subst x;simp [harmonicMultiplier,harmonic_zero_at_origin hk (actualDistinct_harmonic I).1]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [←he,harmonicMultiplier_norm_polar (actualDistinct_harmonic I).1 (norm_pos_iff.mpr hx)]
    have hB:‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖≤1:=by
      nlinarith [(distinct_vector_bounds (k:=k) u).2,norm_nonneg (polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1)]
    exact (PiLp.norm_apply_le (polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1) I).trans hB

def distinctOperator {d k:ℕ} (hk:0<k) (I:Fin k↪Fin d):L2Space d→L[ℂ]L2Space d:=
  higherScalarCLM k (actualDistinctPoly I) (actualDistinct_harmonic I).1.smooth.continuous (distinct_multiplier_norm_le hk I)

theorem actual_distinct_l2_contraction {d k:ℕ} (hd:0<d) (hk:0<k) (f:L2Space d):
    ∑ I:Fin k↪Fin d,‖distinctOperator hk I f‖^2≤‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u: (Fin k↪Fin d)→L2Space d:=fun i=>frequencyMultiply (harmonicMultiplier k (actualDistinctPoly i))
    (harmonicMultiplier_measurable k (actualDistinct_harmonic i).1.smooth.continuous) (distinct_multiplier_norm_le hk i) F
  have he:∀ i,‖distinctOperator hk i f‖=‖u i‖:=by
    intro i
    rw [←(R493.actualFourierL2 d).norm_map (distinctOperator hk i f)]
    unfold distinctOperator
    rw [higherScalarCLM_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ i,u i x=harmonicMultiplier k (actualDistinctPoly i) x*F x:=by
    rw [ae_all_iff];exact fun i=>frequencyMultiply_ae _ _ _ _
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  have hNZ:∀ᵐ x:Space d ∂volume,x≠0:=by apply ae_iff.mpr;simp
  have hB:∀ᵐ x ∂(volume:Measure (Space d)),∑ i,‖u i x‖^2≤‖F x‖^2:=by
    filter_upwards [hAE,hNZ] with x hx hx0
    simp only [hx,norm_mul,mul_pow,←Finset.sum_mul]
    apply mul_le_of_le_one_left (sq_nonneg _)
    let v:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])⟩
    have he:‖x‖ • v.1=x:=by dsimp [v];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0),one_smul]
    rw [←he]
    simp_rw [harmonicMultiplier_norm_polar (actualDistinct_harmonic _).1 (norm_pos_iff.mpr hx0),sq_abs]
    exact (by simpa [distinct_vector_sq,R356.distinctVecSqLen,R356.distinctCoordPoly,actualDistinctPoly] using (distinct_vector_bounds (k:=k) v).2)
  exact integral_mono_ae (integrable_finset_sum _ (fun i _=>l2_norm_sq_integrable (u i))) (l2_norm_sq_integrable F) hB

end
end R356.Actual
