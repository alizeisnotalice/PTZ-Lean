import R369.ActualAmplification
import R369.ActualSeries
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {ι:Type*} [Fintype ι]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Convex combinations of actual rank-one moments give genuine finite
Hilbert tuples. No density-matrix or spectral premise is used. -/
lemma convex_moment_tuple (f:ι→E) {u:ι→ℝ}
    (hu:u∈convexHull ℝ (momentVector (𝕜:=ℂ) f '' closedBall 0 1)):
    ∃ (J:Type) (_:Fintype J) (X:J→E), (∑ j,‖X j‖^2)≤1 ∧ ampMoment f X=u:=by
  obtain ⟨J,hJ,w,z,hw,hw1,hz,he⟩:=mem_convexHull_iff_exists_fintype.mp hu
  choose v hv hvEq using hz
  let X:=fun j:J=>(Real.sqrt (w j):ℂ) • v j
  refine ⟨J,hJ,X,?_,?_⟩
  · rw [←hw1]
    apply sum_le_sum
    intro j _
    have hv1:‖v j‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp (hv j)
    unfold X
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw j)]
    exact mul_le_of_le_one_right (hw j) (pow_le_one₀ (norm_nonneg _) hv1)
  · funext i
    have H:=congrFun he i
    rw [←H]
    unfold ampMoment
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,←hvEq]
    apply sum_congr rfl;intro j _
    unfold X momentVector
    rw [inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw j)]

lemma convex_pair_le_cb (m:ι→ℂ) (ψ:ι→E) (φ:ι→F) {u v:ι→ℝ}
    (hu:u∈convexHull ℝ (momentVector (𝕜:=ℂ) φ '' closedBall 0 1))
    (hv:v∈convexHull ℝ (momentVector (𝕜:=ℂ) ψ '' closedBall 0 1)):
    dualMass m u v≤finiteCB m ψ φ:=by
  obtain ⟨J,hJ,Y,hY,hu'⟩:=convex_moment_tuple φ hu
  obtain ⟨L,hL,X,hX,hv'⟩:=convex_moment_tuple ψ hv
  let X':J⊕L→E:=Sum.elim (fun _=>0) X
  let Y':J⊕L→F:=Sum.elim Y (fun _=>0)
  have hX':∑ j,‖X' j‖^2≤1:=by rw [Fintype.sum_sum_type];simpa [X'] using hX
  have hY':∑ j,‖Y' j‖^2≤1:=by rw [Fintype.sum_sum_type];simpa [Y'] using hY
  have hV:ampMoment ψ X'=v:=by
    rw [←hv'];funext i;unfold ampMoment;rw [Fintype.sum_sum_type];simp [X']
  have hU:ampMoment φ Y'=u:=by
    rw [←hu'];funext i;unfold ampMoment;rw [Fintype.sum_sum_type];simp [Y']
  obtain ⟨A,hA,hEq⟩:=amp_pair_attained m ψ φ X' Y'
  rw [hU,hV] at hEq
  rw [←hEq]
  exact le_csSup (ampValues_bddAbove m ψ φ) ⟨J⊕L,inferInstance,A,X',Y',hA,hX',hY',rfl⟩

theorem finiteCB_eq_cost (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):
    finiteCB m ψ φ=rescalingCost m ψ φ:=by
  apply le_antisymm (finiteCB_upper m ψ φ)
  obtain ⟨u,hu,v,hv,hEq,_⟩:=actual_dual m ψ φ
  rw [hEq]
  let U:=convexHull ℝ (momentVector (𝕜:=ℂ) φ '' closedBall 0 1)
  let V:=convexHull ℝ (momentVector (𝕜:=ℂ) ψ '' closedBall 0 1)
  let C:=finiteCB m ψ φ
  have hB1 (v':ι→ℝ) (hv':v'∈V):∀ u'∈closure U,dualMass m u' v'≤C:=by
    let f:=fun u':ι→ℝ=>dualMass m u' v'
    have hC:Continuous f:=by
      unfold f dualMass geoMass
      exact continuous_finset_sum _ (fun i _=>(continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply i))).mul continuous_const)
    have hSub:U⊆f ⁻¹' Iic C:=fun u' hu'=>convex_pair_le_cb m ψ φ hu' hv'
    have H:closure U⊆f ⁻¹' Iic C:=closure_minimal hSub (isClosed_Iic.preimage hC)
    exact fun u' hu'=>H hu'
  have hB2 (u':ι→ℝ) (hu':u'∈closure U):∀ v'∈closure V,dualMass m u' v'≤C:=by
    let f:=fun v':ι→ℝ=>dualMass m u' v'
    have hC:Continuous f:=by
      unfold f dualMass geoMass
      exact continuous_finset_sum _ (fun i _=>continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply i)))
    have hSub:V⊆f ⁻¹' Iic C:=fun v' hv'=>hB1 v' hv' u' hu'
    have H:closure V⊆f ⁻¹' Iic C:=closure_minimal hSub (isClosed_Iic.preimage hC)
    exact fun v' hv'=>H hv'
  change dualMass m u v≤C
  exact hB2 u hu v hv

/-- Complete bounded norm of all finite restrictions of the actual map.
The finite coefficient amplifications occur with independent contractions;
when the norm-convergent infinite map is constructed below these agree
with its full cb norm by zero extension and convergence. -/
def seriesCBFinite (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ s:Finset ℕ,ENNReal.ofReal (finiteCB (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))

theorem seriesCBFinite_eq_cost (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCBFinite m ψ φ=seriesCost m ψ φ:=by
  rw [seriesCost_eq_finiteCostSup]
  simp only [seriesCBFinite,finiteCostSup,finiteCB_eq_cost]

end
end R369.Actual
