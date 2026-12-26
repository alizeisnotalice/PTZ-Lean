import R369.ActualSharpness
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]

def exactSphereHull {d:ℕ} (f:ι→Euc 𝕜 d):Set (ι→ℝ):=
  convexHull ℝ (momentVector (𝕜:=𝕜) f '' sphere 0 1)

def tupleMoment {d:ℕ} (f:ι→Euc 𝕜 d) (X:Fin d→Euc 𝕜 d):ι→ℝ:=
  fun i=>∑ j,‖inner 𝕜 (X j) (f i)‖^2

def tupleEnergy {d:ℕ} (X:Fin d→Euc 𝕜 d):ℝ:=∑ j,‖X j‖^2

lemma fixed_tuple_compact (d:ℕ):
    IsCompact {X:Fin d→Euc 𝕜 d|tupleEnergy X≤1}:=by
  have hC:Continuous (tupleEnergy (𝕜:=𝕜) (d:=d)):=continuous_finset_sum _ (fun j _=>(continuous_apply j).norm.pow 2)
  have hClosed:IsClosed {X:Fin d→Euc 𝕜 d|tupleEnergy X≤1}:=isClosed_Iic.preimage hC
  have hComp:IsCompact (Set.pi univ (fun _:Fin d=>closedBall (0:Euc 𝕜 d) 1)):=isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  apply hComp.of_isClosed_subset hClosed
  intro X hX j _
  rw [mem_closedBall,dist_zero_right]
  have hJ:‖X j‖^2≤tupleEnergy X:=single_le_sum (f:=fun j=>‖X j‖^2) (fun _ _=>sq_nonneg _) (mem_univ j)
  nlinarith [show tupleEnergy X≤1 from hX,norm_nonneg (X j)]

lemma tupleMoment_continuous {d:ℕ} (f:ι→Euc 𝕜 d):Continuous (tupleMoment f):=
  continuous_pi (fun i=>continuous_finset_sum _ (fun j _=>(((innerSL 𝕜 (f i)).continuous.comp (continuous_apply j)).norm.pow 2).congr (fun x=>by change ‖inner 𝕜 (f i) (x j)‖^2=‖inner 𝕜 (x j) (f i)‖^2;rw [norm_inner_symm])))

lemma covariance_fixed_tuple {d:ℕ} {J:Type} [Fintype J] (X:J→Euc 𝕜 d):
    ∃ Y:Fin d→Euc 𝕜 d,tupleEnergy Y=∑ j,‖X j‖^2 ∧
      ∀ x:Euc 𝕜 d,∑ j,‖inner 𝕜 (Y j) x‖^2=∑ j,‖inner 𝕜 (X j) x‖^2:=by
  obtain ⟨L,hAdj,hSq⟩:=covariance_square_root X
  let Y:=fun j:Fin d=>L (basisAxis (𝕜:=𝕜) d j)
  have hCoord (x:Euc 𝕜 d) (j:Fin d):‖inner 𝕜 (Y j) x‖=‖L x j‖:=by
    unfold Y
    rw [←LinearMap.adjoint_inner_right L,hAdj,norm_inner_symm,basisAxis_inner,norm_star]
  have hY (x:Euc 𝕜 d):∑ j,‖inner 𝕜 (Y j) x‖^2=∑ j,‖inner 𝕜 (X j) x‖^2:=by
    simp_rw [hCoord]
    rw [←show ‖L x‖^2=∑ j,‖L x j‖^2 from by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))],hSq]
  refine ⟨Y,?_,hY⟩
  unfold tupleEnergy
  calc
    _=∑ j:Fin d,∑ k:Fin d,‖inner 𝕜 (Y j) (basisAxis (𝕜:=𝕜) d k)‖^2:=by
      apply sum_congr rfl;intro j _
      simp_rw [basisAxis_inner,norm_star]
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    _=∑ k:Fin d,∑ j:J,‖inner 𝕜 (X j) (basisAxis (𝕜:=𝕜) d k)‖^2:=by rw [sum_comm];simp_rw [hY]
    _=∑ j:J,‖X j‖^2:=by
      rw [sum_comm]
      apply sum_congr rfl;intro j _
      simp_rw [basisAxis_inner,norm_star]
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]

/-- Genuine closed moment hull is contained in the image of compact
fixed-size tuples of total energy at most one. -/
lemma hull_fixed_tuple {d:ℕ} (f:ι→Euc 𝕜 d) {u:ι→ℝ}
    (hu:u∈momentHull (𝕜:=𝕜) f):
    ∃ X:Fin d→Euc 𝕜 d,tupleEnergy X≤1 ∧ tupleMoment f X=u:=by
  let S:={X:Fin d→Euc 𝕜 d|tupleEnergy X≤1}
  have hComp:IsCompact (tupleMoment f '' S):=(fixed_tuple_compact d).image (tupleMoment_continuous f)
  have hHull:momentHull (𝕜:=𝕜) f⊆tupleMoment f '' S:=by
    apply closure_minimal _ hComp.isClosed
    intro v hv
    obtain ⟨J,hJ,X,hX,hvX⟩:=convexMoment_covariance f hv
    obtain ⟨Y,hY,hE⟩:=covariance_fixed_tuple X
    exact ⟨Y,by change tupleEnergy Y≤1;rw [hY];exact hX,funext fun i=>(hE (f i)).trans (hvX i).symm⟩
  exact hHull hu

lemma tuple_energy_one_mem {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d)
    (X:Fin d→Euc 𝕜 d) (hX:tupleEnergy X=1):
    tupleMoment f X∈exactSphereHull f:=by
  let w:=fun j:Fin d=>‖X j‖^2
  let z:=fun j:Fin d=>if X j=0 then basisAxis (𝕜:=𝕜) d ⟨0,hd⟩ else (‖X j‖:𝕜)⁻¹ • X j
  have hz (j:Fin d):‖z j‖=1:=by
    unfold z
    split_ifs with h
    · exact basisAxis_norm _
    · rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  unfold exactSphereHull
  apply mem_convexHull_of_exists_fintype w (fun j=>momentVector (𝕜:=𝕜) f (z j))
    (fun j=>sq_nonneg _) hX
  · intro j
    exact ⟨z j,by rw [mem_sphere,dist_zero_right,hz],rfl⟩
  · funext i
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,tupleMoment,momentVector,w]
    apply sum_congr rfl;intro j _
    unfold z
    split_ifs with h
    · simp [h]
    · rw [inner_smul_right,norm_mul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),norm_inner_symm (f i) (X j),mul_pow]
      field_simp [norm_ne_zero_iff.mpr h]

/-- A point of the true closed ball moment hull is componentwise dominated
by a point of the original convex hull of unit-sphere moments. -/
lemma sphere_hull_domination {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d) {u:ι→ℝ}
    (hu:u∈momentHull (𝕜:=𝕜) f):
    ∃ v∈exactSphereHull f,∀ i,u i≤v i:=by
  obtain ⟨X,hX,hEq⟩:=hull_fixed_tuple f hu
  let a:=tupleEnergy X
  have ha0:0≤a:=sum_nonneg (fun _ _=>sq_nonneg _)
  by_cases ha:a=0
  · let z:=basisAxis (𝕜:=𝕜) d ⟨0,hd⟩
    refine ⟨momentVector (𝕜:=𝕜) f z,subset_convexHull ℝ _ ⟨z,by rw [mem_sphere,dist_zero_right,basisAxis_norm],rfl⟩,?_⟩
    have hZ (j:Fin d):X j=0:=by
      have H:‖X j‖^2≤a:=single_le_sum (f:=fun j=>‖X j‖^2) (fun _ _=>sq_nonneg _) (mem_univ j)
      rw [ha] at H
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (X j)])
    intro i
    rw [←hEq]
    simp only [tupleMoment,hZ,inner_zero_left,norm_zero,zero_pow (by norm_num:2≠0),sum_const_zero]
    exact momentVector_nonneg _ _ _
  have ha':0<a:=lt_of_le_of_ne ha0 (Ne.symm ha)
  let Y:=fun j:Fin d=>(Real.sqrt a:𝕜)⁻¹ • X j
  have hScale:‖(Real.sqrt a:𝕜)⁻¹‖^2=a⁻¹:=by
    rw [norm_inv,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt ha0]
  have hY:tupleEnergy Y=1:=by
    unfold tupleEnergy Y
    simp_rw [norm_smul,mul_pow,hScale,←mul_sum]
    exact inv_mul_cancel₀ ha
  refine ⟨tupleMoment f Y,tuple_energy_one_mem hd f Y hY,?_⟩
  intro i
  rw [←hEq]
  unfold tupleMoment Y
  simp_rw [inner_smul_left,norm_mul,RCLike.norm_conj,mul_pow,hScale,←mul_sum]
  have hS:0≤∑ j:Fin d,‖inner 𝕜 (X j) (f i)‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  exact le_mul_of_one_le_left hS ((one_le_inv₀ ha').mpr hX)

theorem actual_sphere_dual {p q:ℕ} (hp:0<p) (hq:0<q)
    (m:ι→𝕜) (ψ:ι→Euc 𝕜 p) (φ:ι→Euc 𝕜 q):
    ∃ u∈exactSphereHull φ,∃ v∈exactSphereHull ψ,
      rescalingCost m ψ φ=dualMass m u v ∧
      ∀ u'∈exactSphereHull φ,∀ v'∈exactSphereHull ψ,dualMass m u' v'≤dualMass m u v:=by
  have hSub {d:ℕ} (f:ι→Euc 𝕜 d):exactSphereHull f⊆momentHull (𝕜:=𝕜) f:=by
    unfold exactSphereHull momentHull
    exact (convexHull_mono (image_mono sphere_subset_closedBall)).trans subset_closure
  obtain ⟨u,hu,v,hv,hEq,hMax⟩:=actual_dual m ψ φ
  obtain ⟨U,hU,hUle⟩:=sphere_hull_domination hq φ hu
  obtain ⟨V,hV,hVle⟩:=sphere_hull_domination hp ψ hv
  have hL:dualMass m u v≤dualMass m U V:=by
    unfold dualMass geoMass
    apply sum_le_sum;intro i _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hUle i)) (norm_nonneg _))
      (Real.sqrt_le_sqrt (hVle i)) (Real.sqrt_nonneg _) (by positivity)
  have hR:dualMass m U V≤dualMass m u v:=hMax _ (hSub φ hU) _ (hSub ψ hV)
  refine ⟨U,hU,V,hV,hEq.trans (le_antisymm hL hR),?_⟩
  intro u' hu' v' hv'
  exact (hMax _ (hSub φ hu') _ (hSub ψ hv')).trans hL

end
end R369.Actual
