import R369.ActualMaximizer
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

def dualMass (m:ι→𝕜) (u v:ι→ℝ):ℝ:=geoMass (fun i=>‖m i‖) u v

lemma dual_le_factor (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) {u v:ι→ℝ}
    (hu:u∈momentHull (𝕜:=𝕜) φ) (hv:v∈momentHull (𝕜:=𝕜) ψ)
    (α β:ι→𝕜) (h:∀ i,α i*star (β i)=m i):
    dualMass m u v ≤ max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i):=by
  let A:=fun i=>‖α i‖*Real.sqrt (u i)
  let B:=fun i=>‖β i‖*Real.sqrt (v i)
  let M:=max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i)
  have hM:0≤M:=(besselBound_nonneg _).trans (le_max_left _ _)
  have he:dualMass m u v=∑ i,A i*B i:=by
    unfold dualMass geoMass
    apply sum_congr rfl
    intro i _
    change ‖m i‖*Real.sqrt (u i)*Real.sqrt (v i)=A i*B i
    rw [←h i,norm_mul,norm_star]
    dsimp [A,B];ring
  have hA:∑ i,A i^2≤M:=by
    simp only [A,mul_pow]
    simp_rw [Real.sq_sqrt (momentHull_nonneg (𝕜:=𝕜) φ hu _)]
    exact (weighted_moment_sup_bound φ α hu).trans (le_max_left _ _)
  have hB:∑ i,B i^2≤M:=by
    simp only [B,mul_pow]
    simp_rw [Real.sq_sqrt (momentHull_nonneg (𝕜:=𝕜) ψ hv _)]
    exact (weighted_moment_sup_bound ψ β hv).trans (le_max_right _ _)
  have hP:(∑ i,A i^2)*(∑ i,B i^2)≤M^2:=by rw [pow_two];exact mul_le_mul hA hB (sum_nonneg (fun _ _=>sq_nonneg _)) hM
  have hCS:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) A B
  rw [he]
  exact (sq_le_sq₀ (sum_nonneg (fun i _=>by unfold A B;positivity)) hM).mp (hCS.trans hP)

theorem dual_le_cost (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) {u v:ι→ℝ}
    (hu:u∈momentHull (𝕜:=𝕜) φ) (hv:v∈momentHull (𝕜:=𝕜) ψ):
    dualMass m u v≤rescalingCost m ψ φ:=by
  apply le_csInf (factorCost_nonempty m ψ φ)
  rintro z ⟨α,β,h,rfl⟩
  exact dual_le_factor m ψ φ hu hv α β h

lemma regWeights_factors (m:ι→𝕜) {ε:ℝ} (hε:0<ε) {u v:ι→ℝ}
    (hu0:∀ i,0≤u i) (hv0:∀ i,0≤v i):
    ∃ α β:ι→𝕜,(∀ i,α i*star (β i)=m i) ∧
      (∀ i,‖α i‖^2=regWeight (fun j=>‖m j‖) ε u v i) ∧
      (∀ i,‖β i‖^2=regWeight (fun j=>‖m j‖) ε v u i):=by
  let t:=regWeight (fun j=>‖m j‖) ε u v
  let s:=regWeight (fun j=>‖m j‖) ε v u
  let α:=fun i=>(Real.sqrt (t i):𝕜)
  let β:=fun i=>star (m i)/α i
  have ht (i:ι):0≤t i:=regWeight_nonneg (fun _=>norm_nonneg _) _ _ _ _
  have ha (i:ι):‖α i‖^2=t i:=by
    unfold α
    rw [RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]
  refine ⟨α,β,?_,ha,?_⟩
  · intro i
    by_cases hm:m i=0
    · simp [β,hm]
    · have htpos:0<t i:=regWeight_pos hε hu0 hv0 i (norm_pos_iff.mpr hm)
      have hα:α i≠0:=by unfold α;exact_mod_cast (Real.sqrt_pos.mpr htpos).ne'
      have hStar:star (α i)=α i:=by simp [α]
      rw [show β i=star (m i)/α i from rfl,star_div₀,star_star,hStar]
      field_simp [hα]
  · intro i
    change ‖β i‖^2=s i
    by_cases hm:m i=0
    · simp [β,s,regWeight,hm]
    · have htpos:0<t i:=regWeight_pos hε hu0 hv0 i (norm_pos_iff.mpr hm)
      unfold β
      rw [norm_div,norm_star,div_pow,ha i]
      exact (div_eq_iff htpos.ne').mpr (by
        rw [mul_comm]
        exact (regWeight_balance (r:=fun j=>‖m j‖) hε hu0 hv0 i).symm)

lemma sqrt_sum_upper {x y:ℝ} (hx:0≤x) (hy:0≤y):
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y:=by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg hx hy)]
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

lemma regMass_error (r:ι→ℝ) (hr:∀ i,0≤r i) {ε:ℝ} (hε:0≤ε) (hε1:ε≤1)
    {U V u v:ι→ℝ} (hu:∀ i,0≤u i) (hv:∀ i,0≤v i)
    (hU:∀ i,u i≤U i^2) (hV:∀ i,v i≤V i^2) (hUn:∀ i,0≤U i) (hVn:∀ i,0≤V i):
    regMass r ε u v≤geoMass r u v+Real.sqrt ε*∑ i,r i*(U i+V i+1):=by
  unfold regMass geoMass
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h1:Real.sqrt (u i+ε)≤Real.sqrt (u i)+Real.sqrt ε:=sqrt_sum_upper (hu i) hε
  have h2:Real.sqrt (v i+ε)≤Real.sqrt (v i)+Real.sqrt ε:=sqrt_sum_upper (hv i) hε
  have hu':Real.sqrt (u i)≤U i:=by simpa [Real.sqrt_sq (hUn i)] using Real.sqrt_le_sqrt (hU i)
  have hv':Real.sqrt (v i)≤V i:=by simpa [Real.sqrt_sq (hVn i)] using Real.sqrt_le_sqrt (hV i)
  have hε':Real.sqrt ε≤1:=by simpa using Real.sqrt_le_sqrt hε1
  calc
    _≤r i*(Real.sqrt (u i)+Real.sqrt ε)*(Real.sqrt (v i)+Real.sqrt ε):=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (hr i)) h2 (Real.sqrt_nonneg _) (mul_nonneg (hr i) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _=r i*Real.sqrt (u i)*Real.sqrt (v i)+Real.sqrt ε*(r i*(Real.sqrt (u i)+Real.sqrt (v i)+Real.sqrt ε)):=by ring
    _≤_:=add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (hr i)) (Real.sqrt_nonneg _)) _


lemma regMass_maximizer (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (ε:ℝ):
    ∃ u∈momentHull (𝕜:=𝕜) φ,∃ v∈momentHull (𝕜:=𝕜) ψ,
      ∀ u'∈momentHull (𝕜:=𝕜) φ,∀ v'∈momentHull (𝕜:=𝕜) ψ,
        regMass (fun i=>‖m i‖) ε u' v'≤regMass (fun i=>‖m i‖) ε u v:=
  regMass_maximizer_generic (fun i=>‖m i‖) ε _ _ (momentHull_compact (𝕜:=𝕜) φ)
    (momentHull_compact (𝕜:=𝕜) ψ) (momentHull_nonempty (𝕜:=𝕜) φ) (momentHull_nonempty (𝕜:=𝕜) ψ)

lemma regMass_cost_upper (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) {ε:ℝ} (hε:0<ε)
    {u v:ι→ℝ} (hu:u∈momentHull (𝕜:=𝕜) φ) (hv:v∈momentHull (𝕜:=𝕜) ψ)
    (hMax:∀ u'∈momentHull (𝕜:=𝕜) φ,∀ v'∈momentHull (𝕜:=𝕜) ψ,
      regMass (fun i=>‖m i‖) ε u' v'≤regMass (fun i=>‖m i‖) ε u v):
    rescalingCost m ψ φ≤regMass (fun i=>‖m i‖) ε u v:=by
  let r:=fun i=>‖m i‖
  have hu0:=momentHull_nonneg (𝕜:=𝕜) φ hu
  have hv0:=momentHull_nonneg (𝕜:=𝕜) ψ hv
  obtain ⟨α,β,hfac,hα,hβ⟩:=regWeights_factors m hε hu0 hv0
  have hAA:besselBound (𝕜:=𝕜) (fun i=>α i • φ i)≤regMass r ε u v:=by
    apply besselBound_le
    intro x hx
    rw [weighted_moment_scale]
    simp only [hα]
    exact regWeight_max_cost (fun i=>norm_nonneg _) hε (momentHull_convex φ) hu hu0 hv0
      (fun u' hu'=>hMax u' hu' _ hv) (moment_mem_hull φ hx)
  have hBB:besselBound (𝕜:=𝕜) (fun i=>β i • ψ i)≤regMass r ε u v:=by
    apply besselBound_le
    intro x hx
    rw [weighted_moment_scale]
    simp only [hβ]
    rw [regMass_symm r ε u v]
    apply regWeight_max_cost (fun i=>norm_nonneg _) hε (momentHull_convex ψ) hv hv0 hu0 _ (moment_mem_hull ψ hx)
    intro v' hv'
    rw [regMass_symm r ε v' u,regMass_symm r ε v u]
    exact hMax _ hu _ hv'
  exact (rescalingCost_le_factor m ψ φ α β hfac).trans (max_le hAA hBB)

/-- Actual finite-dimensional moment-hull duality, valid for all finite
families (including zero symbols and zero vectors), not a Sion axiom. -/
theorem actual_dual (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    ∃ u∈momentHull (𝕜:=𝕜) φ,∃ v∈momentHull (𝕜:=𝕜) ψ,
      rescalingCost m ψ φ=dualMass m u v ∧
      ∀ u'∈momentHull (𝕜:=𝕜) φ,∀ v'∈momentHull (𝕜:=𝕜) ψ,
        dualMass m u' v'≤dualMass m u v:=by
  obtain ⟨u,hu,v,hv,hMax⟩:=regMass_maximizer m ψ φ 0
  have hEq (u v:ι→ℝ):regMass (fun i=>‖m i‖) 0 u v=dualMass m u v:=by simp [regMass,dualMass]
  simp_rw [hEq] at hMax
  refine ⟨u,hu,v,hv,le_antisymm ?_ (dual_le_cost m ψ φ hu hv),hMax⟩
  apply le_of_forall_pos_le_add
  intro η hη
  let H:=∑ i,‖m i‖*(‖φ i‖+‖ψ i‖+1)
  have hH:0≤H:=sum_nonneg (fun i _=>by positivity)
  let a:=min 1 (η/(H+1))
  have ha:0<a:=lt_min zero_lt_one (div_pos hη (by linarith))
  have ha1:a≤1:=min_le_left _ _
  let ε:=a^2
  have hε:0<ε:=sq_pos_of_pos ha
  have hε1:ε≤1:=by unfold ε;nlinarith
  obtain ⟨u',hu',v',hv',hMax'⟩:=regMass_maximizer m ψ φ ε
  have hErr:=regMass_error (fun i=>‖m i‖) (fun _=>norm_nonneg _) hε.le hε1
    (momentHull_nonneg (𝕜:=𝕜) φ hu') (momentHull_nonneg (𝕜:=𝕜) ψ hv')
    (momentHull_coord_bound (𝕜:=𝕜) φ hu') (momentHull_coord_bound (𝕜:=𝕜) ψ hv') (fun i=>norm_nonneg _) (fun i=>norm_nonneg _)
  have hSmall:Real.sqrt ε*H≤η:=by
    rw [show Real.sqrt ε=a from Real.sqrt_sq ha.le]
    have hA:a≤η/(H+1):=min_le_right _ _
    have hB:a*(H+1)≤η:=(le_div_iff₀ (by linarith)).mp hA
    nlinarith
  calc
    _≤regMass (fun i=>‖m i‖) ε u' v':=regMass_cost_upper m ψ φ hε hu' hv' hMax'
    _≤dualMass m u' v'+Real.sqrt ε*H:=hErr
    _≤dualMass m u v+η:=add_le_add (hMax _ hu' _ hv') hSmall

end
end R369.Actual
