import R369.Constants
namespace R369.Actual
open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable {ι:Type*} [Fintype ι]

/-- Mathlib inner product is linear in the second argument; this is exactly
the manuscript's rank-one term with linearity in its input. -/
def rankOne (m:𝕜) (ψ:E) (φ:F) : E→L[𝕜] F:=
  (innerSL 𝕜 ψ).smulRight (m • φ)

lemma rankOne_apply (m:𝕜) (ψ:E) (φ:F) (x:E):
    rankOne m ψ φ x=(m*inner 𝕜 ψ x) • φ:=by
  simp [rankOne,smul_smul,mul_comm]

theorem rankOne_factorization (m α β:𝕜) (h:α*star β=m) (ψ:E) (φ:F):
    rankOne 1 (β • ψ) (α • φ)=rankOne m ψ φ:=by
  ext x
  simp_rw [rankOne_apply,inner_smul_left,one_mul,smul_smul,←h]
  congr 1
  rw [starRingEnd_apply]
  ring

def momentVector {E:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (f:ι→E) (x:E):ι→ℝ:=fun i=>‖inner 𝕜 (f i) x‖^2

def besselSum (f:ι→E) (x:E):ℝ:=∑ i,momentVector (𝕜:=𝕜) f x i

/-- The unit ball convention includes zero-dimensional spaces and agrees
with the unit sphere supremum whenever a unit vector exists. -/
def besselBound (f:ι→E):ℝ:=sSup (besselSum (𝕜:=𝕜) f '' closedBall 0 1)

def uncondSum (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (x:E) (y:F):ℝ:=
  ∑ i,‖m i‖ * ‖inner 𝕜 (ψ i) x‖ * ‖inner 𝕜 (φ i) y‖

def uncondNorm (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):ℝ:=
  sSup (Set.range fun z:(closedBall (0:E) 1)×(closedBall (0:F) 1)=>uncondSum m ψ φ z.1.1 z.2.1)

def rescalingCost (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):ℝ:=
  sInf {M:ℝ|∃ α β:ι→𝕜,(∀ i,α i*star (β i)=m i) ∧
    M=max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i)}

lemma momentVector_nonneg (f:ι→E) (x:E) (i:ι):0 ≤ momentVector (𝕜:=𝕜) f x i:=sq_nonneg _
lemma momentVector_continuous (f:ι→E):Continuous (momentVector (𝕜:=𝕜) f):=
  continuous_pi (fun i=>((innerSL 𝕜 (f i)).continuous.norm.pow 2))
lemma besselSum_nonneg (f:ι→E) (x:E):0≤besselSum (𝕜:=𝕜) f x:=
  sum_nonneg (fun i _=>momentVector_nonneg f x i)
lemma besselSum_le (f:ι→E) {x:E} (hx:‖x‖≤1):
    besselSum (𝕜:=𝕜) f x≤∑ i,‖f i‖^2:=by
  apply sum_le_sum
  intro i _
  unfold momentVector
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg (f i)))

lemma besselSet_bddAbove (f:ι→E):BddAbove (besselSum (𝕜:=𝕜) f '' closedBall 0 1):=
  ⟨∑ i,‖f i‖^2,fun z hz=>by obtain ⟨x,hx,rfl⟩:=hz;exact besselSum_le f (by simpa [mem_closedBall,dist_zero_right] using hx)⟩
lemma besselSet_nonempty (f:ι→E):(besselSum (𝕜:=𝕜) f '' closedBall 0 1).Nonempty:=
  ⟨besselSum f 0,0,by simp,rfl⟩
lemma besselBound_nonneg (f:ι→E):0≤besselBound (𝕜:=𝕜) f:=
  (besselSum_nonneg f (0:E)).trans (le_csSup (besselSet_bddAbove f) ⟨0,by simp,rfl⟩)
lemma besselSum_le_bound (f:ι→E) {x:E} (hx:‖x‖≤1):besselSum (𝕜:=𝕜) f x≤besselBound (𝕜:=𝕜) f:=
  le_csSup (besselSet_bddAbove f) ⟨x,by simpa [mem_closedBall,dist_zero_right] using hx,rfl⟩
lemma besselBound_le (f:ι→E) {M:ℝ} (h:∀ x:E,‖x‖≤1→besselSum (𝕜:=𝕜) f x≤M):
    besselBound (𝕜:=𝕜) f≤M:=by
  apply csSup_le (besselSet_nonempty f)
  rintro z ⟨x,hx,rfl⟩
  exact h x (by simpa [mem_closedBall,dist_zero_right] using hx)

lemma uncondSum_nonneg (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (x:E) (y:F):
    0≤uncondSum m ψ φ x y:=sum_nonneg (fun _ _=>by positivity)
lemma uncondSet_bddAbove (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    BddAbove (Set.range fun z:(closedBall (0:E) 1)×(closedBall (0:F) 1)=>uncondSum m ψ φ z.1.1 z.2.1):=by
  refine ⟨∑ i,‖m i‖*‖ψ i‖*‖φ i‖,?_⟩
  rintro z ⟨x,rfl⟩
  have hx:‖x.1.1‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp x.1.2
  have hy:‖x.2.1‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp x.2.2
  apply sum_le_sum
  intro i _
  have h1:‖inner 𝕜 (ψ i) x.1.1‖≤‖ψ i‖:=(norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h2:‖inner 𝕜 (φ i) x.2.1‖≤‖φ i‖:=(norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)

lemma uncondSet_nonempty (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    (Set.range fun z:(closedBall (0:E) 1)×(closedBall (0:F) 1)=>uncondSum m ψ φ z.1.1 z.2.1).Nonempty:=
  ⟨_,⟨⟨0,by simp⟩,⟨0,by simp⟩⟩,rfl⟩
lemma uncondNorm_nonneg (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    0≤uncondNorm m ψ φ:=
  (uncondSum_nonneg m ψ φ 0 0).trans (le_csSup (uncondSet_bddAbove m ψ φ) ⟨⟨⟨0,by simp⟩,⟨0,by simp⟩⟩,rfl⟩)

lemma uncondSum_le_norm (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) {x:E} {y:F} (hx:‖x‖≤1) (hy:‖y‖≤1):
    uncondSum m ψ φ x y≤uncondNorm m ψ φ:=
  le_csSup (uncondSet_bddAbove m ψ φ) ⟨⟨⟨x,by simpa [mem_closedBall,dist_zero_right] using hx⟩,
    ⟨y,by simpa [mem_closedBall,dist_zero_right] using hy⟩⟩,rfl⟩

lemma uncondNorm_le (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) {M:ℝ}
    (h:∀ x:E,∀ y:F,‖x‖≤1→‖y‖≤1→uncondSum m ψ φ x y≤M):
    uncondNorm m ψ φ≤M:=by
  apply csSup_le (uncondSet_nonempty m ψ φ)
  rintro z ⟨x,rfl⟩
  exact h x.1.1 x.2.1 (by rw [←dist_zero_right];exact mem_closedBall.mp x.1.2) (by rw [←dist_zero_right];exact mem_closedBall.mp x.2.2)

lemma uncondSum_hom (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (a b:𝕜) (x:E) (y:F):
    uncondSum m ψ φ (a • x) (b • y)=‖a‖*‖b‖*uncondSum m ψ φ x y:=by
  unfold uncondSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_right,inner_smul_right,norm_mul,norm_mul]
  ring

lemma uncondSum_le_scaled (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (x:E) (y:F):
    uncondSum m ψ φ x y≤uncondNorm m ψ φ*‖x‖*‖y‖:=by
  by_cases hx:x=0
  · subst x;simp [uncondSum]
  by_cases hy:y=0
  · subst y;simp [uncondSum]
  let x' := ((‖x‖:𝕜)⁻¹) • x
  let y' := ((‖y‖:𝕜)⁻¹) • y
  have hx':‖x'‖=1:=by unfold x';rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hy':‖y'‖=1:=by unfold y';rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have ex:(‖x‖:𝕜) • x'=x:=by unfold x';rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]
  have ey:(‖y‖:𝕜) • y'=y:=by unfold y';rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hy),one_smul]
  calc
    _=‖x‖*‖y‖*uncondSum m ψ φ x' y':=by
      have H:=uncondSum_hom m ψ φ (‖x‖:𝕜) (‖y‖:𝕜) x' y'
      simpa only [ex,ey,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] using H
    _≤‖x‖*‖y‖*uncondNorm m ψ φ:=mul_le_mul_of_nonneg_left (uncondSum_le_norm m ψ φ hx'.le hy'.le) (by positivity)
    _=_:=by ring

lemma factorCost_nonempty (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    {M:ℝ|∃ α β:ι→𝕜,(∀ i,α i*star (β i)=m i) ∧
    M=max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i)}.Nonempty:=by
  exact ⟨_,m,(fun _=>1),by simp,rfl⟩

lemma factorCost_bddBelow (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    BddBelow {M:ℝ|∃ α β:ι→𝕜,(∀ i,α i*star (β i)=m i) ∧
    M=max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i)}:=by
  refine ⟨0,?_⟩
  rintro z ⟨α,β,_,rfl⟩
  exact (besselBound_nonneg fun i=>α i • φ i).trans (le_max_left _ _)

lemma rescalingCost_le_factor (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (α β:ι→𝕜) (h:∀ i,α i*star (β i)=m i):
    rescalingCost m ψ φ ≤ max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i):=
  csInf_le (factorCost_bddBelow m ψ φ) ⟨α,β,h,rfl⟩

theorem uncondNorm_le_factor (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (α β:ι→𝕜) (h:∀ i,α i*star (β i)=m i):
    uncondNorm m ψ φ ≤ max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i):=by
  apply uncondNorm_le
  intro x y hx hy
  let A:=fun i=>‖inner 𝕜 (α i • φ i) y‖
  let B:=fun i=>‖inner 𝕜 (β i • ψ i) x‖
  have he:uncondSum m ψ φ x y=∑ i,A i*B i:=by
    unfold uncondSum
    apply sum_congr rfl
    intro i _
    dsimp [A,B]
    rw [inner_smul_left,inner_smul_left,norm_mul,norm_mul,←h i,norm_mul]
    simp only [RCLike.norm_conj,norm_star]
    ring
  let M:=max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) fun i=>β i • ψ i)
  have hM:0≤M:=(besselBound_nonneg (fun i=>α i • φ i)).trans (le_max_left _ _)
  have hA:∑ i,A i^2≤M:=(besselSum_le_bound (fun i=>α i • φ i) hy).trans (le_max_left _ _)
  have hB:∑ i,B i^2≤M:=(besselSum_le_bound (fun i=>β i • ψ i) hx).trans (le_max_right _ _)
  have hCS:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) A B
  have hn:0≤∑ i,A i*B i:=sum_nonneg (fun i _=>by unfold A B;positivity)
  rw [he]
  have hP:(∑ i,A i^2)*(∑ i,B i^2)≤M^2:=by
    rw [pow_two]
    exact mul_le_mul hA hB (sum_nonneg (fun i _=>sq_nonneg _)) hM
  exact (sq_le_sq₀ hn hM).mp (hCS.trans hP)

theorem uncondNorm_le_rescalingCost (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    uncondNorm m ψ φ≤rescalingCost m ψ φ:=by
  apply le_csInf (factorCost_nonempty m ψ φ)
  rintro z ⟨α,β,h,rfl⟩
  exact uncondNorm_le_factor m ψ φ α β h

end
end R369.Actual
