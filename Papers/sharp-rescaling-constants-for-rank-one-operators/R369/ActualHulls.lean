import R369.ActualBasics
namespace R369.Actual
open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def momentHull (f:ι→E):Set (ι→ℝ):=
  closure (convexHull ℝ (momentVector (𝕜:=𝕜) f '' closedBall 0 1))

lemma moment_mem_hull (f:ι→E) {x:E} (hx:‖x‖≤1):
    momentVector (𝕜:=𝕜) f x∈momentHull (𝕜:=𝕜) f:=
  subset_closure (subset_convexHull ℝ _ ⟨x,by simpa [mem_closedBall,dist_zero_right] using hx,rfl⟩)

lemma momentHull_nonempty (f:ι→E):(momentHull (𝕜:=𝕜) f).Nonempty:=
  ⟨_,moment_mem_hull (𝕜:=𝕜) f (x:=0) (by simp)⟩

lemma momentHull_convex (f:ι→E):Convex ℝ (momentHull (𝕜:=𝕜) f):=
  (convex_convexHull ℝ _).closure

lemma momentHull_subset_box (f:ι→E):
    momentHull (𝕜:=𝕜) f⊆Icc (0:ι→ℝ) (fun i=>‖f i‖^2):=by
  apply closure_minimal _ isClosed_Icc
  apply convexHull_min _ (convex_Icc _ _)
  rintro z ⟨x,hx,rfl⟩
  have hX:‖x‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hx
  refine ⟨fun i=>momentVector_nonneg (𝕜:=𝕜) f x i,?_⟩
  intro i
  unfold momentVector
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hX (norm_nonneg (f i)))

lemma momentHull_compact (f:ι→E):IsCompact (momentHull (𝕜:=𝕜) f):=
  isCompact_Icc.of_isClosed_subset isClosed_closure (momentHull_subset_box (𝕜:=𝕜) f)

lemma momentHull_nonneg (f:ι→E) {u:ι→ℝ} (hu:u∈momentHull (𝕜:=𝕜) f) (i:ι):0≤u i:=
  (momentHull_subset_box (𝕜:=𝕜) f hu).1 i

lemma momentHull_coord_bound (f:ι→E) {u:ι→ℝ} (hu:u∈momentHull (𝕜:=𝕜) f) (i:ι):u i≤‖f i‖^2:=
  (momentHull_subset_box (𝕜:=𝕜) f hu).2 i

/-- Linear evaluation of the genuine moment hull, derived from the
closed convex-hull universal property, with no spectral assumption. -/
lemma momentHull_linear_bound (f:ι→E) (w:ι→ℝ) {M:ℝ}
    (h:∀ x:E,‖x‖≤1→∑ i,w i*momentVector (𝕜:=𝕜) f x i≤M):
    ∀ u∈momentHull (𝕜:=𝕜) f,∑ i,w i*u i≤M:=by
  let L: (ι→ℝ)→L[ℝ]ℝ:=∑ i:ι,w i • ContinuousLinearMap.proj i
  have he (u:ι→ℝ):L u=∑ i,w i*u i:=by
    unfold L
    simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  have hSub:momentHull (𝕜:=𝕜) f⊆L ⁻¹' Iic M:=by
    apply closure_minimal _ (isClosed_Iic.preimage L.continuous)
    apply convexHull_min _ ((convex_Iic M).linear_preimage L.toLinearMap)
    rintro u ⟨x,hx,rfl⟩
    change L (momentVector f x)≤M
    rw [he]
    exact h x (by simpa [mem_closedBall,dist_zero_right] using hx)
  intro u hu
  have H:L u≤M:=hSub hu
  rwa [he] at H

lemma weighted_moment_scale (f:ι→E) (α:ι→𝕜) (x:E):
    besselSum (𝕜:=𝕜) (fun i=>α i • f i) x=∑ i,‖α i‖^2*momentVector (𝕜:=𝕜) f x i:=by
  unfold besselSum
  apply sum_congr rfl
  intro i _
  unfold momentVector
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,mul_pow]

lemma weighted_moment_sup_bound (f:ι→E) (α:ι→𝕜) {u:ι→ℝ} (hu:u∈momentHull (𝕜:=𝕜) f):
    ∑ i,‖α i‖^2*u i≤besselBound (𝕜:=𝕜) (fun i=>α i • f i):=
  momentHull_linear_bound (𝕜:=𝕜) f _ (fun x hx=>by
    rw [←weighted_moment_scale];exact besselSum_le_bound _ hx) _ hu

end
end R369.Actual
