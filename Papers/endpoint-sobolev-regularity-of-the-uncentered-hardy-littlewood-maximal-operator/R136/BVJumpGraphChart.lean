import R136.BVJumpGraphSlope
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def planeProjection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    BVSpace (n+1)→L[ℝ] BVSpace n:=
  (dropCoord i).comp B.repr.toContinuousLinearEquiv.toContinuousLinearMap

def planeHeight {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)):ℝ:=@inner ℝ _ _ x (B i)

lemma planeProjection_apply {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)) (j:Fin n):
    planeProjection B i x j=B.repr x (i.succAbove j):=rfl

lemma planeChart_height {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:BVSpace n):planeHeight B i (planeChart B i t z)=t:=
  lineChart_inner_same B i t _

lemma planeChart_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:BVSpace n):planeProjection B i (planeChart B i t z)=z:=by
  ext j
  rw [planeProjection_apply,planeChart,planeChart_repr,coordSplit_symm_apply_other]
  rfl

lemma planeChart_reconstruct {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)):planeChart B i (planeHeight B i x) (planeProjection B i x)=x:=by
  apply B.repr.injective
  unfold planeChart
  rw [planeChart_repr]
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · rw [coordSplit_symm_apply_same,planeHeight,real_inner_comm,←B.repr_apply_apply]
  · rw [coordSplit_symm_apply_other]
    rfl

lemma planeProjection_dist_sq {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x y:BVSpace (n+1)):
    dist x y^2=(planeHeight B i x-planeHeight B i y)^2+dist (planeProjection B i x) (planeProjection B i y)^2:=by
  have H:=planeChart_dist_sq B i (planeHeight B i x) (planeHeight B i y) (planeProjection B i x) (planeProjection B i y)
  rwa [planeChart_reconstruct,planeChart_reconstruct] at H

lemma planeProjection_lipschitz {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    LipschitzWith 1 (planeProjection B i):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  nlinarith [planeProjection_dist_sq B i x y,sq_nonneg (planeHeight B i x-planeHeight B i y),
    dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=planeProjection B i x) (y:=planeProjection B i y)]

def graphChart {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) (z:BVSpace n):BVSpace (n+1):=planeChart B i (f z) z

lemma graphChart_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) (z:BVSpace n):planeProjection B i (graphChart B i f z)=z:=planeChart_projection B i (f z) z

lemma graphChart_lipschitz {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    LipschitzWith (1+K) (graphChart B i f):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=planeChart_dist_sq B i (f x) (f y) x y
  have Hf:=hf.dist_le_mul x y
  rw [Real.dist_eq] at Hf
  have H2:(f x-f y)^2≤((K:ℝ)*dist x y)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) Hf 2
  change dist (graphChart B i f x) (graphChart B i f y)≤((1:ℝ≥0)+K).toReal*dist x y
  simp only [NNReal.coe_add,NNReal.coe_one]
  unfold graphChart
  have HK:0≤(K:ℝ):=K.coe_nonneg
  have HD:0≤dist x y:=dist_nonneg
  have hBig:dist (planeChart B i (f x) x) (planeChart B i (f y) y)^2≤((1+(K:ℝ))*dist x y)^2:=by nlinarith [mul_nonneg HK (sq_nonneg (dist x y))]
  exact le_of_sq_le_sq hBig (by positivity)

lemma graphChart_range_closed {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} (hf:Continuous f):IsClosed (range (graphChart B i f)):=by
  have H:range (graphChart B i f)={x:BVSpace (n+1)|planeHeight B i x=f (planeProjection B i x)}:=by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      unfold graphChart
      rw [mem_setOf_eq,planeChart_projection,planeChart_height]
    · intro hx
      refine ⟨planeProjection B i x,?_⟩
      unfold graphChart
      rw [←(show planeHeight B i x=f (planeProjection B i x) from hx),planeChart_reconstruct]
  rw [H]
  exact isClosed_eq (by unfold planeHeight;fun_prop) (hf.comp (planeProjection B i).continuous)

/-- A small normal cone bound on an actual set produces a full globally
Lipschitz extension of its height function over the transverse plane. -/
theorem graphCover_of_cone {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (S:Set (BVSpace (n+1))) {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2)
    (hCone:∀ x∈S,∀ y∈S,|@inner ℝ _ _ (x-y) (B i)|≤κ*dist x y):
    ∃ f:BVSpace n→ℝ,LipschitzWith ⟨2*κ,by positivity⟩ f ∧ S⊆range (graphChart B i f):=by
  let P:=planeProjection B i
  let h:=planeHeight B i
  have hCone'(x:BVSpace (n+1))(hx:x∈S)(y:BVSpace (n+1))(hy:y∈S):
      |h x-h y|≤κ*dist x y:=by
    unfold h planeHeight
    rw [←inner_sub_left]
    exact hCone x hx y hy
  have hInv(x:BVSpace (n+1))(hx:x∈S)(y:BVSpace (n+1))(hy:y∈S):
      dist x y≤2*dist (P x) (P y):=by
    have H:=planeProjection_dist_sq B i x y
    have hB:=hCone' x hx y hy
    have H':(h x-h y)^2≤(κ*dist x y)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have Hκ:κ^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ hκ.le hκ1 2
    have Hmul:=mul_le_mul_of_nonneg_right Hκ (sq_nonneg (dist x y))
    change dist x y^2=(h x-h y)^2+dist (P x) (P y)^2 at H
    have Hsq:dist x y^2≤(2*dist (P x) (P y))^2:=by nlinarith
    exact le_of_sq_le_sq Hsq (by positivity)
  have hInj:InjOn P S:=by
    intro x hx y hy hEq
    have H:=hInv x hx y hy
    rw [hEq,dist_self,mul_zero] at H
    exact dist_eq_zero.mp (le_antisymm H dist_nonneg)
  let f:=fun z:BVSpace n=>h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z)
  have hRec(z:BVSpace n)(hz:z∈P '' S):Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z∈S ∧ P (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z)=z:=
    ⟨Function.invFunOn_mem hz,(surjOn_image (P:BVSpace (n+1)→BVSpace n) S).rightInvOn_invFunOn hz⟩
  have hLip:LipschitzOnWith ⟨2*κ,by positivity⟩ f (P '' S):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    change |h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S x)-h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S y)|≤2*κ*dist x y
    refine (hCone' _ (hRec x hx).1 _ (hRec y hy).1).trans ?_
    have H:=hInv _ (hRec x hx).1 _ (hRec y hy).1
    rw [(hRec x hx).2,(hRec y hy).2] at H
    nlinarith [mul_le_mul_of_nonneg_left H hκ.le]
  obtain ⟨g,hg,hEq⟩:=hLip.extend_real
  refine ⟨g,hg,?_⟩
  intro x hx
  refine ⟨P x,?_⟩
  unfold graphChart
  have H:=hEq (Set.mem_image_of_mem P hx)
  change f (P x)=g (P x) at H
  rw [←H]
  have hE:Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S (P x)=x:=hInj.leftInvOn_invFunOn hx
  unfold f
  rw [hE]
  exact planeChart_reconstruct B i x

end
end R136
