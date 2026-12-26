import R339.CSWZLiteralAffine
import R339.ActualAnalyticFrostman
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma reflect_filter {k m:ℕ}{G:Type*}[DecidableEq G](P:Finset (Param (k+m)))(S:Param (k+m)→Finset G)(g:G):
    (P.image (reflectOutput (k:=k) (m:=m))).filter (fun p=>g∈S (reflectOutput p))=
      (P.filter (fun p=>g∈S p)).image reflectOutput:=by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    exact ⟨p,⟨hp,by rwa [reflectOutput_invol p] at h⟩,rfl⟩
  · rintro ⟨p,⟨hp,hg⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,by rwa [reflectOutput_invol p]⟩

lemma reflected_graph_projection {k m:ℕ}(θ:Param (k*m))(P:Finset (Param (k+m))):
    (P.image (reflectOutput (k:=k))).image (graphOffset θ)= (P.image (coordinateProjection θ)).image reflectAll:=by
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr (fun x _=>graphOffset_reflect θ x)

/-- Actual transformation of the affine-plane theorem to the
positive slope projection convention. The source reflection and
all resulting grid-cover/Frostman constant changes are verified. -/
theorem literalAffine_imp_normalized {B k m:ℕ}(hB:0<B)
    (hExt:LiteralAffineFurstenbergInput B k m):NormalizedFurstenbergInput B k m:=by
  intro s t η hs hs1 ht htk hη
  obtain ⟨ε0,J0,he0,hExt⟩:=hExt s t (η/2) hs hs1 ht htk (by linarith)
  let ε:=min (ε0/4) (η/8)
  have he:0<ε:=lt_min (by linarith) (by linarith)
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (η/8)]
  have hEta:ε≤η/2:=by linarith [min_le_right (ε0/4) (η/8)]
  let C:ℝ:=max ((5:ℝ)^(k+m)) ((5:ℝ)^k)
  have hC:0<C:=lt_of_lt_of_le (by positivity:0<(5:ℝ)^(k+m)) (le_max_left _ _)
  have hCd:(5:ℝ)^(k+m)≤C:=le_max_left _ _
  have hCk:(5:ℝ)^k≤C:=le_max_right _ _
  have hT:=baseScale_positive_power_tendsto hB he
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2*C)⁻¹:=hT.eventually (gt_mem_nhds (inv_pos.mpr (by positivity)))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max (max J0 J1) 1,he,?_⟩
  intro N hN F hF hCube P hP hPU hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hSmall:2*C*δ^ε<1:=by
    have H:=hJ1 N (by omega: J1≤N)
    change δ^ε<(2*C)⁻¹ at H
    rw [←one_div,lt_div_iff₀ (by positivity:0<2*C),mul_comm] at H
    exact H
  have hSmallD:2*(5:ℝ)^(k+m)*δ^ε≤1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCd (by norm_num)) (Real.rpow_nonneg hδ.le _)).trans hSmall.le
  have hBudget:(5:ℝ)^(k+m)*δ^(-ε)≤δ^(-ε0):= (power_budget hδ hδ1.le he hE (by positivity) hSmallD).trans
    (mul_le_of_le_one_right (Real.rpow_nonneg hδ.le _) (by linarith [Real.rpow_le_one hδ.le hδ1.le he.le]))
  have hComp:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  let R:=reflectOutput (k:=k) (m:=m)
  let P':=P.image R
  let S':=fun p=>S (R p)
  have hi:Function.Involutive R:=reflectOutput_invol
  have hP'N:P'.Nonempty:=hP.image _
  have hP'U:∀p∈P',p∈unitCube (k+m):=by intro p hp;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp;exact reflectOutput_unit (hPU x hx)
  have hP'g:GridPoints δ P':=reflectOutput_grid hPg
  have hP'f:LiteralGridFrostman δ t (δ^(-ε0)) (B*N) P':=literalFrostman_mono (by rw [mul_comm];exact hBudget)
    (isometric_gridCount_frostman hδ P hPg R reflectOutput_dist hi hP'g hPF)
  have hS':∀p∈P',S' p⊆F∧(S' p).card=M∧LiteralSpread B N (S' p) s (δ^(-ε0)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    change S (R (R x))⊆F∧(S (R (R x))).card=M∧_
    unfold S'
    rw [hi x]
    obtain ⟨h1,h2,h3⟩:=hS x hx
    refine ⟨h1,h2,?_⟩
    intro T hT ℓ hSing
    exact (h3 T hT ℓ hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hComp (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hExt N (by omega) F hF hCube P' hP'N hP'U hP'g hP'f M hM S' hS'
  rw [affineCellCount_exact,Nat.cast_sum] at hLower
  have hUpper: (∑g∈F,(projectionCoverCount δ ((P'.filter fun p=>g∈S' p).image (graphOffset (directionCenter B N g))):ℝ))≤
      (5:ℝ)^k*∑g∈F,(projectionCoverCount δ ((P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g hg
    dsimp [P',S',R]
    rw [reflect_filter P S g,reflected_graph_projection]
    let Q:=(P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))
    have H:(projectionCoverCount δ (Q.image reflectAll):ℝ)≤(projectionCoverCount δ Q:ℝ)*(5:ℝ)^k:=by
      exact_mod_cast coverCount_isometry hδ (reflectAll (k:=k)) reflectAll_dist Q
    exact H.trans_eq (mul_comm _ _)
  have hCdsmall:(5:ℝ)^k*δ^(η/2)≤1:=by
    have H:δ^(η/2)≤δ^ε:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hEta
    nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(5:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_right hCk (Real.rpow_nonneg hδ.le ε)]
  have H:(5:ℝ)^k*(δ^(η-t)*(M:ℝ))≤δ^(η/2-t)*(M:ℝ):=by
    rw [show δ^(η-t)=δ^(η/2)*δ^(η/2-t) by rw [←Real.rpow_add hδ];congr 1;ring]
    rw [←mul_assoc,←mul_assoc]
    have hA:(5:ℝ)^k*δ^(η/2)*δ^(η/2-t)≤δ^(η/2-t):=mul_le_of_le_one_left (Real.rpow_nonneg hδ.le _) hCdsmall
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left (H.trans (hLower.trans hUpper)) (by positivity:(0:ℝ)<5^k)

/-- R339 actual manuscript receiver via the exact original
point-dependent affine-plane Furstenberg theorem, still displayed as
an explicit literature premise requiring a separate Lean proof. -/
theorem actual_grassmann_law_of_affine_furstenberg {B k m:ℕ}(hk:0<k)(hm:0 < m)(hB:3≤ B)
    (hExt:LiteralAffineFurstenbergInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_full_law_of_CSWZ hk hm hB (cswz_discrete_of_general_furstenberg (by omega) (literalAffine_imp_normalized (by omega) hExt))
end
end R339.CSWZ
