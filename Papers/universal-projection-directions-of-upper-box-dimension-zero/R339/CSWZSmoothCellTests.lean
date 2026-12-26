import R339.CSWZGaussianGridEntropy
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Metric
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def lowerIntervalBump (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):ContDiffBump (a+h/2) where
  rIn:=h/2-δ
  rOut:=h/2
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith

def upperIntervalBump (a h δ:ℝ)(hh:0<h)(hδ:0<δ):ContDiffBump (a+h/2) where
  rIn:=h/2
  rOut:=h/2+δ
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith

lemma lowerIntervalBump_zero (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (hx:x∉Ico a (a+h)):
    lowerIntervalBump a h δ hδ hδh x=0:=by
  apply ContDiffBump.zero_of_le_dist
  change h/2≤dist x (a+h/2)
  rw [Real.dist_eq,le_abs]
  by_contra! H
  exact hx ⟨by linarith [H.1],by linarith [H.2]⟩
lemma lowerIntervalBump_one (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (hx:x∈Icc (a+δ) (a+h-δ)):
    lowerIntervalBump a h δ hδ hδh x=1:=by
  apply ContDiffBump.one_of_mem_closedBall
  change dist x (a+h/2)≤h/2-δ
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma upperIntervalBump_one (a h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:ℝ)(hx:x∈Ico a (a+h)):
    upperIntervalBump a h δ hh hδ x=1:=by
  apply ContDiffBump.one_of_mem_closedBall
  change dist x (a+h/2)≤h/2
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
lemma upperIntervalBump_zero (a h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:ℝ)
    (hx:x∉Ioo (a-δ) (a+h+δ)):
    upperIntervalBump a h δ hh hδ x=0:=by
  apply ContDiffBump.zero_of_le_dist
  change h/2+δ≤dist x (a+h/2)
  rw [Real.dist_eq,le_abs]
  by_contra! H
  exact hx ⟨by linarith [H.1],by linarith [H.2]⟩

abbrev SmoothTestSpace (d:ℕ):=EuclideanSpace ℝ (Fin d)
def productBump {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):ℝ:=∏i,B i (x i)
lemma productBump_nonneg {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):
    0≤productBump c B x:=Finset.prod_nonneg fun i _=>(B i).nonneg
lemma productBump_le_one {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):
    productBump c B x≤1:=
  Finset.prod_le_one (fun i _=>(B i).nonneg) (fun i _=>(B i).le_one)
lemma productBump_smooth {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    ContDiff ℝ 3 (productBump c B):=by
  unfold productBump
  apply contDiff_prod
  intro i hi
  exact (B i).contDiff.comp (by fun_prop : ContDiff ℝ 3 (fun x:SmoothTestSpace d=>x i))

lemma productBump_compact {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    HasCompactSupport (productBump c B):=by
  let R:ℝ:=∑i,(|c i|+(B i).rOut)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:SmoothTestSpace d) R)
  intro x hx
  have hAll:∀i:Fin d,|x i-c i|<(B i).rOut:=by
    intro i
    by_contra! H
    apply hx
    unfold productBump
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((B i).zero_of_le_dist (by simpa [Real.dist_eq] using H))
  rw [Metric.mem_closedBall,dist_zero_right]
  let b:OrthonormalBasis (Fin d) ℝ (SmoothTestSpace d):=EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _≤∑i,|basisCoord b i x|:=basis_norm_le_sum b x
    _≤R:=by
      unfold R
      apply Finset.sum_le_sum
      intro i hi
      have he:basisCoord b i x=x i:=by rw [basisCoord_repr];rfl
      rw [he]
      have H:|x i|≤|x i-c i|+|c i|:=by convert abs_add_le (x i-c i) (c i) using 1;ring
      linarith [hAll i]

lemma smooth_compact_third_bound {d:ℕ}(f:SmoothTestSpace d→ℝ)(hf:ContDiff ℝ 3 f)(hK:HasCompactSupport f):
    ∃M:ℝ,0≤M∧∀x,‖iteratedFDeriv ℝ 3 f x‖≤M:=by
  let g:=iteratedFDeriv ℝ 3 f
  have hg:Continuous g:=hf.continuous_iteratedFDeriv'
  have hgc:HasCompactSupport g:=hK.iteratedFDeriv 3
  have hBdd:=hgc.bddAbove_image hg.norm.continuousOn
  obtain ⟨M,hM⟩:=hBdd
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport g
  · exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have he:g x=0:=by
      by_contra H
      exact hx (subset_closure H)
    change ‖g x‖≤_
    rw [he,norm_zero]
    exact le_max_right _ _

/-- Actual bounded C³ rectangle tests, with uniform global bound
for the third derivative. This is a compactness proof for the
finite list of fixed grid tests and does not assume the derivative
bound required by Lindeberg. -/
theorem productBump_third_bound {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    ∃M:ℝ,0≤M∧∀x,‖iteratedFDeriv ℝ 3 (productBump c B) x‖≤M:=
  smooth_compact_third_bound _ (productBump_smooth c B) (productBump_compact c B)

end
end R339.CSWZ
