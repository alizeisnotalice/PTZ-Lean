import R324.ActualHeatReal
import R324.ActualFiniteIndependentFiber
import R324.ActualCrossZeroEnergy
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {n:ℕ}

def prefixShift (z:Fin (n+1)→Plane)(k:ℕ):Plane:=∑i∈Finset.univ.filter (fun i:Fin (n+1)=>i.val < k),z i
lemma prefixShift_measurable (k:ℕ):Measurable (fun z:Fin (n+1)→Plane=>prefixShift z k):=
  (Finset.univ.filter (fun i:Fin (n+1)=>i.val < k)).measurable_sum (fun i _=>measurable_pi_apply i)
lemma prefixShift_update_before (z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane){k:ℕ}(hk:k ≤ i.val):
    prefixShift (Function.update z i t) k=prefixShift z k:=by
  unfold prefixShift
  apply Finset.sum_congr rfl
  intro l hl
  apply Function.update_of_ne
  intro he
  subst l
  have hh: i.val < k:=(Finset.mem_filter.mp hl).2
  omega
lemma prefixShift_succ (z:Fin (n+1)→Plane)(i:Fin (n+1)):
    prefixShift z (i.val+1)=prefixShift z i.val+z i:=by
  unfold prefixShift
  have he:Finset.univ.filter (fun l:Fin (n+1)=>l.val < i.val+1)=insert i (Finset.univ.filter (fun l:Fin (n+1)=>l.val < i.val)):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      by_cases hEq:l=i
      · exact Or.inl hEq
      · exact Or.inr (by have hNe:l.val≠i.val:=fun hh=>hEq (Fin.ext hh);omega)
    · rintro (rfl|h)
      · omega
      · omega
  rw [he,Finset.sum_insert (by simp),add_comm]
lemma prefixShift_update_succ (z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane):
    prefixShift (Function.update z i t) (i.val+1)=prefixShift z i.val+t:=by
  rw [prefixShift_succ,prefixShift_update_before z i t le_rfl,Function.update_self]

def gaussianSteps (s:ℕ→ℝ≥0)(i:Fin (n+1)):Measure Plane:=planeGaussian (s i.val-s (i.val+1))
instance gaussianSteps_probability (s:ℕ→ℝ≥0)(i:Fin (n+1)):IsProbabilityMeasure (gaussianSteps s i):=
  planeGaussian_probability _
def gaussianNoise (n:ℕ)(s:ℕ→ℝ≥0):Measure (Fin (n+1)→Plane):=Measure.pi (gaussianSteps s)
instance gaussianNoise_probability (s:ℕ→ℝ≥0):IsProbabilityMeasure (gaussianNoise n s):=by unfold gaussianNoise;infer_instance
def gaussianPathMeasure (n:ℕ)(s:ℕ→ℝ≥0):Measure (Plane×(Fin (n+1)→Plane)):=volume.prod (gaussianNoise n s)

def heatPath (s:ℕ→ℝ≥0)(f:Plane→ℝ)(k:ℕ)(p:Plane×(Fin (n+1)→Plane)):ℝ:=
  heatReal (s (min k (n+1))) f (p.1-prefixShift p.2 (min k (n+1)))
lemma heatPath_measurable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(k:ℕ):
    Measurable (heatPath (n:=n) s f k):=
  (heatReal_measurable _ hmf).comp (measurable_fst.sub ((prefixShift_measurable _).comp measurable_snd))
lemma heatPath_bound (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x| ≤ M)(k:ℕ)(p:Plane×(Fin (n+1)→Plane)):
    |heatPath s f k p| ≤ M:=heatReal_bound _ hmf hM _
lemma heatPath_integrable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x| ≤ M)(k:ℕ):
    Integrable (heatPath (n:=n) s f k) (gaussianPathMeasure n s):=by
  let g:=heatReal (s (min k (n+1))) f
  have hg:Integrable g:=heatReal_integrable _ hmf hf
  unfold gaussianPathMeasure
  apply (integrable_prod_iff' (heatPath_measurable s hmf k).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun z=>hg.comp_sub_right (prefixShift z (min k (n+1))),?_⟩
  have he:∀z:Fin (n+1)→Plane,(∫x:Plane,‖heatPath s f k (x,z)‖)=∫x:Plane,‖g x‖:=by
    intro z
    change (∫x:Plane,‖g (x-prefixShift z (min k (n+1)))‖)=_
    exact integral_sub_right_eq_self (μ:=volume) (fun x:Plane=>‖g x‖) _
  simp_rw [he]
  exact integrable_const _

lemma heatPath_update_before (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane)
    {k:ℕ}(hk:k ≤ i.val):
    heatPath s f k (x,Function.update z i t)=heatPath s f k (x,z):=by
  unfold heatPath
  rw [prefixShift_update_before z i t (le_trans (min_le_left _ _) hk)]
lemma heatPath_update_succ (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane):
    heatPath s f (i.val+1) (x,Function.update z i t)=
      heatReal (s (i.val+1)) f ((x-prefixShift z i.val)-t):=by
  unfold heatPath
  rw [min_eq_left (by omega),prefixShift_update_succ,sub_sub]
lemma heatPath_at_step (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1)):
    heatPath s f i.val (x,z)=heatReal (s i.val) f (x-prefixShift z i.val):=by
  unfold heatPath
  rw [min_eq_left i.isLt.le]

/-- Actual conditionally zero transition of the reversed Gaussian
sampling chain, no abstract martingale axiom. -/
theorem heatPath_update_integral (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)
    {M:ℝ}(hM:∀x,|f x| ≤ M)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1)):
    (∫t,heatPath s f (i.val+1) (x,Function.update z i t) ∂gaussianSteps s i)=heatPath s f i.val (x,z):=by
  simp_rw [heatPath_update_succ]
  rw [heatPath_at_step]
  change heatReal (s i.val-s (i.val+1)) (heatReal (s (i.val+1)) f) (x-prefixShift z i.val)=_
  rw [actual_heatReal_semigroup _ _ hmf hM,tsub_add_cancel_of_le (hs (Nat.le_succ _))]
end
end R324
