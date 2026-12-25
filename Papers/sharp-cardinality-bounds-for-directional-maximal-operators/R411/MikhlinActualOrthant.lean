import R411.SymbolHierarchyReceiver
import R411.Operators
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

def simplexForm {n : ℕ} (lam : Fin n→ℝ) : (Fin n→ℝ)→L[ℝ] ℝ :=
  ∑ i : Fin n, lam i • ContinuousLinearMap.proj i

lemma simplexForm_apply {n : ℕ} (lam η : Fin n→ℝ) : simplexForm lam η=∑ i,lam i*η i := by
  simp [simplexForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

lemma simplexForm_basis {n : ℕ} (lam : Fin n→ℝ) (i : Fin n) :
    simplexForm lam (Pi.single i 1)=lam i := by
  rw [simplexForm_apply]
  simp_rw [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def positiveOrthant (n : ℕ) : Set (Fin n→ℝ) := {η | ∀ i,0<η i}
def negativeOrthant (n : ℕ) : Set (Fin n→ℝ) := {η | ∀ i,η i<0}

lemma positiveOrthant_open (n : ℕ) : IsOpen (positiveOrthant n) := by
  rw [show positiveOrthant n=⋂ i : Fin n,{η | (0:ℝ)<η i} by ext η; simp [positiveOrthant]]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_apply i))
lemma negativeOrthant_open (n : ℕ) : IsOpen (negativeOrthant n) := by
  rw [show negativeOrthant n=⋂ i : Fin n,{η | η i<(0:ℝ)} by ext η; simp [negativeOrthant]]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt (continuous_apply i) continuous_const)

def actualSimplexLocal {n : ℕ} (lam : Fin n→ℝ) (m : ℝ→ℂ) (η : Fin n→ℝ) : ℂ :=
  if η∈positiveOrthant n ∪ negativeOrthant n then m (simplexForm lam η) else 0

lemma actualSimplexLocal_measurable {n : ℕ} (lam : Fin n→ℝ) {m : ℝ→ℂ} (hm : Measurable m) :
    Measurable (actualSimplexLocal lam m) :=
  (hm.comp (simplexForm lam).continuous.measurable).piecewise
    ((positiveOrthant_open n).measurableSet.union (negativeOrthant_open n).measurableSet) measurable_const

lemma simplexForm_ne_zero {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈positiveOrthant n ∪ negativeOrthant n) :
    simplexForm lam η≠0 := by
  rw [simplexForm_apply]
  exact simplex_sum_ne_zero hlam hlams hη

lemma simplexForm_pos {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈positiveOrthant n) : 0<simplexForm lam η := by
  have H := simplexForm_ne_zero hlam hlams (show η∈positiveOrthant n∪negativeOrthant n from Or.inl hη)
  rw [simplexForm_apply] at *
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _=>mul_nonneg (hlam i) (hη i).le)) H.symm

lemma simplexForm_neg {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈negativeOrthant n) : simplexForm lam η<0 := by
  have H := simplexForm_ne_zero hlam hlams (show η∈positiveOrthant n∪negativeOrthant n from Or.inr hη)
  rw [simplexForm_apply] at *
  exact lt_of_le_of_ne (Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hlam i) (hη i).le)) H

lemma actualSimplexLocal_norm {n : ℕ} {lam : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) {A : ℝ} {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (η : Fin n→ℝ) : ‖actualSimplexLocal lam m η‖≤A := by
  unfold actualSimplexLocal
  split_ifs with h
  · have H := hm.2.2.2 0 (Nat.zero_le _) _ (simplexForm_ne_zero hlam hlams h)
    simpa using H
  · rw [norm_zero]
    have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
    exact (by positivity : 0≤|(1:ℝ)|^0*‖iteratedDeriv 0 m 1‖).trans H

lemma iteratedSimplexForm_deriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hm : ContDiffOn ℝ n m s)
    (hη : simplexForm lam η∈s) (hk : k≤n) (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (m ∘ simplexForm lam) η) u =
      (∏ i, simplexForm lam (u i)) • iteratedDeriv k m (simplexForm lam η) := by
  let g := simplexForm lam
  have hpre : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hK : (k:WithTop ℕ∞)≤(n:WithTop ℕ∞) := by exact_mod_cast hk
  have H := g.iteratedFDerivWithin_comp_right hm hs.uniqueDiffOn hpre.uniqueDiffOn hη hK
  rw [iteratedFDerivWithin_of_isOpen k hpre (show η∈g ⁻¹' s from hη),
    iteratedFDerivWithin_of_isOpen k hs hη] at H
  rw [H,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

lemma actualSimplexLocal_same_sign_FDeriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : η∈positiveOrthant n∪negativeOrthant n) (hk : k≤n)
    (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) u =
      (∏ i, simplexForm lam (u i)) • iteratedDeriv k m (simplexForm lam η) := by
  let O := positiveOrthant n∪negativeOrthant n
  have hO : IsOpen O := (positiveOrthant_open n).union (negativeOrthant_open n)
  have he : EqOn (actualSimplexLocal lam m) (m ∘ simplexForm lam) O := by
    intro a ha
    exact if_pos ha
  have H := iteratedFDerivWithin_congr (𝕜:=ℝ) he hη k
  rw [iteratedFDerivWithin_of_isOpen k hO hη,iteratedFDerivWithin_of_isOpen k hO hη] at H
  rw [H]
  rcases hη with hη|hη
  · exact iteratedSimplexForm_deriv isOpen_Ioi hm.2.1 (simplexForm_pos hlam hlams hη) hk u
  · exact iteratedSimplexForm_deriv isOpen_Iio hm.2.2.1 (simplexForm_neg hlam hlams hη) hk u

lemma actualSimplexLocal_mixed_FDeriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ}
    (hη : ∀ i,η i≠0) (hMixed : η∉positiveOrthant n∪negativeOrthant n)
    (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) u=0 := by
  have hp : ¬∀ i,0<η i := fun h=>hMixed (Or.inl h)
  have hn : ¬∀ i,η i<0 := fun h=>hMixed (Or.inr h)
  push_neg at hp hn
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hi' : η i<0 := lt_of_le_of_ne hi (hη i)
  have hj' : 0<η j := lt_of_le_of_ne hj (hη j).symm
  let O := {a : Fin n→ℝ | a i<0 ∧ 0<a j}
  have hO : IsOpen O := (isOpen_lt (continuous_apply i) continuous_const).inter (isOpen_lt continuous_const (continuous_apply j))
  have he : EqOn (actualSimplexLocal lam m) (fun _=>0) O := by
    intro a ha
    exact if_neg (fun h=>h.elim (fun h=>not_lt_of_ge (le_of_lt ha.1) (h i))
      (fun h=>not_lt_of_ge (le_of_lt ha.2) (h j)))
  have H := iteratedFDerivWithin_congr (𝕜:=ℝ) he (show η∈O from ⟨hi',hj'⟩) k
  rw [iteratedFDerivWithin_of_isOpen k hO (show η∈O from ⟨hi',hj'⟩),
    iteratedFDerivWithin_of_isOpen k hO (show η∈O from ⟨hi',hj'⟩)] at H
  rw [H]
  by_cases hk : k=0
  · subst k
    exact iteratedFDeriv_zero_apply u
  · rw [iteratedFDeriv_const_of_ne hk]
    rfl

/-- The actual mixed Fréchet derivative along any distinct coordinate list
is bounded by precisely the Marcinkiewicz product. This proves the
paper's local symbol derivative calculation, not merely its scalar
coefficient inequality, including mixed-sign and zero-weight cases. -/
theorem actualSimplexLocal_Marcinkiewicz_bound {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : ∀ i,η i≠0) (hk : k≤n) (idx : Fin k↪Fin n) :
    ‖(iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) (fun i=>Pi.single (idx i) 1)‖ ≤
      A*∏ i : Fin k, |η (idx i)|⁻¹ := by
  by_cases h : η∈positiveOrthant n∪negativeOrthant n
  · rw [actualSimplexLocal_same_sign_FDeriv hlam hlams hm h hk,norm_smul,Real.norm_eq_abs]
    simp_rw [simplexForm_basis]
    let S : Finset (Fin n) := Finset.univ.map idx
    have hS : S.card=k := by simp [S]
    have H := hm.2.2.2 k hk _ (simplexForm_ne_zero hlam hlams h)
    rw [simplexForm_apply] at H
    have H' : |∑ i : Fin n,lam i*η i|^S.card*|‖iteratedDeriv k m (∑ i : Fin n,lam i*η i)‖| ≤ A := by
      rw [hS,abs_of_nonneg (norm_nonneg _)]
      exact H
    have HF := mikhlin_simplex_deriv_bound hlam hlams h S H'
    rw [abs_of_nonneg (norm_nonneg _),show S=Finset.univ.map idx from rfl,Finset.prod_map,Finset.prod_map] at HF
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _=>hlam (idx i)),simplexForm_apply,mul_comm]
    exact HF
  · rw [actualSimplexLocal_mixed_FDeriv hη h,norm_zero]
    have hA : 0≤A := (norm_nonneg _).trans (actualSimplexLocal_norm hlam hlams hm η)
    exact mul_nonneg hA (Finset.prod_nonneg (fun _ _=>by positivity))

/-- Local orthant symbol pulled back to the actual common Fourier frame.
Coordinates are the actual pairings with the lifted simplex vertices. -/
def actualSimplexPullback {d : ℕ} (z : Fin (d+1)→DVec d) (lam : Fin (d+1)→ℝ)
    (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m) : ActualSymbol (d+1) where
  m ξ := actualSimplexLocal lam m (fun i=>actualChartEval ξ (z i))
  C := A
  measurable := (actualSimplexLocal_measurable lam hm.1).comp (measurable_pi_lambda _ fun i=>
    (actualChartEval_continuous_frequency (z i)).measurable)
  bound ξ := actualSimplexLocal_norm hlam hsum hm _

lemma chartEval_barycentric {d : ℕ} (ξ : DVec (d+1)) (z : Fin (d+1)→DVec d)
    (lam : Fin (d+1)→ℝ) (hsum : ∑ i,lam i=1) (y : DVec d)
    (hy : y=∑ i,lam i•z i) :
    actualChartEval ξ y=simplexForm lam (fun i=>actualChartEval ξ (z i)) := by
  have hcoord (j : Fin d) :
      (∑ i : Fin (d+1),lam i•z i) j=∑ i : Fin (d+1),lam i*z i j := by
    change (EuclideanSpace.proj j) (∑ i : Fin (d+1),lam i•z i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    rfl
  rw [simplexForm_apply,hy]
  simp_rw [actualChartEval,hcoord,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma simplex_vertex_same_sign_off_cross {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C)) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (fun i=>actualChartEval ξ (z i))∈positiveOrthant (d+1)∪negativeOrthant (d+1) := by
  have HA : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ∀ i : Fin (d+1),actualChartEval ξ (z i)≠0 := by
    apply ae_all_iff.mpr
    intro i
    simpa only [actualChartEval_eq_inner] using actual_inner_ne_zero_ae (actualChartDirection_nonzero (z i))
  filter_upwards [HA] with ξ hx hc
  rcases lt_or_gt_of_ne (hx 0) with h|h
  · right
    intro i
    rcases lt_or_gt_of_ne (hx i) with hi|hi
    · exact hi
    · exact (hc (actualCrossMask_of_opposite_boundary (hz 0) (hz i) h hi)).elim
  · left
    intro i
    rcases lt_or_gt_of_ne (hx i) with hi|hi
    · exact (hc (actualCrossMask_of_opposite_boundary (hz i) (hz 0) hi h)).elim
    · exact hi

/-- Exact local symbol equality on the complement of the true geometric
crossing mask for arbitrary same-cell simplex barycentric coordinates.
No aspect ratio bound or change of the global mask is used. -/
theorem actualMikhlin_simplex_off_cross {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C))
    (lam : Fin (d+1)→ℝ) (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (y : DVec d) (hy : y=∑ i,lam i•z i)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (actualMikhlinSymbol A m hm (actualChartDirection y)).m ξ =
      (actualSimplexPullback z lam hlam hsum A m hm).m ξ := by
  filter_upwards [simplex_vertex_same_sign_off_cross z hz] with ξ hx hc
  have hSign := hx hc
  have H := chartEval_barycentric ξ z lam hsum y hy
  have h0 : actualChartEval ξ y≠0 := by rw [H]; exact simplexForm_ne_zero hlam hsum hSign
  change (if inner ℝ ξ (actualChartDirection y)=0 then 0 else m (inner ℝ ξ (actualChartDirection y))) =
      actualSimplexLocal lam m (fun i=>actualChartEval ξ (z i))
  rw [← actualChartEval_eq_inner,if_neg h0,actualSimplexLocal,if_pos hSign,H]

theorem actualMikhlin_simplex_projection_identity {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C))
    (lam : Fin (d+1)→ℝ) (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (y : DVec d) (hy : y=∑ i,lam i•z i)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m)
    (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualMikhlinSymbol A m hm (actualChartDirection y))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSimplexPullback z lam hlam hsum A m hm)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
    (actualMikhlin_simplex_off_cross z hz lam hlam hsum y hy A m hm) u

/-- The actual smoothness and distinct-coordinate derivative hypothesis
used for the local Marcinkiewicz theorem, with coordinate hyperplanes
excluded exactly as in the paper. -/
def ActualMarcinkiewiczCondition (n : ℕ) (A : ℝ) (m : (Fin n→ℝ)→ℂ) : Prop :=
  Measurable m ∧ (∀ η, ‖m η‖≤A) ∧
  (∀ η, (∀ i,η i≠0) → ContDiffAt ℝ n m η) ∧
  ∀ η, (∀ i,η i≠0) → ∀ k : ℕ, k≤n → ∀ idx : Fin k↪Fin n,
    ‖(iteratedFDeriv ℝ k m η) (fun i=>Pi.single (idx i) 1)‖ ≤ A*∏ i : Fin k,|η (idx i)|⁻¹

lemma actualSimplexLocal_contDiffAt {n : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : ∀ i,η i≠0) : ContDiffAt ℝ n (actualSimplexLocal lam m) η := by
  by_cases hs : η∈positiveOrthant n∪negativeOrthant n
  · have hO := (positiveOrthant_open n).union (negativeOrthant_open n)
    have he : actualSimplexLocal lam m=ᶠ[nhds η] (m ∘ simplexForm lam) := by
      filter_upwards [hO.mem_nhds hs] with a ha
      exact if_pos ha
    have hmS : ContDiffAt ℝ n m (simplexForm lam η) := by
      rcases hs with h|h
      · exact hm.2.1.contDiffAt (Ioi_mem_nhds (simplexForm_pos hlam hlams h))
      · exact hm.2.2.1.contDiffAt (Iio_mem_nhds (simplexForm_neg hlam hlams h))
    exact (hmS.comp η (simplexForm lam).contDiff.contDiffAt).congr_of_eventuallyEq he
  · have hp : ¬∀ i,0<η i := fun h=>hs (Or.inl h)
    have hn : ¬∀ i,η i<0 := fun h=>hs (Or.inr h)
    push_neg at hp hn
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hn
    have hi' : η i<0 := lt_of_le_of_ne hi (hη i)
    have hj' : 0<η j := lt_of_le_of_ne hj (hη j).symm
    let O := {a : Fin n→ℝ | a i<0 ∧ 0<a j}
    have hO : IsOpen O := (isOpen_lt (continuous_apply i) continuous_const).inter (isOpen_lt continuous_const (continuous_apply j))
    have he : actualSimplexLocal lam m=ᶠ[nhds η] (fun _=>0) := by
      filter_upwards [hO.mem_nhds (show η∈O from ⟨hi',hj'⟩)] with a ha
      exact if_neg (fun h=>h.elim (fun h=>not_lt_of_ge (le_of_lt ha.1) (h i))
        (fun h=>not_lt_of_ge (le_of_lt ha.2) (h j)))
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Actual local symbol satisfies every smoothness and mixed-derivative
Marcinkiewicz hypothesis of the paper, not simply a bound for formal numbers. -/
theorem actualSimplexLocal_Marcinkiewicz {n : ℕ} {lam : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m) :
    ActualMarcinkiewiczCondition n A (actualSimplexLocal lam m) :=
  ⟨actualSimplexLocal_measurable lam hm.1, actualSimplexLocal_norm hlam hlams hm,
    fun _ hη=>actualSimplexLocal_contDiffAt hlam hlams hm hη,
    fun _ hη _ hk idx=>actualSimplexLocal_Marcinkiewicz_bound hlam hlams hm hη hk idx⟩

end
end R411
