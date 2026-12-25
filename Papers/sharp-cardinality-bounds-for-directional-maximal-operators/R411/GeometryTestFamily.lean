import R411.GeometryTestVertices
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma geometryLiftedIndependent {d : ℕ} {I : Type} [Fintype I] (y : I→DVec d)
    (hy : AffineIndependent ℝ y) : LinearIndependent ℝ (fun i=>actualChartDirection (y i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 := congrArg (EuclideanSpace.proj (0:Fin (d+1))) ha
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at h0
  change (∑ i,a i*actualChartDirection (y i) 0)=0 at h0
  simp only [actualChartDirection_zero_apply,mul_one] at h0
  have h1 : ∑ i,a i•y i=0 := by
    ext j
    have H := congrArg (EuclideanSpace.proj j.succ) ha
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at H
    change (∑ i,a i*actualChartDirection (y i) j.succ)=0 at H
    simp only [actualChartDirection_succ_apply] at H
    change (EuclideanSpace.proj j) (∑ i,a i•y i)=0
    rw [map_sum]
    simpa only [map_smul,smul_eq_mul] using H
  intro i
  exact hy.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ i)

lemma geometryTestPlane_zero_card {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (hy : geometryGeneralPosition y) (ξ : DVec (d+1)) (hξ : ξ≠0) :
    (Finset.univ.filter (fun a : Q=>actualChartEval ξ (y a)=0)).card≤d := by
  by_contra! H
  let A := Finset.univ.filter (fun a : Q=>actualChartEval ξ (y a)=0)
  have hcard : Fintype.card (Fin (d+1))≤Fintype.card A := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Nat.succ_le_of_lt H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin (d+1) ↪ Q := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  let B := actualSimplexCoordinates (y ∘ f) (hy _ le_rfl f)
  apply hξ
  apply B.injective
  ext i
  rw [map_zero]
  exact (actualSimplexCoordinates_apply (y ∘ f) (hy _ le_rfl f) ξ i).trans
    (Finset.mem_filter.mp (e i).property).2

def geometryTestOrthogonal {d : ℕ} {Q : Type} (y : Q→DVec d) (e : Fin d ↪ Q) :
    Submodule ℝ (DVec (d+1)) :=
  (Submodule.span ℝ (range (fun i=>actualChartDirection (y (e i)))) )ᗮ

lemma geometryTestOrthogonal_dim {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    Module.finrank ℝ (geometryTestOrthogonal y e)=1 := by
  have hI := geometryLiftedIndependent (y ∘ e) (hy d (by omega) e)
  have H := finrank_span_eq_card hI
  let K := Submodule.span ℝ (range (fun i=>actualChartDirection (y (e i))))
  have H' : Module.finrank ℝ K=d := by simpa [K,Function.comp_apply] using H
  have h := K.finrank_add_finrank_orthogonal
  rw [H',finrank_euclideanSpace_fin] at h
  change d+Module.finrank ℝ (geometryTestOrthogonal y e)=d+1 at h
  omega

lemma geometryTestOrthogonal_ne_bot {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestOrthogonal y e≠⊥ := by
  intro H
  have h := geometryTestOrthogonal_dim y hy e
  rw [H,finrank_bot] at h
  omega

def geometryTestFamily {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) : DVec (d+1) :=
  Classical.choose ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))

lemma geometryTestFamily_mem {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestFamily y hy e∈geometryTestOrthogonal y e :=
  (Classical.choose_spec ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))).1

lemma geometryTestFamily_ne_zero {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestFamily y hy e≠0 :=
  (Classical.choose_spec ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))).2

lemma geometryTestPlane_scalar {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (ξ : DVec (d+1)) (hξ : geometryTestPlane y ξ) :
    ∃ e : Fin d ↪ Q,∃ c : ℝ,c≠0 ∧ ξ=c•geometryTestFamily y hy e := by
  obtain ⟨hξ,e,he⟩:=hξ
  let K := geometryTestOrthogonal y e
  let v := geometryTestFamily y hy e
  have hv : v∈K := geometryTestFamily_mem y hy e
  have hv0 : v≠0 := geometryTestFamily_ne_zero y hy e
  have hK : K=(ℝ ∙ v) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [finrank_span_singleton hv0]
    exact (geometryTestOrthogonal_dim y hy e).symm
  have hw : ξ∈K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩:=ha
      rw [real_inner_comm,← actualChartEval_eq_inner,he i]
    | zero=>simp
    | add a b ha hb hA hB=>rw [inner_add_left,hA,hB,add_zero]
    | smul r a ha hA=>rw [real_inner_smul_left,hA,mul_zero]
  rw [hK] at hw
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hw
  refine ⟨e,c,?_,hc.symm⟩
  intro H
  rw [H,zero_smul] at hc
  exact hξ hc.symm

lemma geometryCrossMask_neg {d : ℕ} (C : Set (DVec d)) (ξ : DVec (d+1)) :
    -ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  constructor <;> rintro ⟨a,ha,b,hb,hA,hB⟩
  · rw [actualChartEval_eq_inner,inner_neg_left] at hA hB
    exact ⟨b,hb,a,ha,by rw [actualChartEval_eq_inner]; linarith,
      by rw [actualChartEval_eq_inner]; linarith⟩
  · rw [actualChartEval_eq_inner] at hA hB
    exact ⟨b,hb,a,ha,by rw [actualChartEval_eq_inner,inner_neg_left];linarith,
      by rw [actualChartEval_eq_inner,inner_neg_left];linarith⟩

lemma geometryCrossMask_nonzero_smul {d : ℕ} (C : Set (DVec d)) (c : ℝ) (hc : c≠0)
    (ξ : DVec (d+1)) : c•ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  rcases lt_or_gt_of_ne hc with h|h
  · rw [show c•ξ=-((-c)•ξ) by rw [neg_smul,neg_neg],geometryCrossMask_neg]
    exact actualCrossMask_pos_smul C (-c) (by linarith) ξ
  · exact actualCrossMask_pos_smul C c h ξ

/-- Actual Chan finite-test reduction with strict interior crossings.
Any nonzero test direction through d labels is proportional to a member
of the finite family indexed by d-tuples. Boundary incidences are
charged separately (at most d per test direction). -/
theorem geometryTestFamily_bound {d : ℕ} {Q I : Type} [Fintype Q] [Fintype I]
    (y : Q→DVec d) (hy : geometryGeneralPosition y)
    (e : Fin (d+1) ↪ Q) (C : I→Set (DVec d))
    (p : I ↪ Q) (hp : ∀ i,y (p i)∈closure (interior (C i))) (L : ℕ)
    (hL : ∀ g : Fin d ↪ Q,(Finset.univ.filter (fun i : I=>geometryTestFamily y hy g∈actualCrossMask (C i))).card≤L)
    (ξ : DVec (d+1)) :
    (Finset.univ.filter (fun i : I=>ξ∈actualCrossMask (C i))).card≤(d+2)*(L+d) := by
  by_cases hξ : ξ=0
  · subst ξ
    have H (i : I) : (0:DVec (d+1))∉actualCrossMask (C i) := by
      rintro ⟨a,ha,b,hb,hA,hB⟩
      simp [actualChartEval_eq_inner] at hA
    simp [H]
  · obtain ⟨J,instJ,r,η,lam,hr,hJ,hSlice,hTest,hLam,hEq⟩:=
      geometryTestSlice_decompose y e (hy _ le_rfl e) ξ hξ
    let S (j : J) := Finset.univ.filter (fun i : I=>η j∈actualCrossMask (C i))
    let T (j : J) := Finset.univ.filter (fun i : I=>actualChartEval (η j) (y (p i))=0)
    have hS (j : J) : (S j).card≤L := by
      obtain ⟨g,c,hc,hEq'⟩:=geometryTestPlane_scalar y hy (η j) (hTest j)
      unfold S
      simp_rw [hEq',geometryCrossMask_nonzero_smul _ _ hc]
      exact hL g
    have hT (j : J) : (T j).card≤d := by
      refine (Finset.card_le_card_of_injOn (f:=p) ?_ ?_).trans
        (geometryTestPlane_zero_card y hy (η j) (hTest j).1)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      · intro i _ k _ h
        exact p.injective h
    have hCov : Finset.univ.filter (fun i : I=>ξ∈actualCrossMask (C i))⊆
        Finset.univ.biUnion (fun j : J=>S j∪T j) := by
      intro i hi
      obtain ⟨j,hj⟩:=geometryTest_cross_or_incidence y ξ r hr η hSlice lam hLam hEq (C i) (p i) (hp i) (Finset.mem_filter.mp hi).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
      exact hj.imp (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    refine (Finset.card_le_card hCov).trans ?_
    have H := Finset.card_biUnion_le_card_mul Finset.univ (fun j : J=>S j∪T j) (L+d)
      (fun j _=>(Finset.card_union_le _ _).trans (Nat.add_le_add (hS j) (hT j)))
    exact H.trans (by simp only [Finset.card_univ]; exact Nat.mul_le_mul_right _ hJ)


theorem geometryTestFamily_card (d : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Fin d ↪ Q)≤(Fintype.card Q)^d := by
  have H := Fintype.card_le_of_injective (fun e : Fin d ↪ Q=>(e:Fin d→Q))
    (fun a b h=>Function.Embedding.ext (fun i=>congrFun h i))
  simpa using H
end
end R411
