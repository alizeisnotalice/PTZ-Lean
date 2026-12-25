import R411.KatzLineBase
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def katzInterval (a b : ℝ) : Set (DVec 1) := {y | y 0∈Icc a b}

lemma katzEval_eq (ξ : DVec 2) (y : DVec 1) :
    actualChartEval ξ y=ξ 0+ξ 1*y 0 := by
  unfold actualChartEval
  simp [Fin.sum_univ_one]

lemma katzInterval_interior_bounds {a b : ℝ} {x : DVec 1} (hx : x∈interior (katzInterval a b)) :
    a≤x 0 ∧ x 0≤b := show x∈katzInterval a b from interior_subset hx

lemma katzCross_exists_zero {a b : ℝ} {ξ : DVec 2} (h : ξ∈actualCrossMask (katzInterval a b)) :
    ∃ t : ℝ,a<t ∧ t<b ∧ ξ 0+ξ 1*t=0 ∧ ξ 1≠0 := by
  rcases h with ⟨x,hx,y,hy,hneg,hpos⟩
  rw [katzEval_eq] at hneg hpos
  have hx' := katzInterval_interior_bounds hx
  have hy' := katzInterval_interior_bounds hy
  have hξ : ξ 1≠0 := by intro h; simp [h] at hneg hpos; linarith
  let t := -(ξ 0)/(ξ 1)
  have ht : ξ 0+ξ 1*t=0 := by unfold t; field_simp [hξ]; ring
  refine ⟨t,?_,?_,ht,hξ⟩
  · rcases lt_or_gt_of_ne hξ with hξn|hξp
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonpos_left (H.trans hy'.1) hξn.le
      linarith
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonneg_left (H.trans hx'.1) hξp.le
      linarith
  · rcases lt_or_gt_of_ne hξ with hξn|hξp
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonpos_left (hx'.2.trans H) hξn.le
      linarith
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonneg_left (hy'.2.trans H) hξp.le
      linarith

lemma katzCross_disjoint (a b c : ℝ) :
    Disjoint (actualCrossMask (katzInterval a b)) (actualCrossMask (katzInterval b c)) := by
  rw [Set.disjoint_left]
  intro ξ h1 h2
  obtain ⟨t,ht1,ht2,hz,hn⟩ := katzCross_exists_zero h1
  obtain ⟨s,hs1,hs2,hsz,_⟩ := katzCross_exists_zero h2
  have HE : ξ 1*(t-s)=0 := by linarith
  have H := (mul_eq_zero.mp HE).resolve_left hn
  linarith

def katzComparison (a b : ℝ) (y : DVec 1) : DVec 1 :=
  katzSlopeVec (if y 0-a≤b-y 0 then a else b)

lemma katzComparison_dist {a b : ℝ} {y : DVec 1} (hy : y 0∈Icc a b) :
    ‖y-katzComparison a b y‖=min (y 0-a) (b-y 0) := by
  rw [katzSlopeNorm]
  unfold katzComparison
  simp only [PiLp.sub_apply,katzSlopeVec_apply]
  split_ifs with h
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr hy.1)]
  · rw [min_eq_right (le_of_not_ge h),abs_of_nonpos (sub_nonpos.mpr hy.2)]
    ring

lemma katzInterval_ball {a b : ℝ} {y : DVec 1} (hy : y 0∈Icc a b) :
    ball y (min 1 ‖y-katzComparison a b y‖)⊆interior (katzInterval a b) := by
  intro x hx
  rw [mem_ball,dist_eq_norm,katzSlopeNorm,katzComparison_dist hy] at hx
  have Habs : |x 0-y 0|< min (y 0-a) (b-y 0) := hx.trans_le (min_le_right _ _)
  have H1 : a<x 0 := by linarith [((abs_lt.mp (Habs.trans_le (min_le_left _ _))).1)]
  have H2 : x 0<b := by linarith [((abs_lt.mp (Habs.trans_le (min_le_right _ _))).2)]
  let U := {v : DVec 1|a<v 0 ∧ v 0<b}
  have hU : IsOpen U := (isOpen_lt continuous_const ((continuous_apply (0:Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)).inter (isOpen_lt ((continuous_apply (0:Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous) continuous_const)
  have hsub : U⊆katzInterval a b := fun v hv=>⟨hv.1.le,hv.2.le⟩
  exact interior_maximal hsub hU ⟨H1,H2⟩

def katzNormal (a : ℝ) : DVec 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Fin.cons (-a) (fun _=>1))

lemma katzNormal_nonzero (a : ℝ) : katzNormal a≠0 := by
  intro h
  have H := congrArg (fun x : DVec 2=>x 1) h
  change (1:ℝ)=0 at H
  norm_num at H

lemma katzNormal_orth (a : ℝ) : inner ℝ (katzNormal a) (actualChartDirection (katzSlopeVec a))=0 := by
  rw [← actualChartEval_eq_inner,katzEval_eq]
  change -a+1*a=0
  ring

theorem katzLocalCell_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (a b : ℝ) (y : Q→DVec 1)
    (hy : ∀ q,y q 0∈Icc a b) (hy1 : ∀ q,|y q 0|≤1) (u : ActualL2 2),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ))
          (actualFourierProjection (actualCrossMask (katzInterval a b))ᶜ (actualCrossMask_open _).measurableSet.compl u)))≤
        ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨K,hK,hFac⟩ := actualFacetSwitchLocalTheorem_proved 1 2 P
  refine ⟨9*K,by positivity,?_⟩
  intro Q instQ a b y hy hy1 u
  let C := katzInterval a b
  let z (q : Q) := katzComparison a b (y q)
  let δ (q : Q) := min 1 ‖y q-z q‖
  let normal : Fin 2→DVec 2 := Fin.cases (katzNormal a) (fun _=>katzNormal b)
  have hn (j : Fin 2) : normal j≠0 := by fin_cases j <;> exact katzNormal_nonzero _
  have horth (q : Q) : ∃ j : Fin 2,inner ℝ (normal j) (actualChartDirection (z q))=0 := by
    unfold z katzComparison
    split_ifs with h
    · exact ⟨0,katzNormal_orth a⟩
    · exact ⟨1,katzNormal_orth b⟩
  have hy2 (q : Q) (j : Fin 1) : |y q j|≤2 := by
    rw [show j=0 from Subsingleton.elim _ _]
    linarith [hy1 q]
  let v := actualFourierProjection (actualCrossMask C)ᶜ (actualCrossMask_open _).measurableSet.compl u
  have H (p : Q×PositiveRational) :
      actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ)) v=
        actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) v := by
    by_cases h : 0<δ p.1
    · exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open _).measurableSet
        (Eventually.of_forall (fun ξ hξ=>actualSmoothLow_off_cross P facetRadialCutoff.toActualLowCutoff (by exact_mod_cast p.2.property)
          (hy2 p.1) h (min_le_left _ _) le_rfl (katzInterval_ball (hy p.1)) ξ hξ)) u
    · have h0 : δ p.1=0 := le_antisymm (le_of_not_gt h) (by dsimp [δ]; positivity)
      rw [h0]
      apply actualFourierMultiplier_congr
      intro ξ
      exact (actualSmoothLow_zero P facetRadialCutoff.toActualLowCutoff _ _ ξ).symm
  change actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ)) v))≤_
  simp_rw [H]
  have HM : 1≤(Fintype.card Q:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)]
  have HB := hFac ((Fintype.card Q:ℝ)+1) 9 HM (by norm_num) (by linarith)
    (katzLineBound_one _) y z δ normal hy2 (fun _=>rfl) hn horth v
  refine HB.trans ?_
  rw [mul_comm K 9]
  apply mul_le_mul_left'
  apply ENNReal.ofReal_le_ofReal
  simpa [v,actualFourierProjection,actualMaskSymbol] using actualFourierMultiplier_norm_le
    (actualMaskSymbol (actualCrossMask C)ᶜ (actualCrossMask_open _).measurableSet.compl) u

end
end R411
