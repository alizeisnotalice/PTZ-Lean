import Caloric.ActualCanonicalSideComparison

/-! Sum the actual positive decompositions of the physical whole
time+label laws. The unmatched placement strips are charged by true
Gaussian mass, both compact and point hull residuals by the band
union, and corresponding left/right common sublaws by the actual
nested interval and shift bounds. This is source Lemma 8's literal
single-attempt bound, not yet its repeated-clock average. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function Real

variable {n:ℕ}{E:Type*}[MeasurableSpace E]

lemma actual_compact_array_gap_sides (A:ActualOrderedContactArray n E){ξ:ℝ}
    (hA:∀i,A.l i=A.r i-ξ)(μ:Measure ℝ)(g:GapIndex n):
    A.gapLaw μ g=canonicalCompactSide A.r ξ A.e μ false g+canonicalCompactSide A.r ξ A.e μ true g := by
  cases g <;> simp [ActualOrderedContactArray.gapLaw,ActualOrderedContactArray.gap,finiteHullGap,
    canonicalCompactSide,canonicalCompactActive,hA]

lemma actual_point_array_gap_sides (A:ActualOrderedContactArray n E)
    (hA:A.l=A.r)(μ:Measure ℝ)(g:GapIndex n):
    A.gapLaw μ g=canonicalPointSide A.r A.e μ (canonicalAlignmentActive A.r false) false g+
      canonicalPointSide A.r A.e μ (canonicalAlignmentActive A.r true) true g:=by
  cases g <;> simp [ActualOrderedContactArray.gapLaw,ActualOrderedContactArray.gap,finiteHullGap,
    canonicalPointSide,canonicalAlignmentActive,hA]

lemma actual_canonical_hull_sub_bands (A:ActualOrderedContactArray n E){ξ:ℝ}(hξ:0≤ξ)
    (hA:∀i,A.l i=A.r i-ξ):
    A.hull⊆canonicalAlignmentBands A.r ξ:=by
  intro u hu
  obtain ⟨i,hi⟩:=mem_iUnion.mp hu
  refine mem_iUnion.mpr ⟨i,?_⟩
  have hL:=hi.1
  rw [hA i] at hL
  exact ⟨hL,by linarith [hi.2]⟩

lemma actual_point_hull_sub_bands (A:ActualOrderedContactArray n E){ξ:ℝ}(hξ:0≤ξ)
    (hA:A.l=A.r):A.hull⊆canonicalAlignmentBands A.r ξ:=by
  intro u hu
  obtain ⟨i,hi⟩:=mem_iUnion.mp hu
  rw [hA] at hi
  exact mem_iUnion.mpr ⟨i,⟨by linarith [hi.1],by linarith [hi.2]⟩⟩

/-- Positive excess pieces have only their real mass in the error. -/
lemma actual_tv_add_excess {Y:Type*}[MeasurableSpace Y]
    (P Q X:Measure Y)[IsFiniteMeasure P][IsFiniteMeasure Q][IsFiniteMeasure X]:
    signedMeasureTV P (Q+X)≤signedMeasureTV P Q+X univ:=by
  have h: P=P+0:=by simp
  rw [signedMeasureTV_congr h rfl]
  apply (actual_signed_tv_add_le P Q 0 X).trans
  exact add_le_add le_rfl (by simpa using actual_signed_tv_bound (μ:=0) (ν:=X))

/-- Entire finite marked law comparison with no cardinal factor.
One true rightmost array lies in the compact groups C. Each side
is matched independently while preserving the exact label and
elapsed static first-hit time. -/
theorem actual_canonical_full_tv
    (A P:ActualOrderedContactArray n E)(hP:P.l=P.r)(hR:A.r=P.r)(he:A.e=P.e)
    {B ξ:ℝ}(hB:0 < B)(hξ:0≤ξ)(hSmall:ξ≤B/2)(hA:∀i,A.l i=A.r i-ξ)
    (hAdj:∀i:Fin n,B≤A.r i.succ-A.r i.castSucc)
    {x y:ℝ}(hMeans:x≤y∧y-ξ≤x){h:ℝ≥0}(hh:0 < h)
    (hBand:∀z:ℝ,(gaussianReal z (2*h)) (canonicalAlignmentBands A.r ξ)≤ENNReal.ofReal (8*ξ/√(h:ℝ))):
    signedMeasureTV (actualClosureMarkedLaw A.C A.label x h) (actualClosureMarkedLaw P.C P.label y h)≤
       ENNReal.ofReal (16*ξ/√(h:ℝ))+
       (ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*(h:ℝ)))+ENNReal.ofReal (8*ξ/√(h:ℝ)))+
       (ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*(h:ℝ)))+ENNReal.ofReal (8*ξ/√(h:ℝ))) := by
  classical
  let p:=A.r
  let e:=A.e
  let μ:=gaussianReal x (2*h)
  let ν:=gaussianReal y (2*h)
  let Cost (side:Bool)(g:GapIndex n):ℝ≥0∞:=
    signedMeasureTV (canonicalCompactSide p ξ e μ side g)
      (canonicalPointSide p e ν (canonicalAlignmentDomain p ξ side) side g)
      +ν (canonicalAlignmentDiscard p ξ side g)
  have hCost:∀side,∑g:GapIndex n,Cost side g≤
      ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*(h:ℝ)))+ENNReal.ofReal (8*ξ/√(h:ℝ)):=by
    intro side
    unfold Cost
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · exact actual_canonical_side_common_sum p e hB hξ hSmall hAdj hMeans hh side
    · exact (canonicalAlignmentDiscard_mass_sum p hξ (fun i=>by linarith [hAdj i]) side ν).trans (hBand y)
  have hOne (side:Bool)(g:GapIndex n):
      signedMeasureTV (canonicalCompactSide p ξ e μ side g)
        (canonicalPointSide p e ν (canonicalAlignmentActive p side) side g)≤Cost side g:=by
    rw [signedMeasureTV_congr rfl (canonicalPointSide_split p hξ e ν side g)]
    exact (actual_tv_add_excess _ _ _).trans (add_le_add le_rfl (canonicalPointSide_mass_le p e ν _ side g))
  have hPiece:∀g:GapIndex n,signedMeasureTV (A.gapLaw μ g) (P.gapLaw ν g)≤Cost false g+Cost true g:=by
    intro g
    have hL:=actual_compact_array_gap_sides A hA μ g
    have hQ:=actual_point_array_gap_sides P hP ν g
    rw [←hR,←he] at hQ
    rw [signedMeasureTV_congr hL hQ]
    exact (actual_signed_tv_add_le _ _ _ _).trans (add_le_add (hOne false g) (hOne true g))
  have hμ:actualClosureMarkedLaw A.C A.label x h=
      A.hullResidual μ+∑g:GapIndex n,A.gapLaw μ g:=
    (actual_closureMarkedLaw_bind A.closed A.labelMeasurable x h).trans (A.actual_array_marked_output μ)
  have hν:actualClosureMarkedLaw P.C P.label y h=
      P.hullResidual ν+∑g:GapIndex n,P.gapLaw ν g:=
    (actual_closureMarkedLaw_bind P.closed P.labelMeasurable y h).trans (P.actual_array_marked_output ν)
  have hM:A.hullResidual μ univ≤ENNReal.ofReal (8*ξ/√(h:ℝ)):=
    (A.hullResidual_mass μ).trans ((measure_mono (actual_canonical_hull_sub_bands A hξ hA)).trans (hBand x))
  have hN:P.hullResidual ν univ≤ENNReal.ofReal (8*ξ/√(h:ℝ)):=by
    have he:=actual_point_hull_sub_bands P hξ hP
    rw [←hR] at he
    exact (P.hullResidual_mass ν).trans ((measure_mono he).trans (hBand y))
  have hBad:A.hullResidual μ univ+P.hullResidual ν univ≤ENNReal.ofReal (16*ξ/√(h:ℝ)):=by
    apply (add_le_add hM hN).trans_eq
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  calc
    _≤A.hullResidual μ univ+P.hullResidual ν univ+∑g:GapIndex n,(Cost false g+Cost true g):=
      actual_segmented_output_tv Finset.univ _ _ _ _ _ _ hμ hν
        (fun g=>Cost false g+Cost true g) (fun g _=>hPiece g)
    _=_:=by rw [Finset.sum_add_distrib,←add_assoc] 
    _≤_:=add_le_add (add_le_add hBad (hCost false)) (hCost true)

/-- Source numerical cap for the true full marked comparison. -/
lemma actual_canonical_full_constant {B ξ:ℝ}(hB:0 < B)(hξ:0≤ξ){h:ℝ}(hh:0 < h):
       ENNReal.ofReal (16*ξ/√h)+
       (ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*h))+ENNReal.ofReal (8*ξ/√h))+
       (ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*h))+ENNReal.ofReal (8*ξ/√h))≤
       ENNReal.ofReal (256*ξ*(h^(-1/2:ℝ)+1/B)):=by
  have h1:0≤16*ξ/√h:=by positivity
  have h2:0≤2*ξ/B:=by positivity
  have h3:0≤2*ξ/√(π*h):=by positivity
  have h4:0≤8*ξ/√h:=by positivity
  rw [←ENNReal.ofReal_add h2 h3,←ENNReal.ofReal_add (add_nonneg h2 h3) h4,
    ←ENNReal.ofReal_add h1 (add_nonneg (add_nonneg h2 h3) h4),
    ←ENNReal.ofReal_add (add_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4)) (add_nonneg (add_nonneg h2 h3) h4)]
  apply ENNReal.ofReal_le_ofReal
  have hs:√h≤√(π*h):=sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right (show 1≤π from by linarith [Real.pi_gt_three]) hh.le])
  have hdiv:2*ξ/√(π*h)≤2*ξ/√h:=div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 hh) hs
  rw [show (-1/2:ℝ)= -(1/2) by ring,rpow_neg hh.le,←sqrt_eq_rpow]
  have he:256*ξ*((√h)⁻¹+1/B)=256*ξ/√h+256*ξ/B:=by ring
  rw [he]
  simp only [mul_div_assoc] at hdiv ⊢
  linarith [show 0≤ξ/√h from by positivity,show 0≤ξ/B from by positivity]

end Caloric.Actual
