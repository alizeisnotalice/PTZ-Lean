import Caloric.ActualPairGlobalJensen
import Caloric.ActualPairSameSide
import Caloric.ActualPairCycleFinalMoment
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Actual reflection, same-side dominance and convex splitting.
All split output densities arise from the true joint accepted-hit law.
No pointwise mixing assumption and no diagonal term is dropped. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

lemma pairPoint_neg (side:Bool) : -pairPoint side=pairPoint (!side) := by
  apply_fun (fun x:Spatial 1=>x 0)
  · cases side <;> simp [pairPoint_coord,pairPointCoord,pairLeftPoint,pairRightPoint] <;> ring
  · intro x y h
    ext i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    exact h

lemma pairPoint_coord_iff (x:Spatial 1) (side:Bool) :
    x=pairPoint side↔x 0=pairPointCoord side := by
  constructor
  · rintro rfl;exact pairPoint_coord side
  · intro h
    ext i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    rw [h,pairPoint_coord]

lemma pairRunTest_eq_sideTest (w:RenewalPhase) (origin dest:Bool) (f:ℝ→ℝ≥0∞) (s:ℝ) (p:SpatialPath 1) :
    (if (s,p)∈pairRunEvent origin dest w then f (pairRunRecord origin w (s,p)).1 else 0)=
      pairSideTest pairRightPoint w dest f ((s,pairPoint origin),p) := by
  unfold pairRunEvent pairRunDuration pairRunRecord pairRun pairSideTest physicalPair
  simp only [mem_setOf_eq,pairPoint_coord_iff,pairPointCoord]
  have hL:pairLeftPoint= -pairRightPoint:=by unfold pairLeftPoint pairRightPoint;ring
  rw [hL]

lemma actual_pair_right_left_test_dominate (w:RenewalPhase) {f:ℝ→ℝ≥0∞} (hf:Measurable f) (s:ℝ) :
    (∫⁻p,if (s,p)∈pairRunEvent false true w then f (pairRunRecord false w (s,p)).1 else 0∂wienerMeasure 1)≤
      ∫⁻p,if (s,p)∈pairRunEvent false false w then f (pairRunRecord false w (s,p)).1 else 0∂wienerMeasure 1 := by
  simp_rw [pairRunTest_eq_sideTest]
  exact actual_pair_same_side_dominates (a:=pairRightPoint) (by norm_num [pairRightPoint,pairWidth]) w (s,pairPoint false)
    (pairPoint_coord false) hf

lemma pairRun_reflection_integral (w:RenewalPhase) (side:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f) (s:ℝ) :
    (∫⁻p,if (s,p)∈pairRunEvent true side w then f (pairRunRecord true w (s,p)).1 else 0∂wienerMeasure 1)=
      ∫⁻p,if (s,p)∈pairRunEvent false (!side) w then f (pairRunRecord false w (s,p)).1 else 0∂wienerMeasure 1 := by
  simp_rw [pairRunTest_eq_sideTest]
  let F (p:SpatialPath 1):=pairSideTest pairRightPoint w side f ((s,pairPoint true),p)
  have hF:Measurable F:=(pairSideTest_measurable pairRightPoint w side hf).comp (measurable_const.prodMk measurable_id)
  have hm:=actual_wiener_neg (wienerLaw_actual 1)
  calc
    _=∫⁻p,F p∂Measure.map (fun p:SpatialPath 1=> -p) (wienerMeasure 1) := by rw [hm]
    _=∫⁻p,F (-p)∂wienerMeasure 1 := lintegral_map hF spatialPath_neg_measurable
    _=_ := by
      apply lintegral_congr
      intro p
      unfold F
      cases side
      · simpa [pairPoint_neg] using pairSideTest_reflect pairRightPoint w f (s,pairPoint false) p
      · have h:=pairSideTest_reflect pairRightPoint w f (s,pairPoint true) (-p)
        simpa [pairPoint_neg] using h.symm

lemma pairPureAction_same_dominates_ae {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    pairPureAction true f≤ᵐ[pairOutputReference] pairPureAction false f := by
  haveI : SigmaFinite pairOutputReference := by unfold pairOutputReference;infer_instance
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (pairPureAction_measurable true hf).aemeasurable
  intro B hB _
  rw [←withDensity_apply _ hB,←withDensity_apply _ hB,←pairPureAction_actual_density true hf,
    ←pairPureAction_actual_density false hf,←lintegral_indicator_one hB,←lintegral_indicator_one hB]
  let g:=B.indicator (1:PairOutput→ℝ≥0∞)
  have hg:Measurable g:=Measurable.indicator measurable_const hB
  change (∫⁻y,g y∂Measure.map Prod.fst ((pairGlobalJoint false true).withDensity (f∘Prod.snd)))≤
    ∫⁻y,g y∂Measure.map Prod.fst ((pairGlobalJoint false false).withDensity (f∘Prod.snd))
  rw [pairPureContact_actual_integral false true hf hg,pairPureContact_actual_integral false false hf hg]
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro s
  let G(t:ℝ):=g (w,t)
  have hG:Measurable G:=hg.comp (measurable_const.prodMk measurable_id)
  exact mul_le_mul' le_rfl (actual_pair_right_left_test_dominate w hG s)

/-- True left-start law is precisely the right-start law with the
labels reversed. This holds for every Borel output test. -/
theorem pairLeftAction_actual_density (side:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    Measure.map Prod.fst ((pairGlobalJoint true side).withDensity (f∘Prod.snd))=
      pairOutputReference.withDensity (pairPureAction (!side) f) := by
  rw [←pairPureAction_actual_density (!side) hf]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [pairPureContact_actual_integral true side hf hg,pairPureContact_actual_integral false (!side) hf hg]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro s
  let G(t:ℝ):=g (w,t)
  have hG:Measurable G:=hg.comp (measurable_const.prodMk measurable_id)
  exact congrArg (fun u:ℝ≥0∞=>f s*u) (pairRun_reflection_integral w side hG s)

lemma pairPureAction_add_ae (side:Bool) {f g:ℝ→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    pairPureAction side (f+g)=ᵐ[pairOutputReference] pairPureAction side f+pairPureAction side g := by
  haveI : SigmaFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  apply (withDensity_eq_iff_of_sigmaFinite (pairPureAction_measurable side (hf.add hg)).aemeasurable
    ((pairPureAction_measurable side hf).add (pairPureAction_measurable side hg)).aemeasurable).mp
  rw [withDensity_add_left (pairPureAction_measurable side hf),←pairPureAction_actual_density side hf,
    ←pairPureAction_actual_density side hg,←pairPureAction_actual_density side (hf.add hg),
    show ((f+g)∘Prod.snd:PairOutput×ℝ→ℝ≥0∞)=(f∘Prod.snd)+(g∘Prod.snd) from rfl,
    withDensity_add_left (hf.comp measurable_snd),Measure.map_add _ _ measurable_fst]

/-- Convex comparison for any split of two nonnegative densities
between the pure extremes with the same total. All extended-real
edge cases, including infinite values, are treated. -/
lemma two_extreme_power_comparison {q:ℝ} (hq:1<q) {A B X Y:ℝ≥0∞}
    (hBA:B≤A) (hX:B≤X∧X≤A) (hY:B≤Y∧Y≤A) (hSum:X+Y=A+B) : X^q+Y^q≤A^q+B^q := by
  by_cases hA:A=⊤
  · rw [hA,ENNReal.top_rpow_of_pos (by linarith),top_add]
    exact le_top
  have hB:=ne_top_of_le_ne_top hA hBA
  have hXF:=ne_top_of_le_ne_top hA hX.2
  have hYF:=ne_top_of_le_ne_top hA hY.2
  let a:=A.toReal;let b:=B.toReal;let x:=X.toReal;let y:=Y.toReal
  have h0:0≤b:=ENNReal.toReal_nonneg
  have hbA:b≤a:=ENNReal.toReal_mono hA hBA
  have hx:b≤x∧x≤a:=⟨ENNReal.toReal_mono hXF hX.1,ENNReal.toReal_mono hA hX.2⟩
  have hy:b≤y∧y≤a:=⟨ENNReal.toReal_mono hYF hY.1,ENNReal.toReal_mono hA hY.2⟩
  have hS:x+y=a+b:=by
    have h:=congrArg ENNReal.toReal hSum
    rw [ENNReal.toReal_add hXF hYF,ENNReal.toReal_add hA hB] at h
    exact h
  have hR:x^q+y^q≤a^q+b^q := by
    rcases hbA.eq_or_lt with h|h
    · have hxE:x=a:=by linarith [hx.1,hx.2]
      have hyE:y=a:=by linarith [hy.1,hy.2]
      rw [hxE,hyE,h]
    · let lam:ℝ:=(x-b)/(a-b)
      have hlam0:0≤lam:=div_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 h.le)
      have hlam1:lam≤1:=(div_le_one₀ (sub_pos.2 h)).2 (by linarith [hx.2])
      have hDen:(a-b)≠0:=ne_of_gt (sub_pos.2 h)
      have hXE:lam*a+(1-lam)*b=x:=by unfold lam;field_simp [hDen];ring
      have hYE:(1-lam)*a+lam*b=y:=by unfold lam;field_simp [hDen];nlinarith [hS]
      have hConv:=convexOn_rpow hq.le
      have h1:=hConv.2 (show a∈Ici 0 from h0.trans hbA) (show b∈Ici 0 from h0)
        hlam0 (sub_nonneg.2 hlam1) (by ring : lam+(1-lam)=1)
      have h2:=hConv.2 (show a∈Ici 0 from h0.trans hbA) (show b∈Ici 0 from h0)
        (sub_nonneg.2 hlam1) hlam0 (by ring : (1-lam)+lam=1)
      simp only [smul_eq_mul] at h1 h2
      rw [hXE] at h1;rw [hYE] at h2
      linarith
  have hq0:0≤q:=by linarith
  have hxp:=ENNReal.rpow_ne_top_of_nonneg hq0 hXF
  have hyp:=ENNReal.rpow_ne_top_of_nonneg hq0 hYF
  have hap:=ENNReal.rpow_ne_top_of_nonneg hq0 hA
  have hbp:=ENNReal.rpow_ne_top_of_nonneg hq0 hB
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hxp,hyp⟩) (ENNReal.add_ne_top.mpr ⟨hap,hbp⟩)).mp
  rw [ENNReal.toReal_add hxp hyp,ENNReal.toReal_add hap hbp,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow,
    ←ENNReal.toReal_rpow,←ENNReal.toReal_rpow]
  exact hR

/-- Borel outputs of a genuinely split physical input. -/
def pairSplitAction (side:Bool) (f g:ℝ→ℝ≥0∞) (y:PairOutput):ℝ≥0∞ :=
  pairPureAction side f y+pairPureAction (!side) g y

lemma pairSplitAction_measurable (side:Bool) {f g:ℝ→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    Measurable (pairSplitAction side f g) := (pairPureAction_measurable side hf).add (pairPureAction_measurable (!side) hg)

theorem pairSplitAction_actual_density (side:Bool) {f g:ℝ→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    Measure.map Prod.fst ((pairGlobalJoint false side).withDensity (f∘Prod.snd))+
      Measure.map Prod.fst ((pairGlobalJoint true side).withDensity (g∘Prod.snd))=
        pairOutputReference.withDensity (pairSplitAction side f g) := by
  rw [pairPureAction_actual_density side hf,pairLeftAction_actual_density side hg]
  exact (withDensity_add_left (pairPureAction_measurable side hf) _).symm

lemma pairSplitAction_power_AE {q:ℝ} (hq:1<q) {f g:ℝ→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    ∀ᵐy∂pairOutputReference,(pairSplitAction false f g y)^q+(pairSplitAction true f g y)^q≤
      (pairPureAction false (f+g) y)^q+(pairPureAction true (f+g) y)^q := by
  filter_upwards [pairPureAction_same_dominates_ae hf,pairPureAction_same_dominates_ae hg,
    pairPureAction_add_ae false hf hg,pairPureAction_add_ae true hf hg] with y hF hG h0 h1
  let A := pairPureAction false (f+g) y
  let B := pairPureAction true (f+g) y
  let X := pairSplitAction false f g y
  let Y := pairSplitAction true f g y
  have hBA:B≤A:=by unfold A B;rw [h0,h1];exact add_le_add hF hG
  have hX:B≤X∧X≤A:=by unfold A B X pairSplitAction;rw [h0,h1];exact ⟨add_le_add hF le_rfl,add_le_add le_rfl hG⟩
  have hY:B≤Y∧Y≤A:=by unfold A B Y pairSplitAction;rw [h0,h1];exact ⟨add_le_add le_rfl hG,add_le_add hF le_rfl⟩
  have hS:X+Y=A+B:=by unfold X Y A B pairSplitAction;rw [h0,h1];simp only [Bool.not_false,Bool.not_true,Pi.add_apply];ac_rfl
  exact two_extreme_power_comparison hq hBA hX hY hS

end Caloric.Actual
