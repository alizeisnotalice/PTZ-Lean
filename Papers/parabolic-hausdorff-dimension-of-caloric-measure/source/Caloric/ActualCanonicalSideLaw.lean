import Caloric.ActualCanonicalAlignment

/-! Actual left/right static labelled time submeasures on the
canonical compact/representative complementary gaps. The expected
TV of the matched common region is controlled by the literal
nested interval law and translated Gaussian placement, with no
dependence on the number of labels. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function Real

variable {n:ℕ}{E:Type*}[MeasurableSpace E]

def canonicalCompactActive (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool):GapIndex n → Set ℝ
  | .left=>if side=false then Iio (p 0-ξ) else ∅
  | .interior i=>Ioo (p i.castSucc) (p i.succ-ξ)
  | .right=>if side=true then Ioi (p (Fin.last n)) else ∅

lemma canonicalCompactActive_measurable (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):
    MeasurableSet (canonicalCompactActive p ξ side g):=by cases g <;> cases side <;> simp [canonicalCompactActive]

lemma canonicalCompactActive_sub_gap (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):
    canonicalCompactActive p ξ side g⊆finiteHullGap (fun i=>p i-ξ) p g:=by
  cases g <;> cases side <;> simp [canonicalCompactActive,finiteHullGap]

lemma canonicalCompactActive_disjoint (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ-ξ)(side:Bool):
    Pairwise (Disjoint on canonicalCompactActive p ξ side):=by
  have hDis:=actual_finiteHull_gap_disjoint (l:=fun i=>p i-ξ) (r:=p) (fun _=>sub_le_self _ hξ) hAdj
  intro a b hab
  exact (hDis hab).mono (canonicalCompactActive_sub_gap p ξ side a) (canonicalCompactActive_sub_gap p ξ side b)

lemma canonicalCompactActive_mass_sum (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ-ξ)(side:Bool)(μ:Measure ℝ):
    (∑g:GapIndex n,μ (canonicalCompactActive p ξ side g))≤μ univ:=by
  classical
  have he:μ (⋃g:GapIndex n,canonicalCompactActive p ξ side g)=
      ∑g:GapIndex n,μ (canonicalCompactActive p ξ side g):=by
    rw [measure_iUnion (canonicalCompactActive_disjoint p hξ hAdj side)
      (canonicalCompactActive_measurable p ξ side),tsum_fintype]
  rw [←he]
  exact measure_mono (subset_univ _)

/-- Actual physical side-mark law on the compact gap after restricting
the genuine Gaussian placement to that gap/ray. -/
def canonicalCompactSide (p:Fin (n+1) → ℝ)(ξ:ℝ)(e:Fin (n+1) → E)(μ:Measure ℝ)
    (side:Bool):GapIndex n → Measure (ℝ×E)
  | .left=>if side=false then leftMarkedGapLaw (p 0-ξ) (p 0-ξ+1) (e 0)
       (μ.restrict (canonicalCompactActive p ξ side .left)) else 0
  | .interior i=>if side=false then
      leftMarkedGapLaw (p i.castSucc) (p i.succ-ξ) (e i.castSucc)
        (μ.restrict (canonicalCompactActive p ξ side (.interior i)))
    else rightMarkedGapLaw (p i.castSucc) (p i.succ-ξ) (e i.succ)
        (μ.restrict (canonicalCompactActive p ξ side (.interior i)))
  | .right=>if side=true then rightMarkedGapLaw (p (Fin.last n)-1) (p (Fin.last n)) (e (Fin.last n))
       (μ.restrict (canonicalCompactActive p ξ side .right)) else 0

/-- Genuine marked point law on arbitrary placement region D. -/
def canonicalPointSide (p:Fin (n+1) → ℝ)(e:Fin (n+1) → E)(μ:Measure ℝ)(D:GapIndex n → Set ℝ)
    (side:Bool):GapIndex n → Measure (ℝ×E)
  | .left=>if side=false then leftMarkedGapLaw (p 0) (p 0+1) (e 0) (μ.restrict (D .left)) else 0
  | .interior i=>if side=false then leftMarkedGapLaw (p i.castSucc) (p i.succ) (e i.castSucc) (μ.restrict (D (.interior i)))
       else rightMarkedGapLaw (p i.castSucc) (p i.succ) (e i.succ) (μ.restrict (D (.interior i)))
  | .right=>if side=true then rightMarkedGapLaw (p (Fin.last n)-1) (p (Fin.last n)) (e (Fin.last n)) (μ.restrict (D .right)) else 0

instance canonicalCompactSide_finite (p:Fin (n+1) → ℝ)(ξ:ℝ)(e:Fin (n+1) → E)(μ:Measure ℝ)
    [IsFiniteMeasure μ](side:Bool)(g:GapIndex n):IsFiniteMeasure (canonicalCompactSide p ξ e μ side g):=by
  cases side <;> cases g <;> simp only [canonicalCompactSide,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> infer_instance

instance canonicalPointSide_finite (p:Fin (n+1) → ℝ)(e:Fin (n+1) → E)(μ:Measure ℝ)
    [IsFiniteMeasure μ](D:GapIndex n → Set ℝ)(side:Bool)(g:GapIndex n):IsFiniteMeasure (canonicalPointSide p e μ D side g):=by
  cases side <;> cases g <;> simp only [canonicalPointSide,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> infer_instance

lemma canonicalPointSide_mass_le (p:Fin (n+1) → ℝ)(e:Fin (n+1) → E)(μ:Measure ℝ)(D:GapIndex n → Set ℝ)
    (side:Bool)(g:GapIndex n):canonicalPointSide p e μ D side g univ≤μ (D g):=by
  have hL (a b:ℝ)(i:Fin (n+1))(D:Set ℝ):leftMarkedGapLaw a b (e i) (μ.restrict D) univ≤μ D:=
    (actual_leftMarkedGapLaw_mass_le _ _ _ _).trans_eq (Measure.restrict_apply_univ _)
  have hR (a b:ℝ)(i:Fin (n+1))(D:Set ℝ):rightMarkedGapLaw a b (e i) (μ.restrict D) univ≤μ D:=
    (actual_rightMarkedGapLaw_mass_le _ _ _ _).trans_eq (Measure.restrict_apply_univ _)
  cases side <;> cases g <;> simp [canonicalPointSide,hL,hR]

lemma canonicalPointSide_split (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)(e:Fin (n+1) → E)(μ:Measure ℝ)
    (side:Bool)(g:GapIndex n):canonicalPointSide p e μ (canonicalAlignmentActive p side) side g=
    canonicalPointSide p e μ (canonicalAlignmentDomain p ξ side) side g+
      canonicalPointSide p e μ (canonicalAlignmentDiscard p ξ side) side g:=by
  let D:=canonicalAlignmentDomain p ξ side g
  let A:=canonicalAlignmentActive p side g
  let U:=canonicalAlignmentDiscard p ξ side g
  have hD:MeasurableSet D:=canonicalAlignmentDomain_measurable p ξ side g
  have hsub:D⊆A:=canonicalAlignmentDomain_sub_active p hξ side g
  have hs:μ.restrict A=μ.restrict D+μ.restrict U:=by
    have H:=Measure.restrict_add_restrict_compl (μ:=μ.restrict A) hD
    rw [Measure.restrict_restrict hD,inter_eq_left.mpr hsub,Measure.restrict_restrict hD.compl,
      inter_comm Dᶜ A] at H
    exact H.symm
  change μ.restrict (canonicalAlignmentActive p side g)=_ at hs
  cases side <;> cases g <;> simp only [canonicalPointSide,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  all_goals first | rw [hs,actual_leftMarkedGapLaw_add] | rw [hs,actual_rightMarkedGapLaw_add] | simp

/-- Exact relation of the common aligned domain and original compact
domain for each actual left/right/ray component. -/
lemma canonicalCompactActive_translate (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):
    (fun u:ℝ=>u-canonicalAlignmentShift ξ side g)⁻¹'canonicalCompactActive p ξ side g=
      canonicalAlignmentDomain p ξ side g:=by
  ext u
  cases g <;> cases side <;> simp only [canonicalAlignmentShift,canonicalCompactActive,canonicalAlignmentDomain,
    ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,Set.mem_preimage,Set.mem_Ioo,Set.mem_Iio,Set.mem_Ioi,mem_empty_iff_false]
  all_goals try (constructor <;> intro h <;> first | exact h | linarith | constructor <;> linarith [h.1,h.2])

lemma canonicalCompactActive_Gaussian_aligned (p:Fin (n+1) → ℝ)(ξ:ℝ)
    {h:ℝ≥0}(hh:0 < h)(x:ℝ)(side:Bool)(g:GapIndex n):
    Measure.map (fun u:ℝ=>u+canonicalAlignmentShift ξ side g)
      (releaseGaussianPiece x h (canonicalCompactActive p ξ side g))=
      releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (canonicalAlignmentDomain p ξ side g):=by
  rw [releaseGaussianPiece_translate x hh _ (canonicalCompactActive_measurable p ξ side g),canonicalCompactActive_translate]

lemma canonicalAligned_Gaussian_mass_eq (p:Fin (n+1) → ℝ)(ξ:ℝ)
    {h:ℝ≥0}(hh:0 < h)(x:ℝ)(side:Bool)(g:GapIndex n):
    releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (canonicalAlignmentDomain p ξ side g) univ=
      (gaussianReal x (2*h)) (canonicalCompactActive p ξ side g):=by
  have hm:Measurable (fun u:ℝ=>u+canonicalAlignmentShift ξ side g):=measurable_id.add_const _
  rw [←canonicalCompactActive_Gaussian_aligned p ξ hh x side g,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,releaseGaussianPiece,
    Measure.restrict_apply_univ]

end Caloric.Actual
