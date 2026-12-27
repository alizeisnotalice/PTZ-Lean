import Caloric.ActualOrderedStaticPieces

/-! Canonical source rightmost representatives: a compact group hull
is [p_i−ξ,p_i]. The actual left/right common aligned placement
families are disjoint subsets of the real representative gaps. Each
discarded strip lies in an actual ξ-neighbourhood of a representative.
These finite geometry facts enable an error bound independent of
the number of labels. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function Real

variable {n:ℕ}

def canonicalAlignmentDomain (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool):GapIndex n → Set ℝ
  | .left=>if side=false then Iio (p 0) else ∅
  | .interior i=>if side=false then Ioo (p i.castSucc) (p i.succ-ξ)
    else Ioo (p i.castSucc+ξ) (p i.succ)
  | .right=>if side=true then Ioi (p (Fin.last n)) else ∅

def canonicalAlignmentActive (p:Fin (n+1) → ℝ)(side:Bool):GapIndex n → Set ℝ
  | .left=>if side=false then Iio (p 0) else ∅
  | .interior i=>Ioo (p i.castSucc) (p i.succ)
  | .right=>if side=true then Ioi (p (Fin.last n)) else ∅

def canonicalAlignmentDiscard (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):Set ℝ:=
  canonicalAlignmentActive p side g\canonicalAlignmentDomain p ξ side g

def canonicalAlignmentShift (ξ:ℝ)(side:Bool):GapIndex n → ℝ
  | .left=>ξ
  | .interior _=>if side=false then 0 else ξ
  | .right=>0

def canonicalAlignmentBands (p:Fin (n+1) → ℝ)(ξ:ℝ):Set ℝ:=⋃i:Fin (n+1),Icc (p i-ξ) (p i+ξ)

lemma canonicalAlignmentDomain_measurable (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):
    MeasurableSet (canonicalAlignmentDomain p ξ side g):=by cases g <;> cases side <;> simp [canonicalAlignmentDomain]

lemma canonicalAlignmentActive_measurable (p:Fin (n+1) → ℝ)(side:Bool)(g:GapIndex n):
    MeasurableSet (canonicalAlignmentActive p side g):=by cases g <;> cases side <;> simp [canonicalAlignmentActive]

lemma canonicalAlignmentDiscard_measurable (p:Fin (n+1) → ℝ)(ξ:ℝ)(side:Bool)(g:GapIndex n):
    MeasurableSet (canonicalAlignmentDiscard p ξ side g):=
  (canonicalAlignmentActive_measurable p side g).diff (canonicalAlignmentDomain_measurable p ξ side g)

lemma canonicalAlignmentDomain_sub_active (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)(side:Bool)(g:GapIndex n):
    canonicalAlignmentDomain p ξ side g⊆canonicalAlignmentActive p side g:=by
  cases g with
  | left=>cases side <;> simp [canonicalAlignmentDomain,canonicalAlignmentActive]
  | right=>cases side <;> simp [canonicalAlignmentDomain,canonicalAlignmentActive]
  | interior i=>
    cases side
    · intro u hu
      change p i.castSucc < u∧u < p i.succ-ξ at hu
      exact ⟨hu.1,by linarith [hu.2]⟩
    · intro u hu
      change p i.castSucc+ξ < u∧u < p i.succ at hu
      exact ⟨by linarith [hu.1],hu.2⟩

lemma canonicalAlignmentActive_sub_gap (p:Fin (n+1) → ℝ)(side:Bool)(g:GapIndex n):
    canonicalAlignmentActive p side g⊆finiteHullGap p p g:=by
  cases g <;> cases side <;> simp [canonicalAlignmentActive,finiteHullGap]

lemma canonicalAlignmentDomain_disjoint (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ)(side:Bool):
    Pairwise (Disjoint on canonicalAlignmentDomain p ξ side):=by
  have hDis:=actual_finiteHull_gap_disjoint (l:=p) (r:=p) (fun _=>le_rfl) hAdj
  intro a b hab
  exact (hDis hab).mono ((canonicalAlignmentDomain_sub_active p hξ side a).trans
    (canonicalAlignmentActive_sub_gap p side a)) ((canonicalAlignmentDomain_sub_active p hξ side b).trans
    (canonicalAlignmentActive_sub_gap p side b))

lemma canonicalAlignmentDiscard_disjoint (p:Fin (n+1) → ℝ)(ξ:ℝ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ)(side:Bool):
    Pairwise (Disjoint on canonicalAlignmentDiscard p ξ side):=by
  have hDis:=actual_finiteHull_gap_disjoint (l:=p) (r:=p) (fun _=>le_rfl) hAdj
  intro a b hab
  exact (hDis hab).mono (diff_subset.trans (canonicalAlignmentActive_sub_gap p side a))
    (diff_subset.trans (canonicalAlignmentActive_sub_gap p side b))

lemma canonicalAlignmentDiscard_sub_bands (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)(side:Bool)(g:GapIndex n):
    canonicalAlignmentDiscard p ξ side g⊆canonicalAlignmentBands p ξ:=by
  cases g with
  | left=>cases side <;> simp [canonicalAlignmentDiscard,canonicalAlignmentActive,canonicalAlignmentDomain]
  | right=>cases side <;> simp [canonicalAlignmentDiscard,canonicalAlignmentActive,canonicalAlignmentDomain]
  | interior i=>
    intro u hu
    cases side
    · change u∈Ioo (p i.castSucc) (p i.succ)∧u∉Ioo (p i.castSucc) (p i.succ-ξ) at hu
      refine mem_iUnion.mpr ⟨i.succ,?_⟩
      have hL:p i.succ-ξ≤u:=by by_contra! h;exact hu.2 ⟨hu.1.1,h⟩
      exact ⟨hL,by linarith [hu.1.2]⟩
    · change u∈Ioo (p i.castSucc) (p i.succ)∧u∉Ioo (p i.castSucc+ξ) (p i.succ) at hu
      refine mem_iUnion.mpr ⟨i.castSucc,?_⟩
      have hU:u≤p i.castSucc+ξ:=by by_contra! h;exact hu.2 ⟨h,hu.1.2⟩
      exact ⟨by linarith [hu.1.1],hU⟩

lemma canonicalAlignmentShift_bound {ξ:ℝ}(hξ:0≤ξ)(side:Bool)(g:GapIndex n):
    0≤canonicalAlignmentShift ξ side g∧canonicalAlignmentShift ξ side g≤ξ:=by
  cases g <;> cases side <;> simp [canonicalAlignmentShift,hξ]

/-- Actual Gaussian bad strips accumulate over ONE band union. -/
theorem canonicalAlignmentDiscard_mass_sum (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ)(side:Bool)(μ:Measure ℝ):
    ∑g:GapIndex n,μ (canonicalAlignmentDiscard p ξ side g)≤μ (canonicalAlignmentBands p ξ):=by
  classical
  have hD:=canonicalAlignmentDiscard_disjoint p ξ hAdj side
  have hM:=canonicalAlignmentDiscard_measurable p ξ side
  have he:μ (⋃g:GapIndex n,canonicalAlignmentDiscard p ξ side g)=
      ∑g:GapIndex n,μ (canonicalAlignmentDiscard p ξ side g):=by
    rw [measure_iUnion hD hM,tsum_fintype]
  rw [←he]
  exact measure_mono (iUnion_subset fun g=>canonicalAlignmentDiscard_sub_bands p hξ side g)

lemma canonicalAlignmentDomain_mass_sum (p:Fin (n+1) → ℝ){ξ:ℝ}(hξ:0≤ξ)
    (hAdj:∀i:Fin n,p i.castSucc < p i.succ)(side:Bool)(μ:Measure ℝ):
    ∑g:GapIndex n,μ (canonicalAlignmentDomain p ξ side g)≤μ univ:=by
  classical
  have he:μ (⋃g:GapIndex n,canonicalAlignmentDomain p ξ side g)=
      ∑g:GapIndex n,μ (canonicalAlignmentDomain p ξ side g):=by
    rw [measure_iUnion (canonicalAlignmentDomain_disjoint p hξ hAdj side)
      (canonicalAlignmentDomain_measurable p ξ side),tsum_fintype]
  rw [←he]
  exact measure_mono (subset_univ _)

end Caloric.Actual
