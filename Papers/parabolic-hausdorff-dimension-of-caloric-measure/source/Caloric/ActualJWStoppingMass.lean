import Caloric.ActualJWStoppedGrowth
import Caloric.ActualJWStoppingArithmetic

/-! The exact finite mass-propagation and packing consequence of
the original local replacement comparison. The two local comparison
inequalities are explicit premises here, to be separately discharged
by the true analytic disk/annulus lemma. The theorem proves global
(2.1) and the untouched original-cell mass lower bound without
assuming either global result. Source-only. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def retainedHeavy (C:JWStoppingState N k O A):Finset (JWGridSquare N):=
  C.active.filter (fun P=>P∈C.history)

def retainedOriginal (C:JWStoppingState N k O A):Finset (JWGridSquare N):=
  C.active.filter (fun P=>P∈O∧P∉C.history)

/-- The two genuinely local lower comparison inequalities,
with the pre/post actual harmonic measures to be plugged in. -/
def localMassComparison
    (ν:JWStoppingState N k O A→Measure (Fin 2→ℝ))
    (R:JWStoppingState N k O A→JWGridSquare N→ℝ)
    (M c:ℝ)(hFine:∀P∈O,(P.level:ℕ)=N):Prop:=
  ∀C (Q:JWGridSquare N)(hQ:C.largestHeavy (ν C) M Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell)
    (hr:0<R C Q)(hrSmall:R C Q<(Q.unitSide:ℝ)/2),
    let D:=C.replace hFine Q hQ.1.1 hx (R C Q) hr hrSmall
    c*(ν C Q.cell).toReal≤(ν D Q.cell).toReal ∧
      ∀P∈survivors C.active Q k,(ν C P.cell).toReal≤(ν D P.cell).toReal

theorem step_mass_propagation
    (ν:JWStoppingState N k O A→Measure (Fin 2→ℝ))
    (R:JWStoppingState N k O A→JWGridSquare N→ℝ)
    {M c:ℝ}(hc:0≤c)(hFine:∀P∈O,(P.level:ℕ)=N)
    (hLocal:localMassComparison ν R M c hFine)
    (w:JWGridSquare N→ℝ)
    {C D:JWStoppingState N k O A}
    (hStep:actualStep ν R M hFine C D)
    (hHeavy:∀P∈C.retainedHeavy,c*M*P.side≤(ν C P.cell).toReal)
    (hOrig:∀P∈C.retainedOriginal,c*w P≤(ν C P.cell).toReal):
    (∀P∈D.retainedHeavy,c*M*P.side≤(ν D P.cell).toReal)∧
    (∀P∈D.retainedOriginal,c*w P≤(ν D P.cell).toReal):=by
  obtain ⟨Q,hQ,hx,hr,hs,rfl⟩:=hStep
  let D:=C.replace hFine Q hQ.1.1 hx (R C Q) hr hs
  obtain ⟨hNew,hSurv⟩:=hLocal C Q hQ hx hr hs
  constructor
  · intro P hP
    obtain ⟨hPa,hPh⟩:=Finset.mem_filter.mp hP
    rcases Finset.mem_insert.mp hPa with hPQ|hPs
    · subst P
      exact (by nlinarith [mul_le_mul_of_nonneg_left hQ.1.2 hc] :
        c*M*Q.side≤c*(ν C Q.cell).toReal).trans hNew
    · have hn:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ hPs)
      have hOld:P∈C.history:=(Finset.mem_insert.mp hPh).resolve_left hn
      exact (hHeavy P (Finset.mem_filter.mpr
        ⟨survivors_subset C.active Q k hPs,hOld⟩)).trans (hSurv P hPs)
  · intro P hP
    obtain ⟨hPa,hPO,hPH⟩:=Finset.mem_filter.mp hP
    have hn:P≠Q:=fun h=>hPH (h.symm ▸ Finset.mem_insert_self Q C.history)
    have hPs:P∈survivors C.active Q k:=(Finset.mem_insert.mp hPa).resolve_left hn
    have hOld:P∉C.history:=fun h=>hPH (Finset.mem_insert_of_mem h)
    exact (hOrig P (Finset.mem_filter.mpr
      ⟨survivors_subset C.active Q k hPs,hPO,hOld⟩)).trans (hSurv P hPs)

theorem run_mass_propagation
    (ν:JWStoppingState N k O A→Measure (Fin 2→ℝ))
    (R:JWStoppingState N k O A→JWGridSquare N→ℝ)
    {M c:ℝ}(hc:0≤c)(hFine:∀P∈O,(P.level:ℕ)=N)
    (hLocal:localMassComparison ν R M c hFine)
    (w:JWGridSquare N→ℝ)
    {C D:JWStoppingState N k O A}
    (hRun:Relation.ReflTransGen (actualStep ν R M hFine) C D)
    (hHeavy:∀P∈C.retainedHeavy,c*M*P.side≤(ν C P.cell).toReal)
    (hOrig:∀P∈C.retainedOriginal,c*w P≤(ν C P.cell).toReal):
    (∀P∈D.retainedHeavy,c*M*P.side≤(ν D P.cell).toReal)∧
    (∀P∈D.retainedOriginal,c*w P≤(ν D P.cell).toReal):=by
  induction hRun with
  | refl => exact ⟨hHeavy,hOrig⟩
  | tail hRun hStep ih =>
    exact step_mass_propagation ν R hc hFine hLocal w hStep ih.1 ih.2

theorem actual_active_cell_mass_sum
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    (S:Finset (JWGridSquare N))(hS:S⊆C.active):
    ∑P∈S,(μ P.cell).toReal≤1:=by
  have hDisj:(↑S:Set (JWGridSquare N)).PairwiseDisjoint JWGridSquare.cell:=by
    intro P hP Q hQ hne
    exact (C.annuli P (hS hP) Q (hS hQ) hne).mono_left (cell_subset_expanded P k)
  rw [←ENNReal.toReal_sum (fun P hP=>measure_ne_top μ _),
    ←measure_biUnion_finset hDisj (fun Q _=>Q.cell_measurable)]
  have hh:μ (⋃P∈S,P.cell)≤1:=(measure_mono (Set.subset_univ _)).trans_eq measure_univ
  simpa using (ENNReal.toReal_mono (by norm_num: (1:ℝ≥0∞)≠∞) hh)

theorem actual_retained_heavy_length_sum
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    {M c:ℝ}(hM:0<M)(hc:0<c)
    (hHeavy:∀P∈C.retainedHeavy,c*M*P.side≤(μ P.cell).toReal):
    ∑P∈C.retainedHeavy,P.side≤1/(c*M):=
  jw_heavy_lengths_le C.retainedHeavy JWGridSquare.side (fun P=>(μ P.cell).toReal)
    hM hc hHeavy (C.actual_active_cell_mass_sum μ _ (Finset.filter_subset _ _))

end JWStoppingState
#print axioms JWStoppingState.step_mass_propagation
#print axioms JWStoppingState.run_mass_propagation
#print axioms JWStoppingState.actual_active_cell_mass_sum
#print axioms JWStoppingState.actual_retained_heavy_length_sum
end Caloric.Actual
