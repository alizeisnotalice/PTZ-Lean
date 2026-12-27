import Caloric.ActualJWStateLocalMain
/-! Actual terminal Jones--Wolff disk state: genuine harmonic
measure, exact stopped linear growth, heavy length O(M^-1),
preserved original masses, and unchanged original disk radii.
All local measure/radius conditions have been discharged by the
actual analytic Main Lemma and actual compact geometry. Source-only. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def actualInitialState
    (r:JWGridSquare N→ℝ)
    (hAnn:∀P∈O,∀Q∈O,P≠Q→Disjoint (P.expanded k) Q.cell)
    (hR:∀P∈O,0<r P∧r P<(P.unitSide:ℝ)/2):
    JWStoppingState N k O A where
  active:=O
  history:=∅
  radius:=r
  history_allowed:=Finset.empty_subset _
  origin:=fun _ h=>Or.inl h
  contains_original:=fun P h=>⟨P,h,Subset.rfl⟩
  no_old_ancestor:=by simp
  annuli:=hAnn
  positive_radius:=fun P h=>(hR P h).1
  small_radius:=fun P h=>(hR P h).2
  cover:=by
    intro P hP
    exact ⟨P,hP,Or.inl rfl,closed_mono P (by omega)⟩

theorem actualStep_active_nonempty
    {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}
    {M:ℝ}{hFine:∀P∈O,(P.level:ℕ)=N}
    {C D:JWStoppingState N k O A}(h:actualStep ν R M hFine C D):
    D.active.Nonempty:=by
  obtain ⟨Q,hQ,hx,hr,hs,rfl⟩:=h
  exact ⟨Q,Finset.mem_insert_self _ _⟩

theorem actualRun_active_nonempty
    {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}
    {M:ℝ}{hFine:∀P∈O,(P.level:ℕ)=N}
    {C D:JWStoppingState N k O A}
    (h:Relation.ReflTransGen (actualStep ν R M hFine) C D)
    (hC:C.active.Nonempty):D.active.Nonempty:=by
  induction h with
  | refl => exact hC
  | tail _ hStep _ => exact actualStep_active_nonempty hStep

theorem actualStep_original_radius
    {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}
    {M:ℝ}{hFine:∀P∈O,(P.level:ℕ)=N}
    {C D:JWStoppingState N k O A}
    (h:actualStep ν R M hFine C D)
    (r:JWGridSquare N→ℝ)
    (hC:∀P∈C.retainedOriginal,C.radius P=r P):
    ∀P∈D.retainedOriginal,D.radius P=r P:=by
  obtain ⟨Q,hQ,hx,hr,hs,rfl⟩:=h
  intro P hP
  obtain ⟨hPa,hPO,hPH⟩:=Finset.mem_filter.mp hP
  have hn:P≠Q:=fun h=>hPH (h.symm ▸ Finset.mem_insert_self Q C.history)
  have hPs:P∈survivors C.active Q k:=(Finset.mem_insert.mp hPa).resolve_left hn
  have hOld:P∉C.history:=fun h=>hPH (Finset.mem_insert_of_mem h)
  change Function.update C.radius Q (R C Q) P=r P
  rw [Function.update_of_ne hn]
  exact hC P (Finset.mem_filter.mpr ⟨survivors_subset _ _ _ hPs,hPO,hOld⟩)

theorem actualRun_original_radius
    {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}
    {M:ℝ}{hFine:∀P∈O,(P.level:ℕ)=N}
    {C D:JWStoppingState N k O A}
    (h:Relation.ReflTransGen (actualStep ν R M hFine) C D)
    (r:JWGridSquare N→ℝ)
    (hC:∀P∈C.retainedOriginal,C.radius P=r P):
    ∀P∈D.retainedOriginal,D.radius P=r P:=by
  induction h with
  | refl=>exact hC
  | tail _ hStep ih=>exact actualStep_original_radius hStep r ih

theorem actual_JW_terminated_state {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→
      ∀(O:Finset (JWGridSquare N))(hFine:∀P∈O,(P.level:ℕ)=N)
      (hO:O.Nonempty)
      (r w:JWGridSquare N→ℝ)
      (hAnn:∀P∈O,∀Q∈O,P≠Q→Disjoint (P.expanded k) Q.cell)
      (hR:∀P∈O,0<r P∧r P<(P.unitSide:ℝ)/2)
      {M:ℝ},2≤M→
      let C:=actualInitialState (A:=allAncestors O) r hAnn hR
      (∀P∈O,(1/16:ℝ)*w P≤(C.actualStateLaw P.cell).toReal)→
      ∃D:JWStoppingState N k O (allAncestors O),
        Relation.ReflTransGen
          (actualStep actualStateLaw (actualRadiusRule ε) M hFine) C D∧
        D.active.Nonempty∧
        (∀Q,¬D.heavy D.actualStateLaw M Q)∧
        (∑P∈D.retainedHeavy,P.side)≤16/M∧
        (∀P∈D.retainedOriginal,(1/16:ℝ)*w P≤(D.actualStateLaw P.cell).toReal)∧
        (∀P∈D.retainedOriginal,D.radius P=r P)∧
        (∀P∈D.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
          D.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N))):=by
  obtain ⟨R₀,hR₀,H⟩:=actual_radius_localMassComparison hε hε1
  refine ⟨R₀,hR₀,?_⟩
  intro R hRR N k hRk O hFine hO r w hAnn hR M hM
  let C:=actualInitialState (N:=N) (k:=k) (A:=allAncestors O) r hAnn hR
  dsimp only
  intro hInit
  obtain ⟨D,hRun,hStop⟩:=actual_finite_stopping
    (N:=N) (k:=k) (O:=O) (A:=allAncestors O)
    actualStateLaw (actualRadiusRule ε) (by linarith) hFine
    actualStateLaw_supported (actualRadiusRule_valid (by linarith) hM) C
  have hDNe:=actualRun_active_nonempty hRun (show C.active.Nonempty from hO)
  letI:=D.actualStateLaw_probability hDNe
  have hLocal:=H R hRR hRk (A:=allAncestors O) hM hFine
  obtain ⟨hHeavy,hOrig⟩:=run_mass_propagation actualStateLaw (actualRadiusRule ε)
    (by norm_num:0≤(1/16:ℝ)) hFine hLocal w hRun
    (by simp [retainedHeavy,C,actualInitialState])
    (fun P hP=>hInit P (Finset.mem_filter.mp hP).2.1)
  have hLength:=D.actual_retained_heavy_length_sum D.actualStateLaw
    (by linarith:0<M) (by norm_num:0<(1/16:ℝ)) hHeavy
  have hLength':(∑P∈D.retainedHeavy,P.side)≤16/M:=by
    convert hLength using 1
    field_simp
  have hk:2≤k:=by
    have h8:8≤(k:ℝ):=(hR₀.trans hRR).trans hRk
    exact_mod_cast (show (2:ℝ)≤k by linarith)
  refine ⟨D,hRun,hDNe,hStop,hLength',hOrig,
    actualRun_original_radius hRun r (fun P hP=>rfl),?_⟩
  intro P hP x hx t ht
  exact D.actual_stopped_linear_growth D.actualStateLaw D.actualStateLaw_supported
    (by linarith) hk hStop hP hx ht

end JWStoppingState
#print axioms JWStoppingState.actual_JW_terminated_state
end Caloric.Actual
