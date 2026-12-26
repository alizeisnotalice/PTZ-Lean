import AcuteSets.ChordGeometry

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped Pointwise ENNReal Topology BigOperators InnerProductSpace
variable {n : ℕ}

theorem chordBase_volume_le (E C : Set (R193.Actual.RealCoords (n+1)))
    (hE : IsCompact E) (hC : IsCompact C) (hEC : (1/2:ℝ) • (E-E)⊆C) (r : ℝ) :
    volume (chordBase E r)≤volume (chordBase C r) := by
  let A := chordBase E r
  let B := chordBase C r
  have hA := chordBase_compact hE r
  have hB := chordBase_compact hC r
  have h := R193.Actual.actual_BM_mul_real hA hA.neg hB
    (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (by
      have hsub := chordBase_halfDiff_subset E C hEC (r:=r)
      rw [←smul_add,←sub_eq_add_neg] 
      exact hsub)
  rw [measureReal_def (s:=-A),sectionVolume_reflect,←measureReal_def,←Real.rpow_add_of_nonneg measureReal_nonneg (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at h
  exact (ENNReal.toReal_le_toReal hA.measure_ne_top hB.measure_ne_top).mp h

/-- Strip of chord superlevels over the genuine transverse coordinates.
The joint set is compact, ensuring measurable two-variable Fubini. -/
def chordStrip (C : Set (R193.Actual.RealCoords (n+1))) (a : ℝ) : Set (ℝ×R193.Actual.RealCoords n) :=
  {p | p.1∈Icc 0 a ∧ p.2∈chordBase C p.1}

theorem chordStrip_compact {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C) (a : ℝ) :
    IsCompact (chordStrip C a) := by
  let P : Set (ℝ×(R193.Actual.RealCoords (n+1)×R193.Actual.RealCoords (n+1))) :=
    (Icc 0 a×ˢ(C×ˢC))∩({p | Fin.tail p.2.1=Fin.tail p.2.2}∩{p | p.1≤p.2.2 0-p.2.1 0})
  have ht : Continuous (Fin.tail : R193.Actual.RealCoords (n+1)→R193.Actual.RealCoords n) :=
    continuous_pi fun i=>continuous_apply i.succ
  have h1 : Continuous (fun p : ℝ×(R193.Actual.RealCoords (n+1)×R193.Actual.RealCoords (n+1))=>p.2.1) :=
    continuous_fst.comp continuous_snd
  have h2 : Continuous (fun p : ℝ×(R193.Actual.RealCoords (n+1)×R193.Actual.RealCoords (n+1))=>p.2.2) :=
    continuous_snd.comp continuous_snd
  have hP : IsCompact P := (isCompact_Icc.prod (hC.prod hC)).inter_right
    ((isClosed_eq (ht.comp h1) (ht.comp h2)).inter
      (isClosed_le continuous_fst (((continuous_apply 0).comp h2).sub ((continuous_apply 0).comp h1))))
  let f := fun p : ℝ×(R193.Actual.RealCoords (n+1)×R193.Actual.RealCoords (n+1))=>(p.1,Fin.tail p.2.1)
  have he : chordStrip C a=f '' P := by
    ext p;constructor
    · rintro ⟨ha,l,u,hl,hu,hr⟩
      exact ⟨(p.1,realCons l p.2,realCons u p.2),⟨⟨ha,hl,hu⟩,rfl,hr⟩,rfl⟩
    · rintro ⟨⟨r,x,y⟩,⟨⟨ha,hx,hy⟩,hxy,hr⟩,rfl⟩
      change Fin.tail x=Fin.tail y at hxy
      refine ⟨ha,x 0,y 0,?_,?_,hr⟩
      · change Fin.cons (x 0) (Fin.tail x)∈C
        rwa [Fin.cons_self_tail]
      · change Fin.cons (y 0) (Fin.tail x)∈C
        rwa [hxy,Fin.cons_self_tail]
  rw [he]
  exact hP.image (continuous_fst.prodMk (ht.comp h1))

def coordShift (C : Set (R193.Actual.RealCoords (n+1))) (a : ℝ) : Set (R193.Actual.RealCoords (n+1)) :=
  ({realCons a 0}:Set _)+C

theorem coordShift_fiber (C : Set (R193.Actual.RealCoords (n+1))) (a t : ℝ)
    (z : R193.Actual.RealCoords n) :
    realCons t z∈coordShift C a ↔ realCons (t-a) z∈C := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    have hx0 := mem_singleton_iff.mp hx
    subst x
    have hy0 : y=realCons (t-a) z := by
      have h := congrArg (fun w : R193.Actual.RealCoords (n+1)=>w-realCons a 0) he
      change realCons a 0+y-realCons a 0=realCons t z-realCons a 0 at h
      rw [add_sub_cancel_left] at h
      rw [h]
      funext i;refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · change z j-0=z j;rw [sub_zero]
    rwa [←hy0]
  · intro ht
    refine ⟨realCons a 0,mem_singleton _,realCons (t-a) z,ht,?_⟩
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    · change a+(t-a)=t;ring
    · change 0+z j=z j;rw [zero_add]

theorem coordLoss_fiber_volume {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) {a : ℝ} (ha : 0≤a) (z : R193.Actual.RealCoords n) :
    volume ((fun t : ℝ=>realCons t z) ⁻¹' (C\coordShift C a))=
      volume ((fun r : ℝ=>(r,z)) ⁻¹' chordStrip C a) := by
  by_cases hn : (chordFiber C z).Nonempty
  · obtain ⟨l,u,hlu,he⟩ := chordFiber_interval hC hconv z hn
    have hf : (fun t : ℝ=>realCons t z) ⁻¹' (C\coordShift C a)=Icc l u\Icc (l+a) (u+a) := by
      ext t
      change (t∈chordFiber C z ∧ ¬realCons t z∈coordShift C a)↔t∈Icc l u\Icc (l+a) (u+a)
      rw [coordShift_fiber]
      change (t∈chordFiber C z ∧ ¬t-a∈chordFiber C z)↔_
      rw [he]
      simp only [mem_Icc,mem_diff]
      constructor
      · rintro ⟨ht,hn⟩
        refine ⟨ht,?_⟩
        intro h;apply hn;constructor <;> linarith [h.1,h.2]
      · rintro ⟨ht,hn⟩
        refine ⟨ht,?_⟩
        intro h;apply hn;constructor <;> linarith [h.1,h.2]
    have hstrip : (fun r : ℝ=>(r,z)) ⁻¹' chordStrip C a=Icc 0 (min a (u-l)) := by
      ext r
      change (r∈Icc 0 a ∧ z∈chordBase C r)↔r∈Icc 0 (min a (u-l))
      rw [chordBase_length_iff hC hconv,he,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
      simp [nonempty_Icc.mpr hlu,mem_Icc,le_min_iff,and_assoc]
    rw [hf,hstrip,Real.volume_Icc,sub_zero]
    by_cases h : l+a≤u
    · have he' : Icc l u\Icc (l+a) (u+a)=Ico l (l+a) := by
        ext t
        simp only [mem_diff,mem_Icc,mem_Ico]
        constructor
        · rintro ⟨ht,ht'⟩
          refine ⟨ht.1,?_⟩
          by_contra! hbad
          exact ht' ⟨hbad,by linarith [ht.2]⟩
        · rintro ⟨ht,ht'⟩
          exact ⟨⟨ht,ht'.le.trans h⟩,fun hh=>not_lt_of_ge hh.1 ht'⟩
      rw [he',Real.volume_Ico,min_eq_left (by linarith),add_sub_cancel_left]
    · have h' := lt_of_not_ge h
      have he' : Icc l u\Icc (l+a) (u+a)=Icc l u := by
        ext t
        simp only [mem_diff,mem_Icc]
        exact ⟨fun h=>h.1,fun ht=>⟨ht,fun ht'=>by linarith [ht.2,ht'.1]⟩⟩
      rw [he',Real.volume_Icc,min_eq_right (by linarith)]
  · have h1 : (fun t : ℝ=>realCons t z) ⁻¹' (C\coordShift C a)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hn ⟨t,ht.1⟩
    have h2 : (fun r : ℝ=>(r,z)) ⁻¹' chordStrip C a=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact hn ((chordBase_length_iff hC hconv z).mp hr.2).1
    rw [h1,h2]

/-- True translated loss is the integral of actual chord-base volumes
over every length threshold up to a. -/
theorem coordLoss_chords {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) {a : ℝ} (ha : 0≤a) :
    volume (C\coordShift C a)=∫⁻ r in Icc 0 a,volume (chordBase C r) := by
  have hD : MeasurableSet (C\coordShift C a) := hC.measurableSet.diff (isCompact_singleton.add hC).measurableSet
  have hP := (cons_preserving (n:=n)).measure_preimage hD.nullMeasurableSet
  have hS : MeasurableSet (chordStrip C a) := (chordStrip_compact hC a).measurableSet
  rw [←hP,Measure.prod_apply_symm ((cons_preserving (n:=n)).measurable hD)]
  calc
    _ = ∫⁻ z : R193.Actual.RealCoords n,volume ((fun r : ℝ=>(r,z)) ⁻¹' chordStrip C a) := by
      apply lintegral_congr
      intro z
      exact coordLoss_fiber_volume hC hconv ha z
    _ = ((volume : Measure ℝ).prod (volume : Measure (R193.Actual.RealCoords n))) (chordStrip C a) := (Measure.prod_apply_symm hS).symm
    _ = _ := by
      rw [Measure.prod_apply hS]
      have he (r : ℝ) : volume ((fun z : R193.Actual.RealCoords n=>(r,z)) ⁻¹' chordStrip C a)=
          (Icc 0 a).indicator (fun r=>volume (chordBase C r)) r := by
        by_cases hr : r∈Icc 0 a
        · rw [indicator_of_mem hr];congr 1;ext z;change (r∈Icc 0 a ∧ z∈chordBase C r)↔z∈chordBase C r;exact and_iff_right hr
        · rw [indicator_of_notMem hr];have h : (fun z : R193.Actual.RealCoords n=>(r,z)) ⁻¹' chordStrip C a=∅ := by ext z;change (r∈Icc 0 a ∧ z∈chordBase C r)↔z∈(∅:Set _);simp only [hr,false_and,mem_empty_iff_false]
          rw [h,measure_empty]
      simp_rw [he]
      rw [lintegral_indicator measurableSet_Icc]

/-- Absolute (not relative) loss comparison, exact equation (5.3) of
the manuscript in genuine product volume. -/
theorem coordLoss_compare {E C : Set (R193.Actual.RealCoords (n+1))} (hE : IsCompact E)
    (hC : IsCompact C) (hEc : Convex ℝ E) (hCc : Convex ℝ C)
    (hEC : (1/2:ℝ) • (E-E)⊆C) {a : ℝ} (ha : 0≤a) :
    volume (E\coordShift E a)≤volume (C\coordShift C a) := by
  rw [coordLoss_chords hE hEc ha,coordLoss_chords hC hCc ha]
  exact lintegral_mono fun r=>chordBase_volume_le E C hE hC hEC r

end AcuteSets
