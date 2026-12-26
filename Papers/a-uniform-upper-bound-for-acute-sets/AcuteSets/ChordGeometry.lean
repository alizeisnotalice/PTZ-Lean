import AcuteSets.RadiusLiteral

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped Pointwise ENNReal Topology BigOperators InnerProductSpace
variable {n : ℕ}

/-- True line fibre parallel to the first coordinate. The perpendicular
space is the actual (d−1)-dimensional real coordinate space. -/
def chordFiber (C : Set (R193.Actual.RealCoords (n+1))) (z : R193.Actual.RealCoords n) : Set ℝ :=
  {t | realCons t z∈C}

theorem chordFiber_continuous (z : R193.Actual.RealCoords n) :
    Continuous (fun t : ℝ=>realCons t z) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_id
  · exact continuous_const

theorem chordFiber_compact {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C) (z : R193.Actual.RealCoords n) :
    IsCompact (chordFiber C z) := by
  apply (hC.image (continuous_apply (0:Fin (n+1)))).of_isClosed_subset
  · exact hC.isClosed.preimage (chordFiber_continuous z)
  · intro t ht
    exact ⟨realCons t z,ht,rfl⟩

theorem chordFiber_convex {C : Set (R193.Actual.RealCoords (n+1))} (hC : Convex ℝ C) (z : R193.Actual.RealCoords n) :
    Convex ℝ (chordFiber C z) := by
  intro t ht u hu a b ha hb hab
  have h := hC ht hu ha hb hab
  have he : a • realCons t z+b • realCons u z=realCons (a*t+b*u) z := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · change a*z j+b*z j=z j
      rw [←add_mul,hab,one_mul]
  rw [he] at h
  exact h

theorem chordFiber_interval {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (z : R193.Actual.RealCoords n) (hne : (chordFiber C z).Nonempty) :
    ∃ l u : ℝ,l≤u ∧ chordFiber C z=Icc l u := by
  let l := sInf (chordFiber C z)
  let u := sSup (chordFiber C z)
  have he : chordFiber C z=Icc l u := eq_Icc_of_connected_compact
    ⟨hne,(chordFiber_convex hconv z).isPreconnected⟩ (chordFiber_compact hC z)
  have h : (Icc l u).Nonempty := he ▸ hne
  exact ⟨l,u,nonempty_Icc.mp h,he⟩

/-- The actual perpendicular bases of nonempty chords of length at least
r, defined by endpoints so r=0 also includes point chords. -/
def chordBase (C : Set (R193.Actual.RealCoords (n+1))) (r : ℝ) : Set (R193.Actual.RealCoords n) :=
  {z | ∃ l u : ℝ,realCons l z∈C ∧ realCons u z∈C ∧ r≤u-l}

theorem chordBase_compact {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C) (r : ℝ) :
    IsCompact (chordBase C r) := by
  let P : Set (R193.Actual.RealCoords (n+1)×R193.Actual.RealCoords (n+1)) :=
    (C×ˢC)∩({p | Fin.tail p.1=Fin.tail p.2}∩{p | r≤p.2 0-p.1 0})
  have ht : Continuous (Fin.tail : R193.Actual.RealCoords (n+1)→R193.Actual.RealCoords n) :=
    continuous_pi fun i=>continuous_apply i.succ
  have hP : IsCompact P := (hC.prod hC).inter_right
    ((isClosed_eq (ht.comp continuous_fst) (ht.comp continuous_snd)).inter
      (isClosed_le continuous_const (((continuous_apply 0).comp continuous_snd).sub ((continuous_apply 0).comp continuous_fst))))
  have he : chordBase C r=(Fin.tail ∘ Prod.fst) '' P := by
    ext z;constructor
    · rintro ⟨l,u,hl,hu,hr⟩
      exact ⟨(realCons l z,realCons u z),⟨⟨hl,hu⟩,rfl,hr⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hxy,hr⟩,rfl⟩
      change Fin.tail x=Fin.tail y at hxy
      refine ⟨x 0,y 0,?_,?_,hr⟩
      · change Fin.cons (x 0) (Fin.tail x)∈C
        rwa [Fin.cons_self_tail]
      · change Fin.cons (y 0) (Fin.tail x)∈C
        rwa [hxy,Fin.cons_self_tail]
  rw [he]
  exact hP.image (ht.comp continuous_fst)

theorem chordBase_length_iff {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (z : R193.Actual.RealCoords n) {r : ℝ} :
    z∈chordBase C r ↔ (chordFiber C z).Nonempty ∧ r≤volume.real (chordFiber C z) := by
  by_cases hne : (chordFiber C z).Nonempty
  · obtain ⟨l,u,hlu,he⟩ := chordFiber_interval hC hconv z hne
    rw [he,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
    constructor
    · rintro ⟨a,b,ha,hb,hr⟩
      have ha' : a∈chordFiber C z := ha
      have hb' : b∈chordFiber C z := hb
      rw [he] at ha' hb'
      refine ⟨nonempty_Icc.mpr hlu,?_⟩
      linarith [ha'.1,hb'.2]
    · rintro ⟨_,hr⟩
      have hl : l∈chordFiber C z := he.symm ▸ left_mem_Icc.mpr hlu
      have hu : u∈chordFiber C z := he.symm ▸ right_mem_Icc.mpr hlu
      exact ⟨l,u,hl,hu,hr⟩
  · constructor
    · rintro ⟨a,b,ha,hb,hr⟩
      exact False.elim (hne ⟨a,ha⟩)
    · exact fun h=>False.elim (hne h.1)

/-- A half-difference of two genuine chords of E of length at least r
contains a genuine chord of (E−E)/2 of length at least r. -/
theorem chordBase_halfDiff_subset (E C : Set (R193.Actual.RealCoords (n+1)))
    (hEC : (1/2:ℝ) • (E-E)⊆C) {r : ℝ} :
    (1/2:ℝ) • (chordBase E r-chordBase E r)⊆chordBase C r := by
  rintro z ⟨w,⟨x,⟨l,u,hl,hu,hlu⟩,y,⟨l',u',hl',hu',hlu'⟩,rfl⟩,rfl⟩
  refine ⟨(l-u')/2,(u-l')/2,?_,?_,by linarith⟩
  · apply hEC
    refine ⟨realCons l x-realCons u' y,sub_mem_sub hl hu',?_⟩
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    · change (1/2:ℝ)*(l-u')=(l-u')/2;ring
    · rfl
  · apply hEC
    refine ⟨realCons u x-realCons l' y,sub_mem_sub hu hl',?_⟩
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    · change (1/2:ℝ)*(u-l')=(u-l')/2;ring
    · rfl

end AcuteSets
