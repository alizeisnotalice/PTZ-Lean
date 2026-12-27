import Caloric.ActualJWGridStopGeometry
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality

/-! Actual periodic initial classes and an atom-free grid translation.
The latter allows compact closed initial pieces to be used without
assigning boundary mass twice. All statements concern genuine grid
squares and actual measures, not assumed harmonic-measure bounds.
Source-only before kernel checking. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

/-- The periodic class has B choices in each coordinate. -/
def color (B:ℕ) (Q:JWGridSquare N):Fin 2→ℤ :=
  fun i=>Q.index i % (B:ℤ)

/-- Two distinct same-level squares of one periodic class have
separated centers, and hence their prescribed annuli are empty
of the other square's actual interior ownership. -/
theorem periodic_separated {P Q:JWGridSquare N} {B k:ℕ}
    (hB:k+1≤B)(hl:P.level=Q.level)(hne:P≠Q)
    (hc:P.color B=Q.color B):P.separatedBy Q k:=by
  have hI:P.index≠Q.index:=by
    intro he
    apply hne
    cases P
    cases Q
    simp_all
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hI
  have hmod : P.index i % (B:ℤ)=Q.index i % (B:ℤ):=congrFun hc i
  have hDivP := Int.ediv_mul_add_emod (P.index i) (B:ℤ)
  have hDivQ := Int.ediv_mul_add_emod (Q.index i) (B:ℤ)
  have hdiff : P.index i-Q.index i=
      (P.index i/(B:ℤ)-Q.index i/(B:ℤ))*(B:ℤ):=by
    rw [sub_mul]
    omega
  have hq : P.index i/(B:ℤ)-Q.index i/(B:ℤ)≠0:=by
    intro hzero
    apply hi
    rw [hzero,zero_mul] at hdiff
    omega
  have hBz:0<(B:ℤ):=by exact_mod_cast (by omega : 0<B)
  have hAbsInt:(B:ℤ) ≤ |P.index i-Q.index i|:=by
    rw [hdiff,abs_mul,abs_of_nonneg hBz.le]
    have h1 : (1:ℤ)≤|P.index i/(B:ℤ)-Q.index i/(B:ℤ)|:=by
      have h0:0 < |P.index i/(B:ℤ)-Q.index i/(B:ℤ)|:=abs_pos.mpr hq
      omega
    simpa using mul_le_mul_of_nonneg_right h1 hBz.le
  have hAbs:(B:ℝ) ≤ |(P.index i:ℝ)-(Q.index i:ℝ)|:=by exact_mod_cast hAbsInt
  have hS:P.unitSide=Q.unitSide:=by simp [unitSide,hl]
  have hp:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hK:((k:ℝ)+1)≤B:=by exact_mod_cast hB
  refine ⟨i,?_⟩
  unfold center
  rw [hS]
  rw [show ((P.index i:ℝ)+1/2)*(Q.unitSide:ℝ)-
      ((Q.index i:ℝ)+1/2)*(Q.unitSide:ℝ)=
      ((P.index i:ℝ)-(Q.index i:ℝ))*(Q.unitSide:ℝ) by ring]
  rw [abs_mul,abs_of_nonneg hp.le]
  have hh:=mul_le_mul_of_nonneg_right (hK.trans hAbs) hp.le
  nlinarith

theorem periodic_annulus_empty {P Q:JWGridSquare N} {B k:ℕ}
    (hB:k+1≤B)(hl:P.level=Q.level)(hne:P≠Q)
    (hc:P.color B=Q.color B):Disjoint (P.expanded k) Q.cell:=
  separation_disjoint_cells (periodic_separated hB hl hne hc)

/-- Finite families in a periodic class leave every one of the
specified annuli free of the other ownership cells. -/
theorem periodic_family_annulus_empty
    {S:Finset (JWGridSquare N)} {B k:ℕ}
    (hB:k+1≤B)
    (hl:∀P∈S,∀Q∈S,P.level=Q.level)
    (hc:∀P∈S,∀Q∈S,P.color B=Q.color B)
    {P:JWGridSquare N}(hp:P∈S):
    Disjoint (P.expanded k) (⋃Q∈(S.erase P),Q.cell):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hy
  obtain ⟨hQS,hxQ⟩:=Set.mem_iUnion.mp hQ
  have hQmem:Q∈S:=(Finset.mem_erase.mp hQS).2
  have hne:P≠Q:=(Finset.mem_erase.mp hQS).1.symm
  exact Set.disjoint_left.mp
    (periodic_annulus_empty hB (hl P hp Q hQmem) hne (hc P hp Q hQmem)) hx hxQ

end JWGridSquare

/-- A measure on the plane admits a single translation making every
coordinate line at an integer translated level null. In minimum-grid
coordinates this includes all faces of all finite-depth dyadic cells
and their odd expansions. -/
theorem jw_atom_free_grid_translation (μ:Measure (Fin 2→ℝ)) [IsFiniteMeasure μ]:
    ∃ a:Fin 2→ℝ,∀i:Fin 2,∀k:ℤ,μ {x|x i=a i+(k:ℝ)}=0:=by
  classical
  have hi(i:Fin 2):∃ t:ℝ,∀k:ℤ,μ {x|x i=t+(k:ℝ)}=0:=by
    let A:Set ℝ:={t|0<μ {x|x i=t}}
    have hA:A.Countable:=Measure.countable_meas_level_set_pos (continuous_apply i).measurable
    let B:Set ℝ:=⋃k:ℤ,(fun z:ℝ=>z-(k:ℝ)) '' A
    have hB:B.Countable:=Set.countable_iUnion (fun k=>hA.image _)
    have hne:B≠Set.univ:=fun h=>Set.not_countable_univ (by simpa [h] using hB)
    obtain ⟨t,ht⟩:=(Set.ne_univ_iff_exists_notMem B).mp hne
    refine ⟨t,?_⟩
    intro k
    by_contra H
    have hpos : 0<μ {x|x i=t+(k:ℝ)}:=bot_lt_iff_ne_bot.mpr H
    apply ht
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    exact ⟨t+(k:ℝ),hpos,by ring⟩
  choose a ha using hi
  exact ⟨a,ha⟩

/-- Pulling a finite measure back to the translated minimum grid
gives null integer coordinate lines in the actual grid chart. -/
theorem jw_atom_free_grid_pullback (μ:Measure (Fin 2→ℝ)) [IsFiniteMeasure μ]:
    ∃ a:Fin 2→ℝ,∀i:Fin 2,∀k:ℤ,
      (Measure.map (fun x:Fin 2→ℝ=>x-a) μ) {x|x i=(k:ℝ)}=0:=by
  obtain ⟨a,ha⟩:=jw_atom_free_grid_translation μ
  refine ⟨a,?_⟩
  intro i k
  have hm : Measurable (fun x : Fin 2→ℝ => x-a) := (continuous_id.sub continuous_const).measurable
  rw [Measure.map_apply hm]
  · convert ha i k using 2
    ext x
    simp only [mem_preimage,mem_setOf_eq,Pi.sub_apply]
    constructor <;> intro h <;> linarith
  · exact measurableSet_eq_fun (continuous_apply i).measurable measurable_const

/-- Null integer faces make closed and half-open cells equivalent
for the actual measure; in particular compact initial pieces can be
assigned to their unique half-open ownership classes. -/
theorem jw_closedSquare_ae_expanded {N:ℕ}(μ:Measure (Fin 2→ℝ))
    (hμ:∀i:Fin 2,∀k:ℤ,μ {x|x i=(k:ℝ)}=0)
    (Q:JWGridSquare N)(k:ℕ):
    Q.closedSquare k =ᵐ[μ] Q.expanded k:=by
  have H(i:Fin 2):∀ᵐ x ∂μ,x i≠(((Q.index i+(k:ℤ)+1)*Q.unitSide:ℤ):ℝ):=by
    exact ae_iff.mpr (by simpa only [not_ne_iff] using
      (hμ i ((Q.index i+(k:ℤ)+1)*Q.unitSide)))
  filter_upwards [ae_all_iff.mpr H] with x hx
  change (∀i, _ ≤ x i ∧ x i ≤ _) ↔ (∀i, _ ≤ x i ∧ x i < _)
  constructor
  · intro h i
    exact ⟨(h i).1,lt_of_le_of_ne (h i).2 (hx i)⟩
  · intro h i
    exact ⟨(h i).1,(h i).2.le⟩

#print axioms JWGridSquare.periodic_separated
#print axioms JWGridSquare.periodic_annulus_empty
#print axioms JWGridSquare.periodic_family_annulus_empty
#print axioms jw_atom_free_grid_translation
#print axioms jw_atom_free_grid_pullback
#print axioms jw_closedSquare_ae_expanded
end Caloric.Actual
