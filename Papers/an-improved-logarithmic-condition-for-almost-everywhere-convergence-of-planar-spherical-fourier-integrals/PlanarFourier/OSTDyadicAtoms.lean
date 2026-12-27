import PlanarFourier.DyadicNesting
import R256.ActualAtomKernel
import Mathlib.MeasureTheory.Function.Floor
namespace PlanarFourier.OST
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1900000

def Dyadic.selectChild (I:Dyadic)(b:Bool):Dyadic:=if b then I.rightChild else I.leftChild
def Dyadic.descend (I:Dyadic):List Bool→Dyadic
  | []=>I
  | b::w=>descend (I.selectChild b) w
def Dyadic.path (I:Dyadic)(x:ℝ):ℕ→List Bool
  | 0=>[]
  | k+1=>let b:=decide (I.center≤x); b::(I.selectChild b).path x k
lemma Dyadic.path_length (I:Dyadic)(x:ℝ)(N:ℕ):(I.path x N).length=N:=by
  induction N generalizing I with
  | zero=>rfl
  | succ N ih=>simp [path,ih]
lemma Dyadic.take_path (I:Dyadic)(x:ℝ){k N:ℕ}(h:k≤N):
    (I.path x N).take k=I.path x k:=by
  induction N generalizing I k with
  | zero=>
    have hk:k=0:=by omega
    subst k
    rfl
  | succ N ih=>
    cases k with
    | zero=>rfl
    | succ k=>simp [path,ih _ (by omega: k≤N)]
lemma Dyadic.selectChild_subset (I:Dyadic)(b:Bool):(I.selectChild b).cell⊆I.cell:=by
  cases b <;> simp [selectChild,leftChild_subset,rightChild_subset]
lemma Dyadic.selectChild_scale (I:Dyadic)(b:Bool):(I.selectChild b).scale=I.scale-1:=by
  cases b <;> simp [selectChild,leftChild,rightChild]
lemma Dyadic.descend_subset (I:Dyadic)(w:List Bool):(I.descend w).cell⊆I.cell:=by
  induction w generalizing I with
  | nil=>exact Subset.rfl
  | cons b w ih=>exact (ih (I.selectChild b)).trans (I.selectChild_subset b)
lemma Dyadic.descend_scale (I:Dyadic)(w:List Bool):(I.descend w).scale=I.scale-w.length:=by
  induction w generalizing I with
  | nil=>simp [descend]
  | cons b w ih=>rw [descend,ih,selectChild_scale,List.length_cons,Nat.cast_add];ring
lemma Dyadic.mem_selectChild {I:Dyadic}{x:ℝ}(hx:x∈I.cell)(b:Bool):
    x∈ (I.selectChild b).cell↔decide (I.center≤x)=b:=by
  cases b
  · simp only [selectChild,Bool.false_eq_true,if_false]
    change I.leftChild.lo≤x∧x<I.leftChild.hi ↔ _
    rw [I.lo_leftChild,I.hi_leftChild]
    have h:=hx.1
    simp [h]
  · simp only [selectChild,if_true]
    change I.rightChild.lo≤x∧x<I.rightChild.hi ↔ _
    rw [I.lo_rightChild,I.hi_rightChild]
    have h:=hx.2
    simp [h]
lemma Dyadic.path_mem_descend (I:Dyadic){x:ℝ}(hx:x∈I.cell)(k:ℕ):
    x∈ (I.descend (I.path x k)).cell:=by
  induction k generalizing I with
  | zero=>exact hx
  | succ k ih=>
    let b:=decide (I.center≤x)
    have hC:x∈ (I.selectChild b).cell:=(I.mem_selectChild hx b).mpr rfl
    exact ih (I.selectChild b) hC
lemma Dyadic.path_eq_iff_mem (I:Dyadic){x:ℝ}(hx:x∈I.cell)(w:List Bool):
    I.path x w.length=w↔x∈ (I.descend w).cell:=by
  induction w generalizing I with
  | nil=>simp [path,descend,hx]
  | cons b w ih=>
    let b':=decide (I.center≤x)
    have hC:x∈ (I.selectChild b').cell:=(I.mem_selectChild hx b').mpr rfl
    change b'::(I.selectChild b').path x w.length=b::w↔x∈((I.selectChild b).descend w).cell
    constructor
    · intro h
      obtain ⟨hb,hw⟩:=List.cons.inj h
      subst b
      exact (ih (I.selectChild b') hC).mp hw
    · intro h
      have hC':x∈ (I.selectChild b).cell:=(Dyadic.descend_subset _ _) h
      have hb:b'=b:=(I.mem_selectChild hx b).mp hC'
      subst b
      exact congrArg (List.cons b') ((ih (I.selectChild b') hC).mpr h)

lemma Dyadic.path_fiber_measurable (I:Dyadic)(N:ℕ)(w:List Bool):
    MeasurableSet {x:ℝ|I.path x N=w}:=by
  induction N generalizing I w with
  | zero=>
    by_cases h:w=[]
    · subst w;simp [path]
    · simp [path,Ne.symm h]
  | succ N ih=>
    cases w with
    | nil=>simp [path]
    | cons b w=>
      have H:{x:ℝ|I.path x (N+1)=b::w}=
        {x:ℝ|decide (I.center≤x)=b}∩{x:ℝ|(I.selectChild b).path x N=w}:=by
        ext x
        change (decide (I.center≤x)::(I.selectChild (decide (I.center≤x))).path x N=b::w)↔_
        simp only [List.cons.injEq,mem_inter_iff,mem_setOf_eq]
        constructor
        · rintro ⟨h,hp⟩;exact ⟨h,by simpa [h] using hp⟩
        · rintro ⟨h,hp⟩;exact ⟨h,by simpa [h] using hp⟩
      rw [H]
      refine (show MeasurableSet {x:ℝ|decide (I.center≤x)=b} from ?_).inter (ih _ _)
      cases b
      · have he:{x:ℝ|decide (I.center≤x)=false}=Iio I.center:=by ext x;simp [not_le]
        rw [he]
        exact measurableSet_Iio
      · have he:{x:ℝ|decide (I.center≤x)=true}=Ici I.center:=by ext x;simp
        rw [he]
        exact measurableSet_Ici
lemma Dyadic.atom_measurable (I:Dyadic)(N:ℕ)(w:List Bool):
    MeasurableSet (R256.Actual.actualAtom (fun x=>I.path x N) w):=by
  by_cases hw:w.length≤N
  · unfold R256.Actual.actualAtom
    simp_rw [I.take_path _ hw]
    exact I.path_fiber_measurable _ _
  · have he:R256.Actual.actualAtom (fun x=>I.path x N) w=∅:=by
      ext x
      simp only [Set.mem_empty_iff_false,iff_false]
      intro hx
      have H:=congrArg List.length hx
      change ((I.path x N).take w.length).length=w.length at H
      rw [List.length_take,I.path_length,min_eq_right (by omega)] at H
      omega
    rw [he];exact MeasurableSet.empty
lemma Dyadic.atom_inter_eq (I:Dyadic){N:ℕ}(w:List Bool)(hw:w.length≤N):
    R256.Actual.actualAtom (fun x=>I.path x N) w ∩ I.cell=(I.descend w).cell:=by
  ext x;constructor
  · rintro ⟨hx,hI⟩
    apply (I.path_eq_iff_mem hI w).mp
    simpa [R256.Actual.actualAtom,I.take_path _ hw] using hx
  · intro hx
    have hI:=I.descend_subset w hx
    refine ⟨?_,hI⟩
    change (I.path x N).take w.length=w
    rw [I.take_path _ hw]
    exact (I.path_eq_iff_mem hI w).mpr hx
lemma Dyadic.volume_cell (I:Dyadic):volume I.cell=ENNReal.ofReal I.len:=by
  unfold cell
  rw [Real.volume_Ico,I.hi_eq_lo_add,add_sub_cancel_left]

def dyadicMean (k:ℤ)(f:ℝ→ℂ)(x:ℝ):ℂ :=
  ((Dyadic.cellAt k x).len)⁻¹ • (∫y in (Dyadic.cellAt k x).cell,f y)
lemma dyadicMean_cell (I:Dyadic)(f:ℝ→ℂ){x:ℝ}(hx:x∈I.cell):
    dyadicMean I.scale f x=I.len⁻¹ • ∫y in I.cell,f y:=by
  simp [dyadicMean,Dyadic.cellAt_eq_of_mem hx]
lemma dyadicMean_measurable (k:ℤ)(f:ℝ→ℂ):Measurable (dyadicMean k f):=by
  let C:ℤ→ℂ:=fun n=>(Dyadic.mk k n).len⁻¹ • (∫y in (Dyadic.mk k n).cell,f y)
  change Measurable (fun x:ℝ=>C ⌊x/(2:ℝ)^k⌋)
  exact (measurable_of_countable C).comp (Int.measurable_floor.comp (measurable_id.div_const _))

/-- Actual finite dyadic descendants of a true Lebesgue interval agree with
R256's measured-prefix averages, including the root/zero-depth level. -/
lemma dyadicMean_atom (I:Dyadic)(f:ℝ→ℂ){x:ℝ}(hx:x∈I.cell){k N:ℕ}(hk:k≤N):
    R256.Actual.actualAtomMean (volume.restrict I.cell) (fun y=>I.path y N) f ((I.path x N).take k)=
      dyadicMean (I.scale-k) f x:=by
  let w:List Bool:=I.path x k
  have hw:w.length=k:=I.path_length x k
  have hC:x∈ (I.descend w).cell:=I.path_mem_descend hx k
  have hs:(I.descend w).scale=I.scale-k:=by rw [I.descend_scale,hw]
  rw [I.take_path _ hk]
  change R256.Actual.actualAtomMean (volume.restrict I.cell) (fun y=>I.path y N) f w=_
  unfold R256.Actual.actualAtomMean R256.Actual.actualAtomMass
  rw [Measure.restrict_apply (I.atom_measurable N w),I.atom_inter_eq w (hw.trans_le hk),
    Dyadic.volume_cell,ENNReal.toReal_ofReal (I.descend w).len_pos.le,
    Measure.restrict_restrict (I.atom_measurable N w),I.atom_inter_eq w (hw.trans_le hk),
    ←hs,dyadicMean_cell _ _ hC]

end
end PlanarFourier.OST
