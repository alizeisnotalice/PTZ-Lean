import R256.ActualAtomAverage

/-! All finitely many original adapted simple functions encoded as
one finite alphabet. True prefix atoms are measurable at the latest
revealed filtration time, and the corresponding simple function is
constant on each of its own prefix atoms. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} {H:Type*}
variable {N:ℕ} {m:ℕ→MeasurableSpace Ω}
variable (g:∀ i:Fin (N+1),@SimpleFunc Ω (m i.val) H)

abbrev SimpleLabel := Σ i:Fin (N+1),(@SimpleFunc.range Ω H (m i.val) (g i))

def adaptedSimpleValue (i:Fin (N+1)) (x:Ω) : H := @SimpleFunc.toFun Ω (m i.val) H (g i) x

def simpleLabelAt (i:Fin (N+1)) (x:Ω) : SimpleLabel g :=
  ⟨i,⟨adaptedSimpleValue g i x,@SimpleFunc.mem_range_self Ω H (m i.val) (g i) x⟩⟩

def simpleLabelPath (x:Ω) : List (SimpleLabel g) :=
  List.ofFn (fun i=>simpleLabelAt g i x)

theorem simpleLabelPath_length (x:Ω) : (simpleLabelPath g x).length=N+1 := List.length_ofFn

theorem simpleLabelAt_value (i:Fin (N+1)) (x:Ω) :
    (simpleLabelAt g i x).2.val=adaptedSimpleValue g i x := rfl

theorem simpleLabelAt_measurable_eq (i:Fin (N+1)) (a:SimpleLabel g) :
    MeasurableSet[m i.val] {x|simpleLabelAt g i x=a} := by
  rcases a with ⟨j,y⟩
  by_cases h:i=j
  · subst j
    have heq : {x|simpleLabelAt g i x=⟨i,y⟩}=(adaptedSimpleValue g i)⁻¹' {y.val} := by
      ext x
      change simpleLabelAt g i x=⟨i,y⟩↔adaptedSimpleValue g i x=y.val
      constructor
      · intro h
        exact congrArg (fun a:SimpleLabel g=>a.2.val) h
      · intro h
        unfold simpleLabelAt
        congr 1
        exact Subtype.ext h
    rw [heq]
    exact @SimpleFunc.measurableSet_fiber Ω H (m i.val) (g i) y.val
  · have H : {x|simpleLabelAt g i x=⟨j,y⟩}=(∅:Set Ω) := by
      ext x
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro he
      exact h (congrArg Sigma.fst he)
    rw [H]
    exact @MeasurableSet.empty Ω (m i.val)

theorem simpleLabelAtom_eq_iInter (w:List (SimpleLabel g)) (hw:w.length≤N+1) :
    actualAtom (simpleLabelPath g) w=
      ⋂ i:Fin w.length,{x|simpleLabelAt g ⟨i.val,i.isLt.trans_le hw⟩ x=w.get i} := by
  ext x
  constructor
  · intro hx
    change (simpleLabelPath g x).take w.length=w at hx
    apply mem_iInter.mpr
    intro i
    have hi : i.val<((simpleLabelPath g x).take w.length).length := by rw [hx]; exact i.isLt
    have H := congrArg (fun l:List (SimpleLabel g)=>l[i.val]?) hx
    change ((simpleLabelPath g x).take w.length)[i.val]?=w[i.val]? at H
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,Option.some.injEq,
      List.getElem_take] at H
    simpa only [simpleLabelPath,List.getElem_ofFn,List.get_eq_getElem] using H
  · intro hx
    change (simpleLabelPath g x).take w.length=w
    apply List.ext_getElem (by rw [List.length_take,simpleLabelPath_length,min_eq_left hw])
    intro i h1 h2
    rw [List.getElem_take]
    have H:=mem_iInter.mp hx (⟨i,h2⟩:Fin w.length)
    simpa only [simpleLabelPath,List.getElem_ofFn,List.get_eq_getElem] using H

theorem simpleLabelAtom_measurable (hm:Monotone m) (k:ℕ) (hk:k≤N) (w:List (SimpleLabel g))
    (hw:w.length≤k+1) :
    MeasurableSet[m k] (actualAtom (simpleLabelPath g) w) := by
  rw [simpleLabelAtom_eq_iInter g w (by omega)]
  apply MeasurableSet.iInter
  intro i
  exact hm (show i.val≤k by omega) _ (simpleLabelAt_measurable_eq g ⟨i.val,by omega⟩ (w.get i))

theorem simpleLabelAt_constant_on_prefix (i:Fin (N+1)) (x y:Ω)
    (hy:y∈actualAtom (simpleLabelPath g) ((simpleLabelPath g x).take (i.val+1))) :
    adaptedSimpleValue g i y=adaptedSimpleValue g i x := by
  have hn (z:Ω) : ((simpleLabelPath g z).take (i.val+1)).length=i.val+1 := by
    rw [List.length_take,simpleLabelPath_length,min_eq_left (by omega)]
  change (simpleLabelPath g y).take ((simpleLabelPath g x).take (i.val+1)).length=
    (simpleLabelPath g x).take (i.val+1) at hy
  rw [hn] at hy
  have he:=congrArg (fun l:List (SimpleLabel g)=>l[i.val]?) hy
  have H (z:Ω) : ((simpleLabelPath g z).take (i.val+1))[i.val]?=
      some (simpleLabelAt g i z) := by
    rw [List.getElem?_eq_getElem (by rw [hn]; omega),List.getElem_take]
    simp only [simpleLabelPath,List.getElem_ofFn]
  change ((simpleLabelPath g y).take (i.val+1))[i.val]?=((simpleLabelPath g x).take (i.val+1))[i.val]? at he
  rw [H y,H x,Option.some.injEq] at he
  exact congrArg (fun a:SimpleLabel g=>a.2.val) he

end
end R256.Actual
