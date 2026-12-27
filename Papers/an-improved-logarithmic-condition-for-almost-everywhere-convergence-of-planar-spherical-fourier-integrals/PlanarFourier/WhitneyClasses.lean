import PlanarFourier.DyadicGrid
namespace PlanarFourier.OST
open Set
noncomputable section
open scoped Classical
abbrev TreeClass := Fin 10

/-- Original OST §3 class table. Classes 7–9 are reflected to use
a finite lower interval and unbounded upper interval in the tree proof. -/
def rawType (ρ:TreeClass):ℕ := ![1,1,1,1,2,2,2,3,3,3] ρ
def rawM (ρ:TreeClass):ℕ := ![2,2,3,3,1,1,2,4,3,4] ρ
def rawN (ρ:TreeClass):ℕ := ![1,2,1,2,1,1,1,1,1,2] ρ
def rawRight (ρ:TreeClass):Bool := ![false,false,false,false,false,true,true,false,true,false] ρ
def predecessorExponent (ρ:TreeClass):ℤ := ![0,0,0,0,-1,-1,0,1,0,1] ρ
def classReflected (ρ:TreeClass):Bool := decide (rawType ρ=3)
def classM (ρ:TreeClass):ℕ := if classReflected ρ then rawN ρ else rawM ρ
def classN (ρ:TreeClass):ℕ := if classReflected ρ then rawM ρ else rawN ρ
def classRight (ρ:TreeClass):Bool := if classReflected ρ then !(rawRight ρ) else rawRight ρ
def classType (ρ:TreeClass):ℕ := if classReflected ρ then 2 else rawType ρ

lemma classM_bounds (ρ:TreeClass):1≤classM ρ∧classM ρ≤3:=by fin_cases ρ <;> decide
lemma classN_bounds (ρ:TreeClass):1≤classN ρ∧classN ρ≤4:=by fin_cases ρ <;> decide
lemma classType_cases (ρ:TreeClass):classType ρ=1∨classType ρ=2:=by fin_cases ρ <;> decide
lemma predecessorExponent_bounds (ρ:TreeClass):-1≤predecessorExponent ρ∧predecessorExponent ρ≤1:=by fin_cases ρ <;> decide

/-- Off-grid endpoints so that all open/half-open reflection conventions agree. -/
def OffDyadic (a:ℝ):Prop := ∀ J:Dyadic,a≠J.lo

def whitneyGood (a b:ℝ)(J:Dyadic):Prop :=
  a≤J.lo-J.len ∧ J.hi+J.len≤b

def whitneyCell (a b:ℝ)(J:Dyadic):Prop :=
  whitneyGood a b J ∧ ¬whitneyGood a b J.parent

def lowerSelector (ρ:TreeClass)(J:Dyadic):Set ℝ :=
  (J.translate (-(classM ρ:ℤ)-1)).cell

def upperSelector (ρ:TreeClass)(J:Dyadic):Set ℝ :=
  if classType ρ=1 then (J.translate ((classN ρ:ℤ)+1)).cell
  else Ici ((J.translate ((classN ρ:ℤ)+1)).lo)

def classSelector (ρ:TreeClass)(J:Dyadic)(a b:ℝ):Prop :=
  J.right=rawRight ρ ∧
  (if rawType ρ=3 then a<(J.translate (-(rawM ρ:ℤ)-1)).hi
     else a∈(J.translate (-(rawM ρ:ℤ)-1)).cell) ∧
  (if rawType ρ=2 then (J.translate ((rawN ρ:ℤ)+1)).lo≤b
     else b∈(J.translate ((rawN ρ:ℤ)+1)).cell)

lemma lowerSelector_measurable (ρ:TreeClass)(J:Dyadic):MeasurableSet (lowerSelector ρ J):=
  Dyadic.cell_measurable _
lemma upperSelector_measurable (ρ:TreeClass)(J:Dyadic):MeasurableSet (upperSelector ρ J):=by
  unfold upperSelector; split
  · exact Dyadic.cell_measurable _
  · exact measurableSet_Ici

lemma lowerSelector_hi_le (ρ:TreeClass)(J:Dyadic){x:ℝ}(hx:x∈lowerSelector ρ J):x≤J.lo-J.len:=by
  have hm:= (classM_bounds ρ).1
  change (J.translate (-(classM ρ:ℤ)-1)).lo≤x∧x<(J.translate (-(classM ρ:ℤ)-1)).hi at hx
  rw [Dyadic.translate_hi,J.hi_eq_lo_add] at hx
  push_cast at hx
  have hm':(1:ℝ)≤classM ρ:=by exact_mod_cast hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') J.len_pos.le]

lemma upperSelector_lo_le (ρ:TreeClass)(J:Dyadic){x:ℝ}(hx:x∈upperSelector ρ J):J.hi+J.len≤x:=by
  have hn':(1:ℝ)≤classN ρ:=by exact_mod_cast (classN_bounds ρ).1
  have H:(J.translate ((classN ρ:ℤ)+1)).lo≤x:=by
    unfold upperSelector at hx
    split at hx
    · exact hx.1
    · exact hx
  rw [Dyadic.translate_lo,J.hi_eq_lo_add] at *
  push_cast at H
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') J.len_pos.le]

end
end PlanarFourier.OST
