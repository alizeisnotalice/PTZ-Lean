import R411.ChanRootPartition
import R411.GeometryChanRaw
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- A small finite label family (including the empty family) has a raw
tree with one terminal cell, with no test family nonemptiness required.
The same uniform b, 2b, max(d,2b), d+3 and Ccross can be used. -/
theorem chanRaw_small {d b:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}{q Ccross:ℝ}
    (hd:2≤d)(hb:2≤b)(hq:1≤q)(hC:0≤Ccross)
    (small:Fintype.card Q≤d):
    Nonempty (ActualChanRawTree d b (2*b) (max d (2*b)) (d+3) Ccross q Q y):=by
  let leaf (j:ℕ)(_ : Unit):Bool:=decide (0<j)
  refine ⟨{
    J:=0
    hJ:=by simpa
    I:=fun _=>Unit
    instI:=fun _=>inferInstance
    C:=fun j _=>if j=0 then univ else geometryPolytope (chanRootA d) (chanRootC d)
    leaf:=leaf
    par:=fun _ _=>()
    path:=fun _ _=>()
    hpath:=fun _ _=>rfl
    hEnd:=by intro a;change decide (0<1)=true;decide
    L:=fun _=>1
    hcross:=?_
    hbranch:=?_
    hL:=?_
    hCard:=?_
    hLeafCard:=?_
    A:=fun _ _=>chanRootA d
    c:=fun _ _=>chanRootC d
    hA:=fun _ _ j=>chanRootA_nonzero (by omega) j
    hC:=by intro j i h;simp
    hbounded:=fun _ _ _=>?_
    hMem:=?_
    hNonleafCard:=?_ }⟩
  · intro j hj ξ
    exact (Finset.card_le_univ _).trans_eq (by simp)
  · intro j hj i
    calc
      _≤Fintype.card Unit:=Finset.card_le_univ _
      _=1:=by simp
      _≤2*b:=by omega
  · intro j hj
    have J:j=0:=by omega
    subst j
    simp only [pow_zero,Real.one_rpow,one_mul,Nat.cast_one]
    exact le_add_of_nonneg_right (mul_nonneg hC (by linarith [Real.log_nonneg (show 1≤2+q by linarith)]))
  · intro j hj i hl
    change decide (0<j+1)=false at hl
    simp at hl
  · intro j hj i hl
    have H:Fintype.card {a:Q //()=i}≤Fintype.card Q:=Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have B:=H.trans (small.trans (le_max_left d (2*b)))
    convert B using 1
    congr 1
    exact Subsingleton.elim _ _
  · simpa using chanRoot_bounded (d:=d) (by omega)
  · intro a j h
    change decide (0<j+1)=false at h
    simp at h
  · intro j i h
    change decide (0<j+1)=false at h
    simp at h

end
end R411
