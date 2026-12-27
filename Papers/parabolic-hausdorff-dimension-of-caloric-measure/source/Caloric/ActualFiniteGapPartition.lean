import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Finite real-line hull/ray decomposition. The intervals are actual
sets in ℝ. Every point outside the closed hulls is in a unique genuine
complementary gap or exterior ray. This is the geometrical partition
needed before matching the time-labelled laws of two Cantor systems. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function

inductive GapIndex (n:ℕ) where
  | left : GapIndex n
  | interior : Fin n → GapIndex n
  | right : GapIndex n
  deriving DecidableEq

instance (n:ℕ):Fintype (GapIndex n):=Fintype.ofEquiv (Unit⊕ Fin n ⊕ Unit)
  {toFun:=fun s=>match s with
    | Sum.inl _=>.left
    | Sum.inr (Sum.inl j)=>.interior j
    | Sum.inr (Sum.inr _)=>.right
   invFun:=fun s=>match s with
    | .left=>Sum.inl ()
    | .interior j=>Sum.inr (Sum.inl j)
    | .right=>Sum.inr (Sum.inr ())
   left_inv:=by
     intro s
     rcases s with u|v
     · cases u;rfl
     · rcases v with j|u
       · rfl
       · cases u;rfl
   right_inv:=by intro s;cases s <;> rfl}

def finiteHullGap {n:ℕ}(l r:Fin (n+1) → ℝ):GapIndex n → Set ℝ
  | .left => Iio (l 0)
  | .interior i => Ioo (r i.castSucc) (l i.succ)
  | .right => Ioi (r (Fin.last n))

lemma finiteHullGap_measurable {n:ℕ}(l r:Fin (n+1) → ℝ)(i:GapIndex n):MeasurableSet (finiteHullGap l r i):=by
  cases i <;> simp [finiteHullGap]

/-- The actual hulls are disjoint and sorted. The adjacent separation
assumption implies every earlier right endpoint is below every later
left endpoint. -/
lemma finiteHull_strict_order {n:ℕ}{l r:Fin (n+1) → ℝ}(hLR:∀j,l j≤r j)
    (hAdj:∀i:Fin n,r i.castSucc<l i.succ):
    ∀i j:Fin (n+1),i< j → r i<l j := by
  intro i j hij
  let N:ℕ:=j.val-i.val
  have hN:0<N:=by unfold N;omega
  have hAux:∀m:ℕ,(hm:i.val+m<n+1) → 0<m → r i<l ⟨i.val+m,hm⟩:=by
    intro m
    induction m with
    | zero=>intro hm hp;omega
    | succ m ih=>
      intro hm hp
      have hPrev:i.val+m<n:=by omega
      let a:Fin n:=⟨i.val+m,hPrev⟩
      have hA:=hAdj a
      have hNext:a.succ=⟨i.val+(m+1),hm⟩:=Fin.ext (by simp [a];omega)
      rw [hNext] at hA
      by_cases h0:m=0
      · have ha:a.castSucc=i:=Fin.ext (by simp [a,h0])
        rwa [ha] at hA
      · have hPrev':i.val+m<n+1:=by omega
        have ha:a.castSucc=⟨i.val+m,hPrev'⟩:=rfl
        have hL:=ih hPrev' (Nat.pos_of_ne_zero h0)
        rw [←ha] at hL
        exact (hL.trans_le (hLR a.castSucc)).trans hA
  have he:i.val+N=j.val:=by unfold N;omega
  have hh:i.val+N<n+1:=by rw [he];exact j.isLt
  have hFin:(⟨i.val+N,hh⟩:Fin (n+1))=j:=Fin.ext he
  rw [←hFin]
  exact hAux N hh hN

/-- Each complementary point lies on a single genuine gap/ray. -/
theorem actual_finiteHull_gap_cover {n:ℕ}{l r:Fin (n+1) → ℝ}(hLR:∀j,l j≤r j)
    (hAdj:∀i:Fin n,r i.castSucc<l i.succ):
    (⋃j:Fin (n+1),Icc (l j) (r j))ᶜ=⋃g:GapIndex n,finiteHullGap l r g := by
  have hOrder:=finiteHull_strict_order hLR hAdj
  classical
  ext y
  constructor
  · intro hy
    have hOut:∀j:Fin (n+1),y<l j∨r j<y:=by
      intro j
      have hn:y∉Icc (l j) (r j):=fun h=>hy (mem_iUnion.mpr ⟨j,h⟩)
      by_contra! hh
      exact hn hh
    by_cases hLeft:y<l 0
    · exact mem_iUnion.mpr ⟨.left,hLeft⟩
    by_cases hRight:r (Fin.last n)<y
    · exact mem_iUnion.mpr ⟨.right,hRight⟩
    have hE:∃j:ℕ,∃hj:j<n+1,y<l ⟨j,hj⟩:=
      ⟨n,by omega,(hOut (Fin.last n)).resolve_right hRight⟩
    let j:=Nat.find hE
    obtain ⟨hj,hjL⟩:=Nat.find_spec hE
    have hj0:0< j:=by
      by_contra! hn
      have he:j=0:=by omega
      have hJ:(⟨j,hj⟩:Fin (n+1))=0:=Fin.ext he
      rw [hJ] at hjL
      exact hLeft hjL
    let i:Fin n:=⟨j-1,by omega⟩
    have hNext:i.succ=⟨j,hj⟩:=Fin.ext (by simp [i];omega)
    have hPrev:¬y<l i.castSucc:=by
      intro h
      have hMin:=Nat.find_min' hE (show ∃hj:j-1<n+1,y<l ⟨j-1,hj⟩ from ⟨by omega,h⟩)
      omega
    have hL:r i.castSucc<y:=(hOut i.castSucc).resolve_left hPrev
    exact mem_iUnion.mpr ⟨.interior i,show r i.castSucc<y∧y<l i.succ from ⟨hL,by rwa [hNext]⟩⟩
  · intro hy
    obtain ⟨g,hg⟩:=mem_iUnion.mp hy
    intro hU
    obtain ⟨j,hj⟩:=mem_iUnion.mp hU
    cases g with
    | left=>
      change y<l 0 at hg
      by_cases hJ:j=0
      · exact hg.not_ge (hJ ▸ hj.1)
      · have hLt:(0:Fin (n+1))< j:=bot_lt_iff_ne_bot.mpr hJ
        exact hg.not_ge ((hLR 0).trans ((hOrder 0 j hLt).le.trans hj.1))
    | right=>
      change r (Fin.last n)<y at hg
      by_cases hJ:j=Fin.last n
      · exact hg.not_ge (hJ ▸ hj.2)
      · have hLt:j<Fin.last n:=lt_of_le_of_ne (Fin.le_last j) hJ
        exact hg.not_ge (hj.2.trans ((hOrder j (Fin.last n) hLt).le.trans (hLR _)))
    | interior i=>
      change r i.castSucc<y∧y<l i.succ at hg
      by_cases hJ:j≤ i.castSucc
      · by_cases hEq:j=i.castSucc
        · exact hg.1.not_ge (hEq ▸ hj.2)
        · exact hg.1.not_ge (hj.2.trans ((hOrder j i.castSucc (lt_of_le_of_ne hJ hEq)).le.trans (hLR _)))
      · have hJ':i.succ≤ j:=by change (i.succ:Fin (n+1)).val≤ j.val;change ¬j.val≤ i.castSucc.val at hJ;simp at hJ ⊢;omega
        by_cases hEq:j=i.succ
        · exact hg.2.not_ge (hEq ▸ hj.1)
        · exact hg.2.not_ge ((hLR i.succ).trans ((hOrder i.succ j (lt_of_le_of_ne hJ' (Ne.symm hEq))).le.trans hj.1))

/-- The actual complementary gaps/rays are pairwise disjoint. -/
theorem actual_finiteHull_gap_disjoint {n:ℕ}{l r:Fin (n+1) → ℝ}(hLR:∀j,l j≤r j)
    (hAdj:∀i:Fin n,r i.castSucc<l i.succ):
    Pairwise (Disjoint on finiteHullGap l r) := by
  have hOrder:=finiteHull_strict_order hLR hAdj
  have hLeft(j:Fin (n+1)):l 0≤r j:=by
    by_cases he:j=0
    · simpa [he] using hLR 0
    · exact (hLR 0).trans ((hOrder 0 j (bot_lt_iff_ne_bot.mpr he)).le.trans (hLR j))
  have hRight(j:Fin (n+1)):l j≤r (Fin.last n):=by
    by_cases he:j=Fin.last n
    · simpa [he] using hLR (Fin.last n)
    · exact (hLR j).trans ((hOrder j (Fin.last n) (lt_of_le_of_ne (Fin.le_last j) he)).le.trans (hLR _))
  intro g h hNe
  apply Set.disjoint_left.2
  intro y hy hz
  cases g with
  | left=>
    change y<l 0 at hy
    cases h with
    | left=>exact hNe rfl
    | right=>exact hy.not_ge ((hLeft _).trans (show r (Fin.last n)≤y from hz.le))
    | interior j=>exact hy.not_ge ((hLeft j.castSucc).trans hz.1.le)
  | right=>
    change r (Fin.last n)<y at hy
    cases h with
    | left=>exact hy.not_ge (hz.le.trans (hRight 0))
    | right=>exact hNe rfl
    | interior j=>exact hy.not_ge (hz.2.le.trans (hRight j.succ))
  | interior i=>
    change r i.castSucc<y∧y<l i.succ at hy
    cases h with
    | left=>exact hy.1.not_ge (hz.le.trans (hLeft i.castSucc))
    | right=>exact hy.2.not_ge ((hRight i.succ).trans hz.le)
    | interior j=>
      change r j.castSucc<y∧y<l j.succ at hz
      have hij:i≠j:=fun he=>hNe (congrArg GapIndex.interior he)
      rcases lt_or_gt_of_ne hij with hLt|hGt
      · have hFin:i.succ≤ j.castSucc:=by change i.val+1≤ j.val;omega
        have hB:l i.succ≤r j.castSucc:=by
          rcases lt_or_eq_of_le hFin with h|h
          · exact (hLR _).trans ((hOrder _ _ h).le.trans (hLR _))
          · rw [h];exact hLR _
        exact hy.2.not_ge (hB.trans hz.1.le)
      · have hFin:j.succ≤ i.castSucc:=by change j.val+1≤ i.val;omega
        have hB:l j.succ≤r i.castSucc:=by
          rcases lt_or_eq_of_le hFin with h|h
          · exact (hLR _).trans ((hOrder _ _ h).le.trans (hLR _))
          · rw [h];exact hLR _
        exact hz.2.not_ge (hB.trans hy.1.le)

end Caloric.Actual
