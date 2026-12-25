import R411.ChanHierarchyLevels
import R411.ChanTestTransfer
import R411.GeometryChanRaw
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3500000

def chanRawConst (d:ℕ)(K:ℝ):ℝ:=(d+2:ℕ)*(K+d+1)

/-- Convert the synchronous occupied levels into the exact raw Chan tree
with a separate analytic root and terminal leaves. The original
branching at most 2b, literal assigned cap 2q/b^j, and arbitrary-plane
crossing exponents remain. -/
theorem chanRaw_of_levels {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    {q K A:ℝ}{b J p:ℕ}(hd:2≤d)(hb:2≤b)(hq:1≤q)(hK:0≤K)
    (hJ:(b:ℝ)^J≤q)(hJ':q<(b:ℝ)^(J+1))
    (hy:geometryGeneralPosition y)
    (H:ChanHierarchyLevels d F Q (Fin d↪Q) y (geometryTestFamily y hy) q b J p A)
    (cross:∀ j≤J,(chanMaxCross (H.level j).P (geometryTestFamily y hy):ℝ)≤
      K*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))):
    Nonempty (ActualChanRawTree d b (2*b) (max d (2*b)) F (chanRawConst d K) q Q y):=by
  let P (j:ℕ):= (H.level j).P
  let I (j:ℕ):Type := match j with
    | 0 => Unit
    | j+1 => (P j).I
  let instI (j:ℕ):Fintype (I j):= match j with
    | 0 => inferInstance
    | j+1 => (P j).instI
  letI (j:ℕ):Fintype (I j):=instI j
  let cell (j:ℕ):I j→Set (DVec d) := match j with
    | 0 => fun _=>univ
    | j+1 => (P j).cell
  let leaf (j:ℕ):I j→Bool := match j with
    | 0 => fun _=>false
    | j+1 => fun i=>decide (J≤j ∨ Fintype.card ((P j).fiber i)≤d)
  let path (a:Q):∀ j,I j:=fun j=>match j with
    | 0 => ()
    | j+1 => (P j).path a
  let par (j:ℕ):I (j+1)→I j:=match j with
    | 0 => fun _=>()
    | j+1 => H.parent j
  let L (j:ℕ):ℕ := match j with
    | 0 => 1
    | j+1 => (d+2)*(chanMaxCross (P j) (geometryTestFamily y hy)+d)
  have pathEq (j:ℕ)(a:Q):par j (path a (j+1))=path a j:=by
    cases j with
    | zero=>rfl
    | succ j=>exact H.hPath j a
  have bR:0<(b:ℝ):=by exact_mod_cast (by omega:0<b)
  have b1:1≤(b:ℝ):=by exact_mod_cast (by omega:1≤b)
  have Hlog:0≤Real.log (2+q):=Real.log_nonneg (by linarith)
  have Bβ:0 ≤ β d:=(tree_exponents_order hd).1.le.trans (tree_exponents_order hd).2.1.le
  have Bα:0 ≤ α d:=Bβ.trans (tree_exponents_order hd).2.2.le
  have Bpositive:0≤chanRawConst d K:=by unfold chanRawConst;positivity
  refine ⟨{
    J:=J
    hJ:=hJ
    I:=I
    instI:=instI
    C:=cell
    leaf:=leaf
    par:=par
    path:=path
    hpath:=fun a j=>pathEq j a
    hEnd:=?_ 
    L:=L
    hcross:=?_
    hbranch:=?_
    hL:=?_
    hCard:=?_
    hLeafCard:=?_
    A:=fun j=>(P j).a
    c:=fun j=>(P j).c
    hA:=fun j=>(P j).hA
    hC:=fun j i _=>rfl
    hbounded:=fun j i _=>(P j).hBound i
    hMem:=fun a j _=>(P j).hMem a
    hNonleafCard:=?_ }⟩
  · intro a
    change decide (J≤J ∨ Fintype.card ((P J).fiber ((P J).path a))≤d)=true
    simp
  · intro j hj ξ
    cases j with
    | zero=>
      apply (Finset.card_le_univ _).trans_eq
      change Fintype.card Unit=1
      simp
    | succ j=>
      change (Finset.univ.filter (fun i:(P j).I=>ξ∈(if j+1=0 then univ else
        if leaf (j+1) i then ∅ else actualCrossMask ((P j).cell i)))).card≤_
      simp only [Nat.succ_ne_zero,if_false]
      apply (Finset.card_le_card (t:=Finset.univ.filter (fun i:(P j).I=>ξ∈actualCrossMask ((P j).cell i))) ?_).trans
        (chanMaxCross_actual (P j) hy ξ)
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      split_ifs at hi with Hleaf
      · exact False.elim hi
      · exact hi
  · intro j hj i
    cases j with
    | zero=>
      exact ((Finset.card_le_univ _).trans_eq H.hRoot).trans (by omega)
    | succ j=>exact H.hBranch j i
  · intro j hj
    cases j with
    | zero=>
      simp only [L,Nat.cast_one,pow_zero,Real.one_rpow,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg Bpositive (by linarith))
    | succ j=>
      have hj':j≤J:=by omega
      have hT:((b:ℝ)^j)≤(b:ℝ)^(j+1):=pow_le_pow_right₀ b1 (by omega)
      have pa:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤(b:ℝ)^j) hT Bα
      have pb:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤(b:ℝ)^j) hT Bβ
      let U:=((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)
      let V:=((b:ℝ)^(j+1))^(α d)+((b:ℝ)^(j+1))^(β d)*Real.log (2+q)
      have UV:U≤V:=add_le_add pa (mul_le_mul_of_nonneg_right pb Hlog)
      have V1:1≤V:=by
        have H:=Real.one_le_rpow (one_le_pow₀ b1 (n:=j+1)) Bα
        have H2:=mul_nonneg (Real.rpow_nonneg (by positivity:0≤(b:ℝ)^(j+1)) (β d)) Hlog
        dsimp[V];linarith
      have CM:(chanMaxCross (P j) (geometryTestFamily y hy):ℝ)≤K*V:=(cross j hj').trans (mul_le_mul_of_nonneg_left UV hK)
      have D:(d:ℝ)≤(d:ℝ)*V:=le_mul_of_one_le_right (Nat.cast_nonneg _) V1
      have VC:0≤V:=by linarith
      change (((d+2)*(chanMaxCross (P j) (geometryTestFamily y hy)+d):ℕ):ℝ)≤1+chanRawConst d K*V
      unfold chanRawConst
      push_cast
      have F:=mul_le_mul_of_nonneg_left (add_le_add CM D) (show 0≤(d:ℝ)+2 by positivity)
      nlinarith only [F,show 0≤((d:ℝ)+2)*V by positivity]
  · intro j hj i hl
    have Hc: (Fintype.card ((P j).fiber i):ℝ)≤2*q/chanLevelSize b J j :=(H.level j).hCap i
    rw [show chanLevelSize b J j=(b:ℝ)^j by simp [chanLevelSize,min_eq_left hj]] at Hc
    have e:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [e];exact Hc
  · intro j hj i hl
    have Lf : J≤j ∨ Fintype.card ((P j).fiber i)≤d:=of_decide_eq_true hl
    have eq:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [eq]
    rcases Lf with Jle|small
    · have e:j=J:=by omega
      have C: (Fintype.card ((P j).fiber i):ℝ)≤2*q/(b:ℝ)^J:=by
        have HH:(Fintype.card ((P j).fiber i):ℝ)≤2*q/chanLevelSize b J j:=(H.level j).hCap i
        rw [show chanLevelSize b J j=(b:ℝ)^J by simp [chanLevelSize,min_eq_right Jle]] at HH
        exact HH
      have qv:q<(b:ℝ)*(b:ℝ)^J:=by simpa only [pow_succ'] using hJ'
      have c:2*q/(b:ℝ)^J<2*(b:ℝ):=(div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      exact (Nat.cast_le.mp (show (Fintype.card ((P j).fiber i):ℝ)≤((2*b:ℕ):ℝ) by push_cast;linarith [C,c])).trans (le_max_right _ _)
    · exact small.trans (le_max_left _ _)
  · intro j i hl
    have Hf:¬(J≤j ∨ Fintype.card ((P j).fiber i)≤d):=of_decide_eq_false hl
    have eq:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [eq];omega

end
end R411
