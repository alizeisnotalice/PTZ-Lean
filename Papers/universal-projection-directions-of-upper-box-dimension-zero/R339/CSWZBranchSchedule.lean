import Mathlib
namespace R339.CSWZ
open Set Finset Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
/-- List of actual adjacent intervals with given (reverse-order)
integer block widths. The head is the finest block. -/
def macroSchedule : List ℕ→List (ℕ×ℕ)
  | []=>[]
  | l::ls=>(ls.sum,ls.sum+l)::macroSchedule ls

lemma macroSchedule_bounds {ls:List ℕ}{p:ℕ×ℕ}(hp:p∈macroSchedule ls):
    p.1≤p.2∧p.2≤ls.sum:=by
  induction ls with
  |nil=>simp [macroSchedule] at hp
  |cons l ls ih=>
    simp only [macroSchedule,List.mem_cons] at hp
    simp only [List.sum_cons]
    rcases hp with rfl|hp
    · simp only [Prod.fst,Prod.snd];omega
    · have H:=ih hp;omega

lemma macroSchedule_nodup (ls:List ℕ)(hpos:∀l∈ls,0<l):
    (macroSchedule ls).Nodup:=by
  induction ls with
  |nil=>simp [macroSchedule]
  |cons l ls ih=>
    rw [macroSchedule,List.nodup_cons]
    refine ⟨?_,ih (fun w hw=>hpos w (List.mem_cons_of_mem _ hw))⟩
    intro H
    have HP:=macroSchedule_bounds H
    have hL:=hpos l (List.mem_cons_self)
    have HH:=HP.2
    change ls.sum+l≤ls.sum at HH
    omega

/-- A finite family of disjoint real-interior integer intervals
extends to a genuine adjacent integer scale partition with at most
2|L|+1 positive blocks. No interval is split by the extra endpoints. -/
theorem actual_interval_schedule (L:Finset (ℕ×ℕ)):
    ∀n:ℕ,(∀p∈L,p.1<p.2∧p.2≤n)→
    (L:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Ioo (p.1:ℝ) (p.2:ℝ))→
    ∃ls:List ℕ,ls.sum=n∧ls.length≤2*L.card+1∧
      (∀l∈ls,0<l)∧∀p∈L,p∈macroSchedule ls:=by
  induction L using Finset.strongInductionOn with
  | _ L ih=>
    intro n hB hD
    by_cases hL:L.Nonempty
    · obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image L Prod.snd hL
      let a:=p.1
      let b:=p.2
      let L0:=L.erase p
      have hAB:a<b:=(hB p hp).1
      have hBn:b≤n:=(hB p hp).2
      have hSub:L0⊆L:=Finset.erase_subset _ _
      have hSmall:L0⊂L:=Finset.erase_ssubset hp
      have hBefore:∀q∈L0,q.1<q.2∧q.2≤a:=by
        intro q hq
        have hqL:=hSub hq
        have hqN:q≠p:=(Finset.mem_erase.mp hq).1
        refine ⟨(hB q hqL).1,?_⟩
        by_contra! H
        have hQp:q.2≤b:=hMax q hqL
        have hQ:(max (q.1:ℝ) (a:ℝ))<(q.2:ℝ):=max_lt (by exact_mod_cast (hB q hqL).1) (by exact_mod_cast H)
        let x:ℝ:=(max (q.1:ℝ) (a:ℝ)+(q.2:ℝ))/2
        have hX1:(q.1:ℝ)<x:=by unfold x;linarith only [hQ,le_max_left (q.1:ℝ) (a:ℝ)]
        have hX2:(a:ℝ)<x:=by unfold x;linarith only [hQ,le_max_right (q.1:ℝ) (a:ℝ)]
        have hX3:x<(q.2:ℝ):=by unfold x;linarith only [hQ]
        have hX4:x<(b:ℝ):=hX3.trans_le (by exact_mod_cast hQp)
        exact Set.disjoint_left.mp (hD hqL hp hqN) ⟨hX1,hX3⟩ ⟨hX2,hX4⟩
      obtain ⟨ls,hls,hLen,hPos,hMem⟩:=ih L0 hSmall a hBefore (fun x hx y hy hne=>hD (hSub hx) (hSub hy) hne)
      have hCard:L0.card+1=L.card:=Finset.card_erase_add_one hp
      let ws:=(b-a)::ls
      have hwpos:∀l∈ws,0<l:=by
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · omega
        · exact hPos l hl
      have hws:ws.sum=b:=by unfold ws;simp only [List.sum_cons,hls];omega
      have hWlen:ws.length≤2*L.card:=by unfold ws;simp only [List.length_cons];omega
      have hWmem:∀q∈L,q∈macroSchedule ws:=by
        intro q hq
        by_cases hqp:q=p
        · subst q
          simp only [ws,macroSchedule,List.mem_cons,hls]
          left
          apply Prod.ext
          · rfl
          · change b=a+(b-a);omega
        · have hq0:q∈L0:=Finset.mem_erase.mpr ⟨hqp,hq⟩
          exact List.mem_cons_of_mem _ (hMem q hq0)
      by_cases he:b=n
      · exact ⟨ws,hws.trans he,by omega,hwpos,hWmem⟩
      · let vs:=(n-b)::ws
        refine ⟨vs,?_,?_,?_,?_⟩
        · unfold vs;simp only [List.sum_cons,hws];omega
        · unfold vs;simp only [List.length_cons];omega
        · intro l hl
          rcases List.mem_cons.mp hl with rfl|hl
          · omega
          · exact hwpos l hl
        · intro q hq
          exact List.mem_cons_of_mem _ (hWmem q hq)
    · have hEmpty:L=∅:=Finset.not_nonempty_iff_eq_empty.mp hL
      by_cases hn:n=0
      · exact ⟨[],by simp [hn],by simp,by simp,by simp [hEmpty]⟩
      · exact ⟨[n],by simp,by simp,by intro l hl;have H:l=n:=List.mem_singleton.mp hl;omega,by simp [hEmpty]⟩

def realBranchCell (p:ℕ×ℕ):ℝ×ℝ:=((p.1:ℝ),(p.2:ℝ))
def natBranchCell (p:ℝ×ℝ):ℕ×ℕ:=(⌊p.1⌋₊,⌊p.2⌋₊)

lemma natBranchCell_real (p:ℕ×ℕ):natBranchCell (realBranchCell p)=p:=by
  apply Prod.ext <;> simp [natBranchCell,realBranchCell]

lemma realBranchCell_nat_of_rep {p:ℝ×ℝ}(h:∃a b:ℕ,p=((a:ℝ),(b:ℝ))):
    realBranchCell (natBranchCell p)=p:=by
  obtain ⟨a,b,rfl⟩:=h
  change realBranchCell (natBranchCell (realBranchCell (a,b)))=_
  rw [natBranchCell_real]
  rfl

/-- Transfer genuine real integer-endpoint intervals to a natural
schedule, preserving exact length and disjoint interior geometry. -/
theorem actual_real_interval_schedule (L:Finset (ℝ×ℝ))(n:ℕ)
    (hRep:∀p∈L,∃a b:ℕ,a<b∧b≤n∧p=((a:ℝ),(b:ℝ)))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ∃ls:List ℕ,ls.sum=n∧ls.length≤2*L.card+1∧(∀l∈ls,0<l)∧
      (∀p∈L,natBranchCell p∈macroSchedule ls)∧
      (∀p∈L,realBranchCell (natBranchCell p)=p):=by
  let T:=L.image natBranchCell
  have hInv:∀p∈L,realBranchCell (natBranchCell p)=p:=fun p hp=>by
    obtain ⟨a,b,_,_,he⟩:=hRep p hp
    exact realBranchCell_nat_of_rep ⟨a,b,he⟩
  have hB:∀p∈T,p.1<p.2∧p.2≤n:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨a,b,hab,hbn,rfl⟩:=hRep q hq
    simpa [natBranchCell] using (show a<b∧b≤n from ⟨hab,hbn⟩)
  have hDisj:(T:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Ioo (p.1:ℝ) (p.2:ℝ)):=by
    intro p hp q hq hpq
    obtain ⟨p0,hp0,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨q0,hq0,rfl⟩:=Finset.mem_image.mp hq
    have hne:p0≠q0:=fun H=>hpq (congrArg natBranchCell H)
    have H:=hD hp0 hq0 hne
    change Disjoint (Ioo (realBranchCell (natBranchCell p0)).1 (realBranchCell (natBranchCell p0)).2)
      (Ioo (realBranchCell (natBranchCell q0)).1 (realBranchCell (natBranchCell q0)).2)
    rwa [hInv p0 hp0,hInv q0 hq0]
  obtain ⟨ls,hls,hLen,hPos,hMem⟩:=actual_interval_schedule T n hB hDisj
  have hTcard:T.card≤L.card:=Finset.card_image_le
  exact ⟨ls,hls,by omega,hPos,fun p hp=>hMem _ (Finset.mem_image_of_mem _ hp),hInv⟩

lemma list_map_sum_toFinset {A:Type*}(ls:List A)(h:ls.Nodup)(g:A→ℝ):
    (ls.map g).sum=∑p∈ls.toFinset,g p:=by
  induction ls with
  |nil=>simp
  |cons a ls ih=>
    obtain ⟨ha,hn⟩:=List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha),ih hn]

/-- The gaps of the adjacent interval schedule carry zero cost.
This proves exactly that summing all prescribed local exponents
recovers the original selected real-interval gain sum. -/
lemma actual_real_interval_schedule_sum (L:Finset (ℝ×ℝ))(ls:List ℕ)
    (hPos:∀l∈ls,0<l)
    (hMem:∀p∈L,natBranchCell p∈macroSchedule ls)
    (hInv:∀p∈L,realBranchCell (natBranchCell p)=p)
    (g:ℝ×ℝ→ℝ):
    ((macroSchedule ls).map (fun p=>if realBranchCell p∈L then g (realBranchCell p) else 0)).sum
      =∑p∈L,g p:=by
  let F:=(macroSchedule ls).toFinset
  let T:=L.image natBranchCell
  let G:=fun p=>if realBranchCell p∈L then g (realBranchCell p) else 0
  have hT:T⊆F:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (hMem q hq)
  have hZero:∀p∈F,p∉T→G p=0:=by
    intro p hp hNot
    unfold G
    apply if_neg
    intro h
    apply hNot
    exact Finset.mem_image.mpr ⟨realBranchCell p,h,natBranchCell_real p⟩
  rw [list_map_sum_toFinset _ (macroSchedule_nodup ls hPos)]
  have H0:(∑p∈T,G p)=(∑p∈F,G p):=Finset.sum_subset hT hZero
  calc
    _=(∑p∈F,G p):=by
      unfold F G
      congr 1
      · ext p
        simp
    _=(∑p∈T,G p):=H0.symm
    _=_:=by
      unfold T
      rw [Finset.sum_image (g:=natBranchCell) (fun x hx y hy he=>by rw [←hInv x hx,←hInv y hy,he])]
      apply Finset.sum_congr rfl
      intro p hp
      simp [G,hInv p hp,hp]


end
end R339.CSWZ
