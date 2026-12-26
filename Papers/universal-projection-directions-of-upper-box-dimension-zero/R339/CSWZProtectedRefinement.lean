import Mathlib
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def fiberSet {I A:Type*}(J:Finset I)(Z:I→A)(y:A):Finset I:=J.filter fun x=>Z x=y

def Protected {I A:Type*}(J T:Finset I)(Z:I→A)(κ:ℝ):Prop:=
  ∀y∈T.image Z,κ*((fiberSet J Z y).card:ℝ)≤(fiberSet T Z y).card

lemma protected_mul {I A:Type*}{J T U:Finset I}{Z:I→A}{κ κ':ℝ}
    (hUT:U⊆T)(hκ':0≤κ')(h1:Protected J T Z κ)(h2:Protected T U Z κ'):
    Protected J U Z (κ*κ'):=by
  intro y hy
  have hT:=Finset.image_subset_image hUT hy
  have H:=mul_le_mul_of_nonneg_left (h1 y hT) hκ'
  rw [←mul_assoc,mul_comm κ' κ] at H
  exact H.trans (h2 y hy)

def fiberPotential {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i):ℕ:=
  ∑i:Fin R, (J.filter fun x=>Z i x ∈ T.image (Z i)).card

lemma fiberPotential_le {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i):
    fiberPotential J T Z≤R*J.card:=by
  unfold fiberPotential
  exact (Finset.sum_le_sum fun i _=>Finset.card_filter_le _ _).trans_eq (by simp)
lemma fiberPotential_mono {I:Type*}{R:ℕ}{A:Fin R→Type*}(J:Finset I){T U:Finset I}(Z:(i:Fin R)→I→A i)(h:T⊆U):
    fiberPotential J T Z≤fiberPotential J U Z:=by
  unfold fiberPotential
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxJ,hxZ⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxJ,Finset.image_subset_image h hxZ⟩

lemma fiberPotential_drop {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i)
    (i:Fin R)(y:A i)(hy:y∈T.image (Z i)):
    fiberPotential J (T.filter fun x=>Z i x≠y) Z+(fiberSet J (Z i) y).card≤fiberPotential J T Z:=by
  let U:=T.filter fun x=>Z i x≠y
  let S:=fun j:Fin R=>J.filter fun x=>Z j x∈U.image (Z j)
  let V:=fun j:Fin R=>J.filter fun x=>Z j x∈T.image (Z j)
  let F:=fiberSet J (Z i) y
  have hSub:∀j,S j⊆V j:=fun j x hx=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,Finset.image_subset_image (Finset.filter_subset _ _) (Finset.mem_filter.mp hx).2⟩
  have hD:Disjoint (S i) F:=by
    rw [Finset.disjoint_left]
    intro x hx hxF
    have he:Z i x=y:=(Finset.mem_filter.mp hxF).2
    obtain ⟨z,hz,hzEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).2
    exact (Finset.mem_filter.mp hz).2 (hzEq.trans he)
  have hUF:S i∪F⊆V i:=by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hSub i h
    · obtain ⟨h1,h2⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1,h2.symm ▸ hy⟩
  have hI:(S i).card+F.card≤(V i).card:=by rw [←Finset.card_union_of_disjoint hD];exact Finset.card_le_card hUF
  have H:∑j:Fin R,((S j).card+if j=i then F.card else 0)≤∑j:Fin R,(V j).card:=by
    apply Finset.sum_le_sum
    intro j _
    by_cases he:j=i
    · subst j;simpa using hI
    · simpa [he] using (Finset.card_le_card (hSub j))
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at H
  simpa [fiberPotential,U,S,V,F] using H

/-- Genuine simultaneous protected-fiber pruning. The incidence-card
loss is controlled by the potential of surviving original fibers,
so repeated pruning cannot double-charge a fiber. -/
theorem protected_refine_potential {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i)
    (κ:ℝ)(hκ:0≤κ):
    ∃U⊆T,(∀i,Protected J U (Z i) κ)∧
      (T.card:ℝ)≤(U.card:ℝ)+κ*((fiberPotential J T Z:ℝ)-fiberPotential J U Z):=by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h:∀i,Protected J T (Z i) κ
    · exact ⟨T,Finset.Subset.refl _,h,by simp⟩
    · unfold Protected at h
      push_neg at h
      obtain ⟨i,y,hy,hBad⟩:=h
      let V:=T.filter fun x=>Z i x≠y
      have hV:T.card=V.card+(fiberSet T (Z i) y).card:=by
        have h:=Finset.filter_card_add_filter_neg_card_eq_card (s:=T) (p:=fun x=>Z i x=y)
        simpa [V,fiberSet,Nat.add_comm] using h.symm
      have hF:(fiberSet T (Z i) y).Nonempty:=by
        obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩
      have hSS:V⊂T:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h=>by rw [h] at hV; have H:=hF.card_pos;omega⟩
      obtain ⟨U,hUT,hProt,hLoss⟩:=ih V hSS
      have hDrop:=fiberPotential_drop J T Z i y hy
      have hDropR:((fiberPotential J V Z:ℝ)+(fiberSet J (Z i) y).card:ℝ)≤fiberPotential J T Z:=by exact_mod_cast hDrop
      refine ⟨U,hUT.trans hSS.subset,hProt,?_⟩
      have hCard:(T.card:ℝ)=(V.card:ℝ)+(fiberSet T (Z i) y).card:=by exact_mod_cast hV
      have hDrop':κ*(fiberPotential J V Z:ℝ)+κ*((fiberSet J (Z i) y).card:ℝ)≤κ*(fiberPotential J T Z:ℝ):=by
        rw [←mul_add];exact mul_le_mul_of_nonneg_left hDropR hκ
      linarith

/-- CSWZ II Lemma 3.10 for arbitrary finite incidence set and
heterogeneously typed maps. Exactly half of the initial refinement
survives and every remaining fiber is protected at the source ratio. -/
theorem simultaneous_protected_refine {I:Type*}{R:ℕ}(hR:0<R){A:Fin R→Type*}(J T:Finset I)(hT:T.Nonempty)(hTJ:T⊆J)
    (Z:(i:Fin R)→I→A i):
    ∃U⊆T,((T.card:ℝ)/2≤(U.card:ℝ))∧U.Nonempty∧
      ∀i,Protected J U (Z i) ((T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ))):=by
  have hJ:J.Nonempty:=hT.mono hTJ
  let κ:ℝ:=(T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ))
  have hκ:0≤κ:=by unfold κ;positivity
  obtain ⟨U,hU,hProt,hLoss⟩:=protected_refine_potential J T Z κ hκ
  have hB:κ*(fiberPotential J T Z:ℝ)≤(T.card:ℝ)/2:=by
    have h1:κ*(fiberPotential J T Z:ℝ)≤κ*((R:ℝ)*(J.card:ℝ)):=mul_le_mul_of_nonneg_left (by exact_mod_cast fiberPotential_le J T Z) hκ
    refine h1.trans_eq ?_
    unfold κ
    field_simp [show (R:ℝ)≠0 by exact_mod_cast hR.ne',show (J.card:ℝ)≠0 by exact_mod_cast hJ.card_pos.ne'];ring
  have hLow:(T.card:ℝ)/2≤(U.card:ℝ):=by
    have H:=mul_nonneg hκ (Nat.cast_nonneg (fiberPotential J U Z))
    linarith
  have hUN:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (by exact_mod_cast hT.card_pos:0<(T.card:ℝ)) (by norm_num:0<(2:ℝ))).trans_le hLow)
  exact ⟨U,hU,hLow,hUN,hProt⟩

end
end R339.CSWZ
