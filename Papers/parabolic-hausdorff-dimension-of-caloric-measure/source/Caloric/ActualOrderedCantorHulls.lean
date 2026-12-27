import Caloric.ActualCantorRepresentatives
import Caloric.ActualCantorLabelGeometry
import Caloric.ActualFiniteGapPartition
import Caloric.ActualPairPhaseState
import Mathlib.Data.Finset.Sort

/-! Canonical ordering of the genuine finite Cantor prefix labels.
The compact carrier in each label has both actual hull endpoints,
with width ξ and adjacent representative gap at least b. These are
proved directly from the exact Cantor expansions, not a replacement
carrier of disjoint intervals. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Function Real Finset

lemma actual_finite_sorted_representatives {E:Type*}[Fintype E]{n:ℕ}
    (hN:Fintype.card E=n+1)(p:E → ℝ)(hP:Injective p):
    ∃e:Fin (n+1)≃E,StrictMono (p∘e) := by
  classical
  let T:=Finset.univ.image p
  have hT:T.card=n+1:=by
    unfold T
    rw [Finset.card_image_of_injective _ hP,Finset.card_univ,hN]
  let f:=T.orderEmbOfFin hT
  have hMem:∀i:Fin (n+1),∃x:E,p x=f i:=by
    intro i
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (T.orderEmbOfFin_mem hT i)
    exact ⟨x,he⟩
  let g:Fin (n+1) → E:=fun i=>Classical.choose (hMem i)
  have hG:∀i,p (g i)=f i:=fun i=>Classical.choose_spec (hMem i)
  have hg:Injective g:=by
    intro i j h
    apply f.injective
    rw [←hG i,←hG j,h]
  have hbij:Bijective g:=(Fintype.bijective_iff_injective_and_card g).2 ⟨hg,by simpa using hN.symm⟩
  let e:=Equiv.ofBijective g hbij
  refine ⟨e,?_⟩
  intro i j hij
  change p (g i) < p (g j)
  rw [hG i,hG j]
  exact f.strictMono hij

structure ActualOrderedCantor (k:ℕ)(ρ:ℝ)(n:ℕ) where
  labels:Fin (n+1)≃(Fin k → Bool)
  ordered:StrictMono (fun i=>rescaledCantorPoint ((1/2:ℝ)^18) ρ (labels i))
  separated:∀i:Fin n,((1/2:ℝ)^18)≤
    rescaledCantorPoint ((1/2:ℝ)^18) ρ (labels i.succ)-
      rescaledCantorPoint ((1/2:ℝ)^18) ρ (labels i.castSucc)

namespace ActualOrderedCantor

variable {k n:ℕ}{ρ:ℝ}
def p (O:ActualOrderedCantor k ρ n)(i:Fin (n+1)):ℝ:=
  rescaledCantorPoint ((1/2:ℝ)^18) ρ (O.labels i)
def l (O:ActualOrderedCantor k ρ n)(i:Fin (n+1)):ℝ:=
  O.p i-groupHullWidth ((1/2:ℝ)^18) ρ

def pointCarrier (O:ActualOrderedCantor k ρ n):Set (Spatial 1):=
  Set.range (fun i:Fin (n+1)=>(lineSpaceTime (O.p i)).1)

lemma pointCarrier_closed (O:ActualOrderedCantor k ρ n):IsClosed O.pointCarrier:=Set.finite_range _ |>.isClosed

lemma endpoints (O:ActualOrderedCantor k ρ n)(hρ:0 < ρ)(hρ1:ρ < 1)(hk:0 < k)(i:Fin (n+1)):
    (lineSpaceTime (O.l i)).1∈actualSpatialGroup ρ (O.labels i) ∧
      (lineSpaceTime (O.p i)).1∈actualSpatialGroup ρ (O.labels i):=by
  simp only [actualSpatialGroup_coordinate,lineSpaceTime_coord]
  exact ⟨actual_rescaled_prefix_left_mem hρ hρ1 hk _,actual_rescaled_prefix_right_mem hρ hρ1 _⟩

lemma actual_box_cover (O:ActualOrderedCantor k ρ n)(hρ:0 < ρ)(hρ1:ρ < 1)(hk:0 < k):
    actualRescaledCantor ρ k⊆{x:Spatial 1|x 0∈⋃i:Fin (n+1),Icc (O.l i) (O.p i)}:=by
  intro x hx
  obtain ⟨e,he⟩:=mem_iUnion.mp hx
  let i:=O.labels.symm e
  have hi:O.labels i=e:=O.labels.apply_symm_apply e
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  unfold l p
  rw [hi]
  exact rescaled_piece_box (by positivity) hρ hρ1 hk e ((actualSpatialGroup_coordinate e).mp he)

lemma point_box_cover (O:ActualOrderedCantor k ρ n):
    O.pointCarrier⊆{x:Spatial 1|x 0∈⋃i:Fin (n+1),Icc (O.p i) (O.p i)}:=by
  rintro x ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i,by rw [lineSpaceTime_coord];exact ⟨le_rfl,le_rfl⟩⟩

lemma left_le_right (O:ActualOrderedCantor k ρ n)(hρ:0 < ρ)(hρ1:ρ < 1):∀i,O.l i≤O.p i:=by
  intro i
  unfold l groupHullWidth
  have h:0≤((1/2:ℝ)^18)*ρ/(1-ρ):=by positivity
  linarith

lemma adjacent_gap (O:ActualOrderedCantor k ρ n)(hρ:0 < ρ)(hρ3:ρ≤1/3):
    ∀i:Fin n,((1/2:ℝ)^18)/2≤O.l i.succ-O.p i.castSucc:=by
  intro i
  have hP:groupHullWidth ((1/2:ℝ)^18) ρ≤((1/2:ℝ)^18)/2:=by
    unfold groupHullWidth
    apply (div_le_iff₀ (by linarith :0 < 1-ρ)).2
    nlinarith
  have hS:=O.separated i
  change ((1/2:ℝ)^18)≤O.p i.succ-O.p i.castSucc at hS
  unfold l
  linarith

lemma compact_gap_disjoint (O:ActualOrderedCantor k ρ n)(hρ:0 < ρ)(hρ3:ρ≤1/3)(hk:0 < k)
    (i:Fin n):
    ∀x:Spatial 1,O.p i.castSucc < x 0 → x 0 < O.l i.succ → x∉actualRescaledCantor ρ k:=by
  have hρ1:ρ < 1:=by linarith
  have hLR:=O.left_le_right hρ hρ1
  have hAdj:∀j:Fin n,O.p j.castSucc < O.l j.succ:=fun j=>by linarith [O.adjacent_gap hρ hρ3 j]
  have hCov:=actual_finiteHull_gap_cover hLR hAdj
  intro x ha hb hx
  have hIn:x 0∈⋃j:Fin (n+1),Icc (O.l j) (O.p j):=O.actual_box_cover hρ hρ1 hk hx
  have hOut:x 0∈(⋃j:Fin (n+1),Icc (O.l j) (O.p j))ᶜ:=by
    rw [hCov]
    exact mem_iUnion.mpr ⟨.interior i,⟨ha,hb⟩⟩
  exact hOut hIn

end ActualOrderedCantor

theorem actual_ordered_cantor_exists {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hρSep:2*ρ≤(1/2:ℝ)^18):
    ∃n:ℕ,Nonempty (ActualOrderedCantor k ρ n):=by
  let b:ℝ:=(1/2:ℝ)^18
  let E:=Fin k → Bool
  have hB:b≤1-ρ:=by unfold b;norm_num;linarith
  have hSep:∀e f:E,e≠f → b≤|rescaledCantorPoint b ρ e-rescaledCantorPoint b ρ f|:=
    fun e f h=>actual_distinct_representatives_dist (by unfold b;positivity) (by unfold b;norm_num)
      hρ hρ3 hB hρSep hk h
  have hinj:Injective (rescaledCantorPoint b ρ (k:=k)):=by
    intro e f h;by_contra hne
    have hS:=hSep e f hne
    rw [h,sub_self,abs_zero] at hS
    unfold b at hS;norm_num at hS
  let n:=Fintype.card E-1
  have hN:Fintype.card E=n+1:=by
    unfold n
    have hPos:Fintype.card E > 0:=Fintype.card_pos
    omega
  obtain ⟨e,he⟩:=actual_finite_sorted_representatives hN (rescaledCantorPoint b ρ) hinj
  refine ⟨n,⟨⟨e,he,?_⟩⟩⟩
  intro i
  have hI:i.castSucc < i.succ:=by simp [Fin.lt_def]
  have hp:rescaledCantorPoint b ρ (e i.castSucc) < rescaledCantorPoint b ρ (e i.succ):=he hI
  have hS:=hSep (e i.succ) (e i.castSucc) (fun h=>hI.ne' (e.injective h))
  rw [abs_of_pos (sub_pos.mpr hp)] at hS
  exact hS

end Caloric.Actual
