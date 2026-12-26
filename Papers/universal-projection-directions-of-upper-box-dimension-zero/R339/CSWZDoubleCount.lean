import Mathlib
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def degree {P F:Type*} [DecidableEq P][DecidableEq F] (T:Finset F)(Q:F→Finset P)(p:P):ℕ:=
  (T.filter fun g=>p∈Q g).card
lemma degree_le {P F:Type*}[DecidableEq P][DecidableEq F](T:Finset F)(Q:F→Finset P)(p:P):degree T Q p≤T.card:=Finset.card_le_card (Finset.filter_subset _ _)
lemma double_count {P F:Type*}[DecidableEq P][DecidableEq F](P0:Finset P)(T:Finset F)(Q:F→Finset P)
    (hQ:∀g∈T,Q g⊆P0):
    ∑p∈P0,(degree T Q p:ℝ)=∑g∈T,((Q g).card:ℝ):=by
  have H:∀p:P,(degree T Q p:ℝ)=∑g∈T,if p∈Q g then 1 else 0:=by
    intro p
    simp [degree,Finset.sum_boole]
  rw [Finset.sum_congr rfl (fun p _=>H p),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  have he:P0.filter (fun p=>p∈Q g)=Q g:=by ext p;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hQ g hg h,h⟩⟩
  simpa [Finset.sum_boole] using congrArg (fun s:Finset P=>(s.card:ℝ)) he

/-- Real incidence double counting, selecting a high-degree subset
and an exact uniformly-sized shading on every retained point. No
regularity/rank condition is assumed about the original incidences. -/
theorem uniform_shading {P F:Type*}[DecidableEq P][DecidableEq F]
    (P0:Finset P)(T:Finset F)(Q:F→Finset P)(hP:P0.Nonempty)(hT:T.Nonempty)
    {a:ℝ}(ha:0<a)(ha1:a≤1)(hQ:∀g∈T,Q g⊆P0)
    (hLarge:∀g∈T,a*(P0.card:ℝ)≤(Q g).card):
    ∃P1⊆P0, (a/2)*(P0.card:ℝ)≤P1.card∧P1.Nonempty∧
      ∃M:ℕ,0<M∧(a/2)*(T.card:ℝ)≤M∧
        ∃S:P→Finset F,∀p∈P1,S p⊆T∧(S p).card=M∧∀g∈S p,p∈Q g:=by
  let P1:=P0.filter fun p=>(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ)
  let L:=P0.filter fun p=>¬(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ)
  have hSplit:∑p∈P0,(degree T Q p:ℝ)=(∑p∈P1,(degree T Q p:ℝ))+(∑p∈L,(degree T Q p:ℝ)):=
    (Finset.sum_filter_add_sum_filter_not P0 _ _).symm
  have hSum:a*(P0.card:ℝ)*(T.card:ℝ)≤∑p∈P0,(degree T Q p:ℝ):=by
    rw [double_count P0 T Q hQ]
    simpa [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using Finset.sum_le_sum hLarge
  have hHigh:∑p∈P1,(degree T Q p:ℝ)≤(P1.card:ℝ)*(T.card:ℝ):=by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun p (_:p∈P1)=>show (degree T Q p:ℝ)≤(T.card:ℝ) by exact_mod_cast degree_le T Q p)
  have hLow:∑p∈L,(degree T Q p:ℝ)≤(P0.card:ℝ)*((a/2)*(T.card:ℝ)):=by
    calc
      _≤∑p∈L,(a/2)*(T.card:ℝ):=Finset.sum_le_sum fun p hp=> (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _=(L.card:ℝ)*((a/2)*(T.card:ℝ)):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
  have hT0:0<(T.card:ℝ):=by exact_mod_cast hT.card_pos
  have hP0:0<(P0.card:ℝ):=by exact_mod_cast hP.card_pos
  have hCard:(a/2)*(P0.card:ℝ)≤P1.card:=by
    apply le_of_mul_le_mul_right _ hT0
    linarith [hSum,hHigh,hLow,hSplit]
  have hP1:P1.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (mul_pos (show 0<a/2 by linarith) hP0).trans_le hCard)
  let M:=⌈(a/2)*(T.card:ℝ)⌉₊
  have hM:(a/2)*(T.card:ℝ)≤M:=Nat.le_ceil _
  have hMP:0<M:=by exact_mod_cast (mul_pos (show 0<a/2 by linarith) hT0).trans_le hM
  have hChoose:∀p:P,∃S:Finset F,p∈P1→S⊆T∧S.card=M∧∀g∈S,p∈Q g:=by
    intro p
    by_cases hp:p∈P1
    · have hDeg:(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ):=(Finset.mem_filter.mp hp).2
      have hMd:M≤(T.filter fun g=>p∈Q g).card:=Nat.ceil_le.mpr hDeg
      obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq hMd
      exact ⟨S,fun _=>⟨hS.trans (Finset.filter_subset _ _),hSc,fun g hg=>(Finset.mem_filter.mp (hS hg)).2⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose S hS using hChoose
  exact ⟨P1,Finset.filter_subset _ _,hCard,hP1,M,hMP,hM,S,hS⟩
end
end R339.CSWZ
