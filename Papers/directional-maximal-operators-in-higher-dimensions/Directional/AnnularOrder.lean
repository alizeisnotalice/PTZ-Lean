import Directional.ExampleGlobalCover
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Uniform finite-cardinality bottom and bounded many centered pieces
at every level, precisely the annular order convention in the source. -/
def AnnOrder : ℕ→ℕ→Set ℝ→Prop
  | 0,K,S =>S.encard ≤ (K:ℕ∞)
  | q+1,K,S =>∃ (P:Fin K→Set ℝ) (a:Fin K→ℝ),
    S⊆⋃ i,P i ∧ ∀ (i:Fin K) (j:ℤ),AnnOrder q K (P i∩annulus (a i) j)

lemma annOrder_monoSet {q K:ℕ} {S T:Set ℝ} (h:AnnOrder q K T) (hST:S⊆T):
    AnnOrder q K S:=by
  cases q with
  |zero=>exact (encard_le_encard hST).trans h
  |succ q=>obtain ⟨P,a,hT,hP⟩:=h;exact ⟨P,a,hST.trans hT,hP⟩

lemma annOrder_empty (q K:ℕ):AnnOrder q K (∅:Set ℝ):=by
  induction q with
  |zero=>simp [AnnOrder]
  |succ q ih=>
    exact ⟨fun _=>∅,fun _=>0,empty_subset _,fun i j=>by simpa using ih⟩

lemma annOrder_monoBound (q:ℕ) {K L:ℕ} {S:Set ℝ} (hKL:K ≤ L) (h:AnnOrder q K S):
    AnnOrder q L S:=by
  induction q generalizing S with
  |zero=>exact h.trans (ENat.coe_le_coe.mpr hKL)
  |succ q ih=>
    obtain ⟨P,a,hP,ha⟩:=h
    let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
    let b:Fin L→ℝ:=fun i=>if hi:i.val<K then a ⟨i.val,hi⟩ else 0
    refine ⟨Q,b,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hP hx)
      exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩
    · intro i j
      by_cases hi:i.val<K
      · simp only [Q,b,hi,dif_pos]
        exact ih (ha _ _)
      · simpa [Q,b,hi] using annOrder_empty q L

lemma annOrder_union (q:ℕ) {K L:ℕ} {S T:Set ℝ} (hS:AnnOrder q K S) (hT:AnnOrder q L T):
    AnnOrder q (K+L) (S∪T):=by
  cases q with
  |zero=>
    change (S∪T).encard ≤ ((K+L:ℕ):ℕ∞)
    rw [ENat.coe_add]
    exact (encard_union_le S T).trans (add_le_add hS hT)
  |succ q=>
    obtain ⟨P,a,hSP,hP⟩:=hS
    obtain ⟨Q,b,hTQ,hQ⟩:=hT
    let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
    let c:Fin (K+L)→ℝ:=Fin.addCases a b
    refine ⟨R,c,?_,?_⟩
    · intro x hx
      rcases hx with hs|ht
      · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
        exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
        exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩
    · intro i
      refine Fin.addCases (fun r j=>?_) (fun r j=>?_) i
      · simpa [R,c] using annOrder_monoBound q (show K ≤ K+L by omega) (hP r j)
      · simpa [R,c] using annOrder_monoBound q (show L ≤ K+L by omega) (hQ r j)

lemma annOrder_finiteUnion (q K M:ℕ) (F:Fin M→Set ℝ) (hF:∀ i,AnnOrder q K (F i)):
    AnnOrder q (M*K) (⋃ i,F i):=by
  induction M with
  |zero=>simpa using annOrder_empty q 0
  |succ M ih=>
    rw [Nat.succ_mul,add_comm]
    have h:=annOrder_union q (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ))
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he]
    exact h

lemma annOrder_promote (q:ℕ) {K:ℕ} (hK:1 ≤ K) {S:Set ℝ} (h:AnnOrder q K S):AnnOrder (q+1) K S:=by
  let P:Fin K→Set ℝ:=fun _=>S
  exact ⟨P,fun _=>0,fun _ hx=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hx⟩,
    fun _ _=>annOrder_monoSet h inter_subset_left⟩

lemma annOrder_subsingleton (q:ℕ) {K:ℕ} (hK:1 ≤ K) {S:Set ℝ} (h:S.Subsingleton):AnnOrder q K S:=by
  induction q with
  |zero=>exact (encard_le_one_iff_subsingleton.mpr h).trans (ENat.coe_le_coe.mpr hK)
  |succ q ih=>exact annOrder_promote q hK ih

lemma simpleCover_annOrder {K L:ℕ} {S:Set ℝ} (hK:1 ≤ L) (hKL:K ≤ L) (h:SimpleCover K S):
    AnnOrder 1 L S:=by
  obtain ⟨P,hP,hS⟩:=simpleCover_pad h hKL
  choose a ha using hP
  exact ⟨P,a,hS,fun i j=>annOrder_subsingleton 0 hK (ha i j)⟩

lemma secondCover_annOrder {K M L:ℕ} {S:Set ℝ} (hL:1 ≤ L) (hKL:K ≤ L) (hML:M ≤ L)
    (h:SecondCover K M S):AnnOrder 2 L S:=by
  obtain ⟨P,hP,hS⟩:=h
  choose a ha using hP
  let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
  let b:Fin L→ℝ:=fun i=>if hi:i.val<K then a ⟨i.val,hi⟩ else 0
  refine ⟨Q,b,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩
  · intro i j
    by_cases hi:i.val<K
    · simp only [Q,b,hi,dif_pos]
      exact simpleCover_annOrder hL hML (ha _ _)
    · simpa [Q,b,hi] using annOrder_empty 1 L

lemma annulus_exists (a x:ℝ) (hne:x≠a):∃ j:ℤ,x∈annulus a j:=
  exists_mem_Ico_zpow (abs_pos.mpr (sub_ne_zero.mpr hne)) (show (1:ℝ)<2 by norm_num)

lemma annulus_unique {a x:ℝ} {j k:ℤ} (hj:x∈annulus a j) (hk:x∈annulus a k):j=k:=by
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have H:(2:ℝ)^(j+1) ≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) hj.2
  · have H:(2:ℝ)^(k+1) ≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hj.1)) hk.2

/-- Any positive radius interval [r,16r] lies in at most six old
dyadic annuli, independently of the radius or the center. -/
lemma annulus_band_six (a r:ℝ) (hr:0<r):
    ∃ j:Fin 6→ℤ,{x|r ≤ |x-a| ∧ |x-a| ≤ 16*r}⊆⋃ i,annulus a (j i):=by
  obtain ⟨j,hj⟩:=exists_mem_Ico_zpow hr (show (1:ℝ)<2 by norm_num)
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hx
  have hxne:x≠a:=by intro he;have H:=hx.1;rw [he,sub_self,abs_zero] at H;linarith
  obtain ⟨k,hk⟩:=annulus_exists a x hxne
  have hlow:j ≤ k:=by
    by_contra! h
    have H:(2:ℝ)^(k+1) ≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans (hj.1.trans hx.1))) hk.2
  have hu:r*16<(2:ℝ)^(j+5):=by
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)]
    norm_num
    have H:=mul_lt_mul_of_pos_right hj.2 (by norm_num:0<(16:ℝ))
    rw [zpow_add_one₀ (by norm_num:(2:ℝ)≠0)] at H
    linarith
  have hhigh:k ≤ j+5:=by
    by_contra! h
    have H:(2:ℝ)^(j+5) ≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) ((by linarith [hx.2]:|x-a| ≤ r*16).trans_lt hu)
  let i:Fin 6:=⟨Int.toNat (k-j),by omega⟩
  have he:j+(i.val:ℤ)=k:=by dsimp [i];omega
  exact mem_iUnion.mpr ⟨i,by change x∈annulus a (j+(i.val:ℤ));rw [he];exact hk⟩

lemma annOrder_countable (q K:ℕ) {S:Set ℝ} (h:AnnOrder q K S):S.Countable:=by
  induction q generalizing S with
  |zero=>exact (encard_le_coe_iff.mp h).1.countable
  |succ q ih=>
    obtain ⟨P,a,hS,hP⟩:=h
    apply (countable_iUnion (fun i=>?_)).mono hS
    have H: P i⊆{a i}∪⋃ j:ℤ,P i∩annulus (a i) j:=by
      intro x hx
      by_cases he:x=a i
      · exact Or.inl he
      · obtain ⟨j,hj⟩:=annulus_exists (a i) x he
        exact Or.inr (mem_iUnion.mpr ⟨j,hx,hj⟩)
    exact ((countable_singleton _).union (countable_iUnion (fun j=>ih (hP i j)))).mono H

end
end Directional
