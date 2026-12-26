import Directional.ExampleProjective
namespace Directional
open Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def BoundedReal (S:Set ℝ):Prop:=∃ M:ℝ,∀ x∈S,|x| ≤ M
def sideSign (side:Bool):ℝ:=if side then 1 else -1
def oneSide (a:ℝ) (side:Bool):Set ℝ:={x|0<(x-a)*sideSign side}
def geoRadius (b:ℝ) (j:ℕ):ℝ:=b*(1/2:ℝ)^j
def geoPoint (a b:ℝ) (side:Bool) (j:ℕ):ℝ:=a+sideSign side*geoRadius b j
def geoGap (a b:ℝ) (side:Bool) (j:ℕ):Set ℝ:=
  {x|x∈oneSide a side ∧ geoRadius b (j+1)< |x-a| ∧ |x-a|<geoRadius b j}
def strictSide (a b:ℝ) (side:Bool):Set ℝ:={x|x∈oneSide a side ∧ |x-a|<b}

/-- Stronger, one-sided monotone, endpoint-avoiding version of the
source complete-gap convention, with exact lacunarity ratio 1/2. -/
def GapClass :ℕ→Set ℝ→Prop
  | 0,S=>S.Subsingleton
  | q+1,S=>∃ (a b:ℝ) (side:Bool),0<b ∧ S⊆strictSide a b side ∧
    (∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j) ∧
    ∀ j:ℕ,GapClass q (S∩geoGap a b side j)

def GapCover (q K:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,GapClass q (P i)) ∧ S⊆⋃ i,P i

lemma radius_pos {b:ℝ} (hb:0<b) (j:ℕ):0<geoRadius b j:=mul_pos hb (by positivity)
lemma radius_succ (b:ℝ) (j:ℕ):geoRadius b (j+1)=geoRadius b j/2:=by
  simp [geoRadius,pow_succ];ring
lemma radius_antitone {b:ℝ} (hb:0 ≤ b):Antitone (geoRadius b):=
  fun j k h=>mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hb
lemma radius_tendsto (b:ℝ):Tendsto (geoRadius b) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>b*(1/2:ℝ)^n) atTop (𝓝 (b*0)):=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  change Tendsto (fun n:ℕ=>b*(1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using H
lemma geoPoint_tendsto (a b:ℝ) (side:Bool):Tendsto (geoPoint a b side) atTop (𝓝 a):=by
  have H:Tendsto (fun j=>a+sideSign side*geoRadius b j) atTop (𝓝 (a+sideSign side*0)):=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (radius_tendsto b))
  simpa using H
lemma geoPoint_distance {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    |geoPoint a b side j-a|=geoRadius b j:=by
  unfold geoPoint
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (radius_pos hb j)]
  cases side <;> simp [sideSign]
lemma geoPoint_lacunary {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    |geoPoint a b side (j+1)-a|=(1/2:ℝ)*|geoPoint a b side j-a|:=by
  rw [geoPoint_distance hb,geoPoint_distance hb,radius_succ];ring

lemma geoGap_Ioo {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    geoGap a b side j=
      (if side then Ioo (geoPoint a b side (j+1)) (geoPoint a b side j)
      else Ioo (geoPoint a b side j) (geoPoint a b side (j+1))):=by
  ext x
  cases side
  · simp only [geoGap,oneSide,sideSign,geoPoint,Bool.false_eq_true,if_false,mem_setOf_eq,
      mem_Ioo,mul_neg_one,neg_one_mul]
    constructor
    · intro h
      have hx:x-a<0:=by linarith [h.1]
      rw [abs_of_neg hx] at h
      constructor <;> linarith [h.2.1,h.2.2]
    · intro h
      have hx:x-a<0:=by linarith [h.2,radius_pos hb (j+1)]
      rw [abs_of_neg hx]
      constructor
      · linarith
      · constructor <;> linarith [h.1,h.2]
  · simp only [geoGap,oneSide,sideSign,geoPoint,if_true,mem_setOf_eq,mem_Ioo,mul_one,one_mul]
    constructor
    · intro h
      rw [abs_of_pos h.1] at h
      constructor <;> linarith [h.2.1,h.2.2]
    · intro h
      have hx:0<x-a:=by linarith [h.1,radius_pos hb (j+1)]
      rw [abs_of_pos hx]
      exact ⟨hx,by linarith [h.1],by linarith [h.2]⟩

lemma geoGap_exists {a b x:ℝ} {side:Bool} (hb:0<b) (hx:x∈strictSide a b side)
    (hn:∀ j:ℕ,|x-a|≠geoRadius b j):
    ∃ j:ℕ,x∈geoGap a b side j:=by
  have hne:x≠a:=by
    intro h
    have H:=hx.1
    change 0<(x-a)*sideSign side at H
    rw [h,sub_self,zero_mul] at H
    exact lt_irrefl _ H
  have hr:0 < |x-a|:=abs_pos.mpr (sub_ne_zero.mpr hne)
  have hEx:∃ j:ℕ,geoRadius b j< |x-a|:=
    ((radius_tendsto b).eventually (eventually_lt_nhds hr)).exists
  let m:=Nat.find hEx
  have hm:geoRadius b m< |x-a|:=Nat.find_spec hEx
  have hm0:0 < m :=by
    by_contra! h
    have he:m=0:=by omega
    rw [he,geoRadius,pow_zero,mul_one] at hm
    exact (not_lt_of_ge hx.2.le) hm
  let j:=m-1
  have he:j+1=m:=by dsimp [j];omega
  have hj:j < m :=by dsimp [j];omega
  have hh:¬geoRadius b j< |x-a|:=Nat.find_min hEx hj
  exact ⟨j,hx.1,by rw [he];exact hm,lt_of_le_of_ne (le_of_not_gt hh) (hn j)⟩

lemma geoGap_disjoint {a b x:ℝ} {side:Bool} {j k:ℕ} (hb:0<b)
    (hj:x∈geoGap a b side j) (hk:x∈geoGap a b side k):j=k:=by
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h|h
  · have H:=radius_antitone hb.le (show j+1 ≤ k by omega)
    exact (not_lt_of_ge H) (hj.2.1.trans hk.2.2)
  · have H:=radius_antitone hb.le (show k+1 ≤ j by omega)
    exact (not_lt_of_ge H) (hk.2.1.trans hj.2.2)

lemma gapClass_mono {q:ℕ} {S T:Set ℝ} (h:GapClass q T) (hST:S⊆T):
    GapClass q S:=by
  induction q generalizing S T with
  |zero=>exact fun _ hx _ hy=>h (hST hx) (hST hy)
  |succ q ih=>
    obtain ⟨a,b,side,hb,hS,hn,hG⟩:=h
    exact ⟨a,b,side,hb,hST.trans hS,fun x hx=>hn x (hST hx),fun j=>ih (hG j) (inter_subset_inter hST subset_rfl)⟩
lemma gapClass_empty (q:ℕ):GapClass q (∅:Set ℝ):=by
  induction q with
  |zero=>exact subsingleton_empty
  |succ q ih=>exact ⟨0,1,true,by norm_num,empty_subset _,fun _ h=>False.elim h,fun j=>by simpa using ih⟩

lemma gapCover_mono {q K:ℕ} {S T:Set ℝ} (h:GapCover q K T) (hST:S⊆T):GapCover q K S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩
lemma gapCover_one {q:ℕ} {S:Set ℝ} (h:GapClass q S):GapCover q 1 S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩
lemma gapCover_union {q K L:ℕ} {S T:Set ℝ} (hS:GapCover q K S) (hT:GapCover q L T):GapCover q (K+L) (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j) (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

lemma gapCover_finiteUnion (q K M:ℕ) (F:Fin M→Set ℝ) (hF:∀ i,GapCover q K (F i)):
    GapCover q (M*K) (⋃ i,F i):=by
  induction M with
  |zero=>simp only [Nat.zero_mul,iUnion_of_empty];exact ⟨fun _=>∅,fun _=>gapClass_empty _,empty_subset _⟩
  |succ M ih=>
    rw [Nat.succ_mul,add_comm]
    have h:=gapCover_union (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ))
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he];exact h

lemma gapClass_singleton (q:ℕ) (x:ℝ):GapClass q ({x}:Set ℝ):=by
  induction q with
  |zero=>exact subsingleton_singleton
  |succ q ih=>
    refine ⟨x-1,3/2,true,by norm_num,?_,?_,fun j=>gapClass_mono ih inter_subset_left⟩
    · intro y hy
      have h:y=x:=hy
      subst y
      change (0<(x-(x-1))*1) ∧ |x-(x-1)|<3/2
      rw [show x-(x-1)=1 by ring]
      norm_num
    · intro y hy j
      have h:y=x:=hy
      subst y
      rw [show x-(x-1)=1 by ring,abs_one]
      cases j with
      |zero=>norm_num [geoRadius]
      |succ j=>
        have H:geoRadius (3/2) (j+1) ≤ geoRadius (3/2) 1:=
          radius_antitone (by norm_num) (by omega)
        norm_num [geoRadius] at H
        intro he;unfold geoRadius at he;linarith

lemma choose_radius_avoiding {S:Set ℝ} (hc:S.Countable) (hS:BoundedReal S) (a:ℝ):
    ∃ b:ℝ,0<b ∧ (∀ x∈S,|x-a|<b) ∧ ∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j:=by
  obtain ⟨M,hM⟩:=hS
  let bad:Set ℝ:=⋃ j:ℕ,(fun x=>|x-a| /(1/2:ℝ)^j) '' S
  have hbad:bad.Countable:=countable_iUnion (fun _=>hc.image _)
  let C:=max (M+|a|) 0
  have he:∃ b:ℝ,C<b ∧ b∉bad:=by
    by_contra! H
    let f:=fun x:ℝ=>C+Real.exp x
    have hfi:Function.Injective f:=fun x y h=>Real.exp_injective (by dsimp [f] at h;linarith)
    have hsub:f '' (univ:Set ℝ)⊆bad:=by
      rintro y ⟨x,hx,rfl⟩
      exact H _ (by dsimp [f];linarith [Real.exp_pos x])
    exact not_countable_univ (countable_of_injective_of_countable_image hfi.injOn (hbad.mono hsub))
  obtain ⟨b,hb,hnot⟩:=he
  refine ⟨b,(le_max_right _ _).trans_lt hb,?_,?_⟩
  · intro x hx
    exact ((abs_sub x a).trans (add_le_add_right (hM x hx) _)).trans_lt ((le_max_left _ _).trans_lt hb)
  · intro x hx j hj
    apply hnot
    refine mem_iUnion.mpr ⟨j,⟨x,hx,?_⟩⟩
    change |x-a|/(1/2:ℝ)^j=b
    rw [hj,geoRadius,mul_div_cancel_right₀ _ (by positivity)]

end
end Directional
