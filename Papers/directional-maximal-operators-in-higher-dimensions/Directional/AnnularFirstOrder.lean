import Directional.ExampleAccumulation
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Literal dyadic distance annulus on the real line. -/
def annulus (a:ℝ) (j:ℤ):Set ℝ:={x|(2:ℝ)^j ≤ |x-a| ∧ |x-a|<(2:ℝ)^(j+1)}
def SimplePart (S:Set ℝ):Prop:=∃ a:ℝ,∀ j:ℤ,(S∩annulus a j).Subsingleton

def SimpleCover (K:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,SimplePart (P i)) ∧ S⊆⋃ i,P i
def SecondPart (K:ℕ) (S:Set ℝ):Prop:=
  ∃ a:ℝ,∀ j:ℤ,SimpleCover K (S∩annulus a j)
def SecondCover (K L:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,SecondPart L (P i)) ∧ S⊆⋃ i,P i

lemma annulus_upper {a x:ℝ} {j:ℤ} (hx:x∈annulus a j):|x-a|<2*(2:ℝ)^j:=by
  have H:=hx.2
  rwa [zpow_add_one₀ (by norm_num:(2:ℝ)≠0),mul_comm] at H

lemma simplePart_subsingleton {S:Set ℝ} (h:S.Subsingleton):SimplePart S:=
  ⟨0,fun _ _ hx _ hy=>h hx.1 hy.1⟩
lemma simplePart_mono {S T:Set ℝ} (h:SimplePart T) (hST:S⊆T):SimplePart S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j _ hx _ hy=>ha j ⟨hST hx.1,hx.2⟩ ⟨hST hy.1,hy.2⟩⟩

lemma simpleCover_mono {S T:Set ℝ} {K:ℕ} (h:SimpleCover K T) (hST:S⊆T):SimpleCover K S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩
lemma simpleCover_pad {S:Set ℝ} {K L:ℕ} (h:SimpleCover K S) (hKL:K ≤ L):SimpleCover L S:=by
  obtain ⟨P,hP,hS⟩:=h
  let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
  refine ⟨Q,fun i=>?_,?_⟩
  · unfold Q;split_ifs
    · exact hP _
    · exact simplePart_subsingleton Set.subsingleton_empty
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩

lemma simpleCover_one {S:Set ℝ} (h:SimplePart S):SimpleCover 1 S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩

lemma simpleCover_union {S T:Set ℝ} {K L:ℕ} (hS:SimpleCover K S) (hT:SimpleCover L T):
    SimpleCover (K+L) (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j)
    (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

lemma simplePart_second {S:Set ℝ} {K:ℕ} (hK:1 ≤ K) (h:SimplePart S):SecondPart K S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j=>simpleCover_pad (simpleCover_one (simplePart_subsingleton (ha j))) hK⟩

lemma secondPart_mono {S T:Set ℝ} {K:ℕ} (h:SecondPart K T) (hST:S⊆T):SecondPart K S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j=>simpleCover_mono (ha j) (inter_subset_inter hST subset_rfl)⟩

lemma secondCover_mono {S T:Set ℝ} {K L:ℕ} (h:SecondCover K L T) (hST:S⊆T):SecondCover K L S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩

lemma secondCover_one {S:Set ℝ} {L:ℕ} (h:SecondPart L S):SecondCover 1 L S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩
lemma secondCover_of_simple {S:Set ℝ} {K L:ℕ} (hL:1 ≤ L) (h:SimpleCover K S):SecondCover K L S:=by
  obtain ⟨P,hP,hS⟩:=h
  exact ⟨P,fun i=>simplePart_second hL (hP i),hS⟩

lemma secondCover_union {S T:Set ℝ} {K L M:ℕ} (hS:SecondCover K M S) (hT:SecondCover L M T):
    SecondCover (K+L) M (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j)
    (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

def separated {I:Type*} (T:I→ℝ):Prop:=
  ∀ i j,i≠j→1000000*T i ≤ T j ∨ 1000000*T j ≤ T i

lemma separated_subtype {I:Type*} {T:I→ℝ} (h:separated T) (U:Set I):
    separated (fun i:U=>T i.val):=
  fun i j hij=>h i.val j.val (fun he=>hij (Subtype.ext he))

/-- If each output distance is within fixed factors 1/2 and 5/2
of a common scale times geometrically spaced positive observations,
then every true dyadic annulus contains at most one output. -/
lemma simple_from_distances {I:Type*} (T f:I→ℝ) (a L:ℝ)
    (hL:0<L) (ht:∀ i,0<T i) (hs:separated T)
    (h:∀ i,(1/2)*L*T i ≤ |f i-a| ∧ |f i-a| ≤ (5/2)*L*T i):
    SimplePart (range f):=by
  refine ⟨a,fun j x hx y hy=>?_⟩
  obtain ⟨i,rfl⟩:=hx.1
  obtain ⟨k,rfl⟩:=hy.1
  by_contra! hne
  have hik:i≠k:=fun he=>hne (congrArg f he)
  rcases hs i k hik with hsep|hsep
  · have hi:=hx.2.1
    have hka:=annulus_upper hy.2
    have hi' := (h i).2
    have hk' := (h k).1
    have H:=mul_le_mul_of_nonneg_left hsep (show 0 ≤ (1/2)*L by positivity)
    nlinarith [mul_pos hL (ht i)]
  · have hk:=hy.2.1
    have hia:=annulus_upper hx.2
    have hi' := (h i).1
    have hk' := (h k).2
    have H:=mul_le_mul_of_nonneg_left hsep (show 0 ≤ (1/2)*L by positivity)
    nlinarith [mul_pos hL (ht k)]

lemma separated_inv {I:Type*} {T:I→ℝ} (hT:∀ i,0<T i) (hs:separated T):
    separated (fun i=>(T i)⁻¹):=by
  intro i j hij
  rcases hs i j hij with h|h
  · right
    change _ * (T _)⁻¹ ≤ (T _)⁻¹
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (hT j) (hT i)).mpr
    simpa using h
  · left
    change _ * (T _)⁻¹ ≤ (T _)⁻¹
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (hT i) (hT j)).mpr
    simpa using h

lemma abs_add_bounds {x y s:ℝ} (hs:0<s) (hx:|x|=s) (hy:|y| ≤ s/2):
    s/2 ≤ |x+y| ∧ |x+y| ≤ 3*s/2:=by
  have h1:=abs_add x y
  have h2:=abs_sub_abs_le_abs_sub x (-y)
  rw [abs_neg,sub_neg_eq_add] at h2
  constructor <;> linarith

lemma numerator_quarter_bounds {x y:ℝ} (hy:|y| ≤ |x|/4):
    3*|x|/4 ≤ |x+y| ∧ |x+y| ≤ 5*|x|/4:=by
  have h1:=abs_add x y
  have h2:=abs_sub_abs_le_abs_sub x (-y)
  rw [abs_neg,sub_neg_eq_add] at h2
  constructor <;> linarith

lemma first_order_region_I {A B c d t e:ℝ} (ht:0<t) (hc:c≠0)
    (hr:2*|d| *t ≤ |c|)
    (he:|e| *max |c| (|d| *t) ≤ |c*B-d*A| *t/4):
    let W:=c*B-d*A
    let u:=(A+B*t+e)/(c+d*t)
    (1/2)*(|W|/|c|^2)*t ≤ |u-A/c| ∧ |u-A/c| ≤ (5/2)*(|W|/|c|^2)*t:=by
  dsimp
  let W:=c*B-d*A
  have hc':0 < |c|:=abs_pos.mpr hc
  have hdt:|d*t| ≤ |c|/2:=by rw [abs_mul,abs_of_pos ht];linarith
  have hden:=abs_add_bounds hc' rfl hdt
  have hn:0 < |c+d*t|:=(half_pos hc').trans_le hden.1
  have hne:c+d*t≠0:=abs_pos.mp hn
  have hmain:|W*t/c|=|W| *t/|c|:=by simp [abs_div,abs_mul,abs_of_pos ht]
  have he':|e| ≤ |W*t/c|/4:=by
    rw [hmain,div_div]
    have H:|e| *|c| ≤ |W| *t/4:=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans he
    apply (le_div_iff₀ (by positivity:0 < |c| *4)).mpr
    nlinarith
  have hnum:=numerator_quarter_bounds he'
  have hformula:(A+B*t+e)/(c+d*t)-A/c=(W*t/c+e)/(c+d*t):=by
    dsimp [W];field_simp [hc,hne];ring
  rw [hformula,abs_div]
  rw [hmain] at hnum
  have hscale:0 ≤ |W| *t/|c|:=by positivity
  constructor
  · have H: (3*(|W| *t/|c|)/4)/(3*|c|/2) ≤ |W*t/c+e|/|c+d*t|:=
      div_le_div_of_nonneg_left (by positivity) hn hden.2 |>.trans
        (div_le_div_of_nonneg_right hnum.1 hn.le)
    have heq:(1/2)*(|W|/|c|^2)*t=(3*(|W| *t/|c|)/4)/(3*|c|/2):=by field_simp [hc'.ne'];ring_nf;rw [sq_abs]
    exact heq.le.trans H
  · have H:|W*t/c+e|/|c+d*t| ≤ (5*(|W| *t/|c|)/4)/(|c|/2):=
      (div_le_div_of_nonneg_right hnum.2 hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hc') hden.1)
    have heq:(5*(|W| *t/|c|)/4)/(|c|/2)=(5/2)*(|W|/|c|^2)*t:=by field_simp [hc'.ne'];ring_nf;rw [sq_abs]
    exact H.trans heq.le

end
end Directional
