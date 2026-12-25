import R411.ChanSamplingTail
import R411.ChanSwapCount
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma chanHitCount_card {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) :
    chanHitCount R x=((Finset.univ.filter (fun j=>x j∈R)).card:ℝ) := by
  unfold chanHitCount
  rw [Finset.sum_boole]

def chanMisses {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) : Prop :=
  ∀ j,x j∉R

def chanBadFirst {H : Type} [Fintype H] (N : ℕ) (A : Finset (Finset H)) :
    Finset (Fin N→H) := Finset.univ.filter (fun x=>∃ R∈A,chanMisses R x)

def chanBadPair {H : Type} [Fintype H] (N m : ℕ) (A : Finset (Finset H)) :
    Finset ((Fin N→H)×(Fin N→H)) :=
  Finset.univ.filter (fun p=>∃ R∈A,chanMisses R p.1∧m≤(Finset.univ.filter (fun j=>p.2 j∈R)).card)

lemma chanCardPairFiber {U V : Type} [Fintype U] [Fintype V] (P : U×V→Prop) :
    (Finset.univ.filter P).card=∑ u : U,(Finset.univ.filter (fun v : V=>P (u,v))).card := by
  calc
    _=(∑ p : U×V,if P p then (1:ℕ) else 0) := (Finset.sum_boole P _).symm
    _=∑ u : U,∑ v : V,if P (u,v) then (1:ℕ) else 0 := Fintype.sum_prod_type _
    _=_ := by simp [Finset.sum_boole]

/-- Lower estimate for paired bad samples: for every missed heavy
range at least half of the independent second samples have m hits. -/
theorem chanDoubleSample_lower {H : Type} [Fintype H] [Nonempty H] (N m : ℕ)
    (A : Finset (Finset H)) (r : ℝ) (hr : 0<r)
    (hHeavy : ∀ R∈A,(Fintype.card H:ℝ)/r≤R.card)
    (hN : 4*r≤N) (hm : (m:ℝ)≤(N:ℝ)/(4*r)) :
    (chanBadFirst N A).card*Fintype.card (Fin N→H)≤2*(chanBadPair N m A).card := by
  let f (x : Fin N→H) := (Finset.univ.filter (fun y : Fin N→H=>
       (∃ R∈A,chanMisses R x∧m≤(Finset.univ.filter (fun j=>y j∈R)).card))).card
  have hF (x : Fin N→H) (hx : x∈chanBadFirst N A) : Fintype.card (Fin N→H)≤2*f x := by
    obtain ⟨R,hR,hMiss⟩ := (Finset.mem_filter.mp hx).2
    let S := Finset.univ.filter (fun y : Fin N→H=>m≤(Finset.univ.filter (fun j=>y j∈R)).card)
    let T := Finset.univ.filter (fun y : Fin N→H=>¬m≤(Finset.univ.filter (fun j=>y j∈R)).card)
    have hSub : T⊆Finset.univ.filter (fun y : Fin N→H=>chanHitCount R y<(N:ℝ)/(4*r)) := by
      intro y hy
      have H := lt_of_not_ge (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [chanHitCount_card]
        exact (Nat.cast_lt.mpr H).trans_le hm⟩
    have hT := chanHeavyRange_half_samples N R r hr (hHeavy R hR) hN
    have hcard : T.card+S.card=Fintype.card (Fin N→H) := by
      unfold S T
      rw [add_comm,Finset.filter_card_add_filter_neg_card_eq_card,Finset.card_univ]
    have hHalf : Fintype.card (Fin N→H)≤2*S.card := by
      have hTC := Finset.card_le_card hSub
      have H' : (T.card:ℝ)≤(Fintype.card H:ℝ)^N/2 := (Nat.cast_le.mpr hTC).trans hT
      rw [← Nat.cast_pow,← Fintype.card_pi_const,← hcard,Nat.cast_add] at H'
      have HH : T.card≤S.card := by exact_mod_cast (show (T.card:ℝ)≤S.card by linarith)
      omega
    refine hHalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R,hR,hMiss,(Finset.mem_filter.mp hy).2⟩
  have hPair : (chanBadPair N m A).card=∑ x : Fin N→H,f x := by
    unfold chanBadPair f
    convert (chanCardPairFiber (U:=Fin N→H) (V:=Fin N→H) (fun p=>∃ R∈A,chanMisses R p.1∧m≤(Finset.univ.filter (fun j=>p.2 j∈R)).card)) using 1
    · apply congrArg Finset.card; ext p; simp
    · apply Finset.sum_congr rfl; intro x hx; apply congrArg Finset.card;ext y;simp
  rw [hPair,Finset.mul_sum]
  calc
    _=∑ x∈chanBadFirst N A,Fintype.card (Fin N→H) := by simp [nsmul_eq_mul]
    _≤∑ x∈chanBadFirst N A,2*f x := Finset.sum_le_sum hF
    _≤∑ x : Fin N→H,2*f x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Upper estimate using the exact swap involution and only the number
of distinct intersection patterns on a pool of 2N labels. -/
theorem chanDoubleSample_upper {H : Type} [Fintype H] (N m M : ℕ)
    (A : Finset (Finset H))
    (hPatterns : ∀ x y : Fin N→H,(A.image (chanPoolPattern x y)).card≤M) :
    (chanBadPair N m A).card*2^N≤(Fintype.card (Fin N→H))^2*M*2^(N-m) := by
  let U := ((Fin N→H)×(Fin N→H))
  let V := (Fin N→Bool)
  let E := chanSwapEquiv H N
  let S := (Finset.univ : Finset (U×V)).filter (fun p=>p.1∈chanBadPair N m A)
  let T := (Finset.univ : Finset (U×V)).filter (fun p=>(E p).1∈chanBadPair N m A)
  have hEq : T.card=S.card := by
    have H : T.image E=S := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
      · intro hp
        exact Finset.mem_image.mpr ⟨E.symm p,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by rw [E.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2⟩,E.apply_symm_apply p⟩
    rw [← H,Finset.card_image_of_injective _ E.injective]
  have hS : S.card=(chanBadPair N m A).card*2^N := by
    rw [show S=(chanBadPair N m A)×ˢ(Finset.univ : Finset V) by ext p; simp [S],
      Finset.card_product,Finset.card_univ]
    simp [V,Fintype.card_fun]
  let g (p : U) := (Finset.univ.filter (fun σ : V=>(E (p,σ)).1∈chanBadPair N m A)).card
  have hT : T.card=∑ p : U,g p := by
    unfold T g
    convert (chanCardPairFiber (U:=U) (V:=V) (fun p=>(E p).1∈chanBadPair N m A)) using 1
    · apply congrArg Finset.card;ext p;simp
    · apply Finset.sum_congr rfl;intro p hp;apply congrArg Finset.card;ext σ;simp
  have hg (p : U) : g p≤M*2^(N-m) := by
    let F := A.image (chanPoolPattern p.1 p.2)
    have hSub : Finset.univ.filter (fun σ : V=>(E (p,σ)).1∈chanBadPair N m A)⊆
        F.biUnion (fun P=>chanSwapGood P m) := by
      intro σ hσ
      obtain ⟨R,hR,hMiss,hCount⟩ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hσ).2)).2
      apply Finset.mem_biUnion.mpr
      refine ⟨chanPoolPattern p.1 p.2 R,Finset.mem_image_of_mem _ hR,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      constructor
      · intro j hj
        have H := hMiss j
        exact H ((Finset.mem_filter.mp hj).2)
      · have HE : Finset.univ.filter (fun j=>(j,!σ j)∈chanPoolPattern p.1 p.2 R)=
          Finset.univ.filter (fun j=>chanSwapSecond p.1 p.2 σ j∈R) := by
          ext j
          simp only [chanPoolPattern,Finset.mem_filter,Finset.mem_univ,true_and,chanSwapSecond]
          cases A : σ j <;> simp [A]
        rwa [HE]
    exact (Finset.card_le_card hSub).trans ((Finset.card_biUnion_le_card_mul F _ _ (fun P _=>chanSwapGood_count P m)).trans (Nat.mul_le_mul_right _ (hPatterns p.1 p.2)))
  rw [← hS,← hEq,hT]
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset U)) (fun p _=>hg p)
  refine H.trans_eq ?_
  simp [U,nsmul_eq_mul,Fintype.card_prod,pow_two,mul_assoc]


/-- Exact finite epsilon-net failure bound, combining both double
sampling inequalities. If 8M≤2^m, at least three quarters of all first
samples hit every heavy range. -/
theorem chanDoubleSample_net {H : Type} [Fintype H] [Nonempty H]
    (N m M : ℕ) (A : Finset (Finset H)) (r : ℝ) (hr : 0<r)
    (hHeavy : ∀ R∈A,(Fintype.card H:ℝ)/r≤R.card)
    (hN : 4*r≤N) (hm : (m:ℝ)≤(N:ℝ)/(4*r)) (hmN : m≤N)
    (hPatterns : ∀ x y : Fin N→H,(A.image (chanPoolPattern x y)).card≤M)
    (hGrowth : 8*M≤2^m) :
    4*(chanBadFirst N A).card≤Fintype.card (Fin N→H) := by
  let K := Fintype.card (Fin N→H)
  let B := (chanBadFirst N A).card
  have hK : 0<K := Fintype.card_pos
  have H1 := chanDoubleSample_lower N m A r hr hHeavy hN hm
  have H2 := chanDoubleSample_upper N m M A hPatterns
  have H3 : B*K*2^N≤2*(K^2*M*2^(N-m)) := by
    calc
      _≤(2*(chanBadPair N m A).card)*2^N := Nat.mul_le_mul_right _ H1
      _=2*((chanBadPair N m A).card*2^N) := by ring
      _≤_ := Nat.mul_le_mul_left _ H2
  have HB : B*K*2^m*2^(N-m)≤2*(K^2*M)*2^(N-m) := by
    rw [mul_assoc (B*K),← pow_add,Nat.add_sub_of_le hmN]
    convert H3 using 1 <;> ring
  have H4 := Nat.le_of_mul_le_mul_right HB (by positivity : 0<2^(N-m))
  have H5 : B*2^m*K≤(2*K*M)*K := by convert H4 using 1 <;> ring
  have H6 := Nat.le_of_mul_le_mul_right H5 hK
  have H7 : 4*B*2^m≤K*2^m := by
    calc
      _=4*(B*2^m) := by ring
      _≤4*(2*K*M) := Nat.mul_le_mul_left _ H6
      _=K*(8*M) := by ring
      _≤_ := Nat.mul_le_mul_left _ hGrowth
  exact Nat.le_of_mul_le_mul_right H7 (by positivity : 0<2^m)

end
end R411
