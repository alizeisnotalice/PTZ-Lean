import R339.CSWZFiniteAffineLaw
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable {I J E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma FinProbability.mixture_lintegral (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hm:∑i∈T,p i=1)(f:E→ℝ≥0∞):
    (∫⁻ x,f x ∂(FinProbability.mixture T p P hp hm).law)=
      ∑i∈T,ENNReal.ofReal (p i)*(∫⁻x,f x ∂(P i).law):=by
  rw [FinProbability.mixture_law,lintegral_finset_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]

lemma productWeight_nonneg (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (hp:∀i∈T,0≤p i)(hq:∀j∈S,0≤q j):
    ∀z∈T×ˢS,0≤p z.1*q z.2:=fun z hz=>mul_nonneg (hp _ (Finset.mem_product.mp hz).1) (hq _ (Finset.mem_product.mp hz).2)

lemma productWeight_mass (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (hp:∑i∈T,p i=1)(hq:∑j∈S,q j=1):
    ∑z∈T×ˢS,p z.1*q z.2=1:=by
  rw [Finset.sum_product]
  simp_rw [←Finset.mul_sum,hq,mul_one]
  exact hp

theorem FinProbability.mixture_conv (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (P:I→FinProbability E)(Q:J→FinProbability E)
    (hp:∀i∈T,0≤p i)(hq:∀j∈S,0≤q j)(hm:∑i∈T,p i=1)(hn:∑j∈S,q j=1):
    (FinProbability.mixture T p P hp hm).law∗(FinProbability.mixture S q Q hq hn).law=
      (FinProbability.mixture (T×ˢS) (fun z=>p z.1*q z.2) (fun z=>(P z.1).conv (Q z.2))
        (productWeight_nonneg T S p q hp hq) (productWeight_mass T S p q hm hn)).law:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,FinProbability.mixture_lintegral,FinProbability.mixture_lintegral,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [FinProbability.mixture_lintegral,FinProbability.conv_law,Measure.lintegral_conv hf]
  unfold FinProbability.law
  simp_rw [lintegral_finiteLaw,id_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_mul (hp i hi)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ac_rfl

def choices (T:Finset I):ℕ→Finset (List I)
  | 0 =>{[]}
  | k+1 =>(T×ˢchoices T k).image (fun z=>z.1::z.2)

lemma choices_cons_injective:Function.Injective (fun z:I×List I=>z.1::z.2):=by
  intro x y h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

lemma mem_choices {T:Finset I}{k:ℕ}{l:List I}:l∈choices T k↔l.length=k ∧ ∀i∈l,i∈T:=by
  induction k generalizing l with
  |zero=>cases l <;> simp [choices]
  |succ k ih=>
    cases l with
    |nil=>simp [choices]
    |cons i l=>
      simp only [choices,Finset.mem_image,Finset.mem_product,List.length_cons,Nat.add_right_cancel_iff,List.mem_cons]
      constructor
      · rintro ⟨⟨a,L⟩,⟨ha,hL⟩,h⟩
        obtain ⟨rfl,rfl⟩:=List.cons.inj h
        exact ⟨(ih.mp hL).1,fun j hj=>hj.elim (fun h=>h.symm ▸ ha) ((ih.mp hL).2 j)⟩
      · rintro ⟨hk,hl⟩
        exact ⟨(i,l),⟨hl i (Or.inl rfl),ih.mpr ⟨hk,fun j hj=>hl j (Or.inr hj)⟩⟩,rfl⟩

def choiceWeight (p:I→ℝ)(l:List I):ℝ:=(l.map p).prod
lemma choiceWeight_nonneg {T:Finset I}(p:I→ℝ)(hp:∀i∈T,0≤p i){k:ℕ}:
    ∀l∈choices T k,0≤choiceWeight p l:=by
  intro l hl
  unfold choiceWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  exact hp i ((mem_choices.mp hl).2 i hi)

lemma choiceWeight_mass (T:Finset I)(p:I→ℝ)(hm:∑i∈T,p i=1)(k:ℕ):
    ∑l∈choices T k,choiceWeight p l=1:=by
  induction k with
  |zero=>simp [choices,choiceWeight]
  |succ k ih=>
    rw [choices,Finset.sum_image (fun _ _ _ _ h=>choices_cons_injective h),Finset.sum_product]
    change (∑i∈T,∑l∈choices T k,p i*choiceWeight p l)=1
    simp_rw [←Finset.mul_sum,ih,mul_one]
    exact hm

def choiceConv (P:I→FinProbability E)(l:List I):FinProbability E:=
  FinProbability.convolveList (l.map P)

theorem FinProbability.repeated_mixture_law (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hm:∑i∈T,p i=1)(k:ℕ):
    (FinProbability.convolveList (List.replicate k (FinProbability.mixture T p P hp hm))).law=
    (FinProbability.mixture (choices T k) (choiceWeight p) (choiceConv P)
      (choiceWeight_nonneg p hp) (choiceWeight_mass T p hm k)).law:=by
  induction k with
  |zero=>
    rw [FinProbability.mixture_law]
    simp [choices,choiceWeight,choiceConv,FinProbability.convolveList]
  |succ k ih=>
    rw [List.replicate_succ,FinProbability.convolveList,FinProbability.conv_law,ih,FinProbability.mixture_conv]
    rw [FinProbability.mixture_law,FinProbability.mixture_law,choices,
      Finset.sum_image (fun _ _ _ _ h=>choices_cons_injective h)]
    rfl

end
end R339.CSWZ
