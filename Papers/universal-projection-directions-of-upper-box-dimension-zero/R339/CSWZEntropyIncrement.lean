import R339.CSWZEntropyComponents
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma shannon_lower_small_atoms {I:Type*}(S:Finset I)(w:I→ℝ)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1)
    (a:ℝ)(ha:∀i∈S,w i≤Real.exp (-a)):
    a≤shannon S w:=by
  calc
    _=∑i∈S,a*w i:=by rw [←Finset.mul_sum,hS,mul_one]
    _≤_:=by
      unfold shannon
      apply Finset.sum_le_sum
      intro i hi
      by_cases h0:w i=0
      · simp [h0]
      have hp:0<w i:=lt_of_le_of_ne (hw i hi) (Ne.symm h0)
      have hLog:Real.log (w i)≤-a:=by
        rw [←Real.log_exp (-a)]
        exact Real.log_le_log hp (ha i hi)
      rw [Real.negMulLog_eq_neg]
      dsimp
      nlinarith [mul_le_mul_of_nonneg_right hLog hp.le]

/-- A genuine entropy increment paid by the mass of the coarse
cells in which every fine atom is at most e^(-a) times its coarse
mass. This is the Gaussian block entropy receiver. -/
theorem shannon_increment_good_cells {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀i∈S,0≤w i)(G:Finset J)(hG:G⊆S.image f){a:ℝ}(ha:0≤a)
    (hSmall:∀j∈G,∀i∈S,f i=j→w i≤Real.exp (-a)*pushWeight S w f j):
    a*(∑j∈G,pushWeight S w f j)≤shannon S w-shannon (S.image f) (pushWeight S w f):=by
  rw [shannon_chain S w f hw,add_sub_cancel_left]
  rw [Finset.mul_sum]
  calc
    _≤∑j∈G,pushWeight S w f j*shannon (S.filter fun i=>f i=j) (fun i=>w i/pushWeight S w f j):=by
      apply Finset.sum_le_sum
      intro j hj
      have hc:0≤pushWeight S w f j:=pushWeight_nonneg S w f hw j
      by_cases h0:pushWeight S w f j=0
      · simp [h0]
      have hc':0<pushWeight S w f j:=lt_of_le_of_ne hc (Ne.symm h0)
      rw [mul_comm a]
      apply mul_le_mul_of_nonneg_left _ hc
      refine shannon_lower_small_atoms _ _ (fun i hi=>div_nonneg (hw i (Finset.mem_filter.mp hi).1) hc) ?_ a ?_
      · rw [←Finset.sum_div];change pushWeight S w f j/pushWeight S w f j=1;exact div_self h0
      · intro i hi
        exact (div_le_iff₀ hc').mpr (hSmall j hj i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hG fun j _ _=>shannon_conditional_nonneg S w f hw j

/-- Uniform continuity of finite Shannon entropy with a prescribed
cardinality bound; applies to actual probability weights of any
finite measurable partition. Handles zero atoms without log issues. -/
theorem shannon_uniform_closeness (N:ℕ){ε:ℝ}(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀{I:Type*}(S:Finset I)(hN:S.card≤N)(w v:I→ℝ),
      (∀i∈S,w i∈Icc (0:ℝ) 1)→(∀i∈S,v i∈Icc (0:ℝ) 1)→
      (∀i∈S,|w i-v i|<δ)→|shannon S w-shannon S v|<ε:=by
  have hδ0:0<ε/((N:ℝ)+1):=by positivity
  obtain ⟨δ,hδ,hδprop⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn) _ hδ0
  refine ⟨δ,hδ,?_⟩
  intro I S hN w v hw hv hClose
  unfold shannon
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑i∈S,|Real.negMulLog (w i)-Real.negMulLog (v i)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑_i∈S,ε/((N:ℝ)+1):=Finset.sum_le_sum fun i hi=>by
      have H:=hδprop (w i) (hw i hi) (v i) (hv i hi) (by simpa [Real.dist_eq] using hClose i hi)
      exact (by simpa [Real.dist_eq] using H : |Real.negMulLog (w i)-Real.negMulLog (v i)|<ε/((N:ℝ)+1)).le
    _=((S.card:ℝ))* (ε/((N:ℝ)+1)):=by simp
    _≤(N:ℝ)*(ε/((N:ℝ)+1)):=mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ0.le
    _<ε:=by rw [←mul_div_assoc];apply (div_lt_iff₀ (show 0<(N:ℝ)+1 by positivity)).mpr;nlinarith

lemma shannon_conditional_upper {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀i∈S,0≤w i)
    (j:J){K:ℕ}(hK:0<K)(hCard:(S.filter fun i=>f i=j).card≤K):
    pushWeight S w f j*shannon (S.filter fun i=>f i=j) (fun i=>w i/pushWeight S w f j)≤
      pushWeight S w f j*Real.log K:=by
  let c:=pushWeight S w f j
  have hc:0≤c:=pushWeight_nonneg S w f hw _
  by_cases h0:c=0
  · simp [←show c=pushWeight S w f j from rfl,h0]
  have hc':0<c:=lt_of_le_of_ne hc (Ne.symm h0)
  have hN:(S.filter fun i=>f i=j).Nonempty:=by
    by_contra hn
    have he: S.filter (fun i=>f i=j)=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    exact h0 (by unfold c pushWeight;rw [he,Finset.sum_empty])
  apply mul_le_mul_of_nonneg_left _ hc
  refine (shannon_support_bound _ hN _ (fun i hi=>div_nonneg (hw i (Finset.mem_filter.mp hi).1) hc) ?_).trans ?_
  · rw [←Finset.sum_div];change c/c=1;exact div_self h0
  · exact Real.log_le_log (by exact_mod_cast hN.card_pos) (by exact_mod_cast hCard)

/-- Finite Shannon entropy of a joint partition exceeds a coarse
partition by at most log K when every coarse atom has at most K
occupied joint subatoms. This is used for rotated/translated
grid comparison. -/
theorem shannon_bounded_refinement {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1){K:ℕ}(hK:0<K)
    (hCard:∀j∈S.image f,(S.filter fun i=>f i=j).card≤K):
    shannon S w-shannon (S.image f) (pushWeight S w f)≤Real.log K:=by
  rw [shannon_chain S w f hw,add_sub_cancel_left]
  calc
    _≤∑j∈S.image f,pushWeight S w f j*Real.log K:=Finset.sum_le_sum fun j hj=>shannon_conditional_upper S w f hw j hK (hCard j hj)
    _=_:=by rw [←Finset.sum_mul,pushWeight_sum,hS,one_mul]
end
end R339.CSWZ
