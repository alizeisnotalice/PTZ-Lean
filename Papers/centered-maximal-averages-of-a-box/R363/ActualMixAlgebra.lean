import R363.ActualMixRates
import R363.ActualExpInsertion
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma otherWeight_insert {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)) (i:Fin d):
    otherWeight p (insert i J) i=otherWeight p J i:=by
  unfold otherWeight
  apply prod_congr rfl
  intro j hj
  have h:=ne_of_mem_erase hj
  simp [mixFactor,h]

lemma piWeight_insert_factor {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)) (i:Fin d):
    piWeight p (insert i J)=p i*otherWeight p J i:=by
  rw [piWeight_eq_prod,←prod_erase_mul _ _ (mem_univ i)]
  change otherWeight p (insert i J) i * mixFactor p (insert i J) i = _
  rw [otherWeight_insert]
  simp [mixFactor,mul_comm]

lemma piWeight_present_factor {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)) (i:Fin d) (hi:i∈J):
    piWeight p J=p i*otherWeight p J i:=by
  have h:=piWeight_insert_factor p J i
  rw [Finset.insert_eq_of_mem hi] at h
  exact h

/-- Pair subsets missing the selected coordinate with subsets having it. -/
lemma subset_insert_sum {d:ℕ} (i:Fin d) (F:Finset (Fin d)→ℝ):
    (∑ J ∈ (univ:Finset (Finset (Fin d))).filter (fun J=>i∉J),F (insert i J))=
    ∑ J ∈ (univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),F J:=by
  classical
  apply sum_bij (fun J _=>insert i J)
  · intro J hJ;exact mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩
  · intro J hJ K hK h
    have h1:(insert i J).erase i=J:=erase_insert (mem_filter.mp hJ).2
    have h2:(insert i K).erase i=K:=erase_insert (mem_filter.mp hK).2
    rw [←h1,←h2,h]
  · intro K hK
    refine ⟨K.erase i,mem_filter.mpr ⟨mem_univ _,not_mem_erase _ _⟩,?_⟩
    exact insert_erase (mem_filter.mp hK).2
  · intro J _;rfl

lemma mixture_derivative_pair {d:ℕ} (p:Fin d→ℝ) (i:Fin d)
    (H:Finset (Fin d)→ℝ):
    (∑ J:Finset (Fin d),(if i∈J then (1:ℝ) else -1)*otherWeight p J i*H J)=
      ∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∉J),
        otherWeight p J i*(H (insert i J)-H J):=by
  classical
  rw [←Finset.sum_filter_add_sum_filter_not (s:=univ) (p:=fun J:Finset (Fin d)=>i∈J)]
  have hPos:(∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),
      (if i∈J then (1:ℝ) else -1)*otherWeight p J i*H J)=
      ∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),otherWeight p J i*H J:=by
    apply sum_congr rfl;intro J hJ;simp [(mem_filter.mp hJ).2]
  have hNeg:(∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∉J),
      (if i∈J then (1:ℝ) else -1)*otherWeight p J i*H J)=
      -(∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∉J),otherWeight p J i*H J):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro J hJ;simp [(mem_filter.mp hJ).2]
  rw [hPos,hNeg,←subset_insert_sum i (fun J=>otherWeight p J i*H J),←sub_eq_add_neg,←sum_sub_distrib]
  apply sum_congr rfl;intro J _;rw [otherWeight_insert];ring

lemma mixture_derivative_exp {d:ℕ} (C:ActualBoxChain d) (l:ℝ) {g:ℝ→ℝ} (hg:Continuous g)
    (hc:HasCompactSupport g) (u:ℝ):
    (∑ J:Finset (Fin d),(∑ i:Fin d,(if i∈J then pRate C i l else -pRate C i l)*otherWeight (mixP C l) J i)*
      expExpectation J (testPrimitive g) u)=
      (1/2:ℝ)*∑ i:Fin d,sigma C.toChain i l*logRate C i l*
       (∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),piWeight (mixP C l) J*expExpectation J g u):=by
  classical
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  have hF:(∑ J:Finset (Fin d),(if i∈J then pRate C i l else -pRate C i l)*otherWeight (mixP C l) J i*
      expExpectation J (testPrimitive g) u)=
      pRate C i l*(∑ J:Finset (Fin d),(if i∈J then (1:ℝ) else -1)*otherWeight (mixP C l) J i*
        expExpectation J (testPrimitive g) u):=by
    rw [mul_sum]
    apply sum_congr rfl;intro J _;split_ifs <;> ring
  rw [hF,mixture_derivative_pair,←subset_insert_sum i (fun J=>piWeight (mixP C l) J*expExpectation J g u)]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro J hJ
  rw [expExpectation_insert i J (mem_filter.mp hJ).2 hg hc,piWeight_insert_factor,pRate]
  unfold mixP
  ring

end
end R363
