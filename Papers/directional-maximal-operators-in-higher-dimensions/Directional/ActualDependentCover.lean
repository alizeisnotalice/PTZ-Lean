import Directional.ActualRankReduction
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d k:ℕ}

def allPairSlices (h:Fin k→Form (EVec d))(S:Set (EVec d))(b:ℕ):Prop:=
  ∀ i j,i≠j→∀ l:ℤ,Complexity d b (ratioSlice (h i) (h j) l S)
def allNewAnnuli (h:Fin k→Form (EVec d))(g:Form (EVec d))(S:Set (EVec d))(b:ℕ):Prop:=
  ∀ i r,0<r → Complexity d b (ratioAnnulus (h i) g r S)

/-- A nonzero dependent new form completes the construction using only
boundedly many comparable-coefficient old bands and dominant-term new
annuli. The uniform bound does not depend on any coefficients or scales. -/
theorem actual_dependent_cover (h:Fin k→Form (EVec d))(g:Form (EVec d))
    (hk:0<k)(hg:g≠0)(hgdep:g∈Submodule.span ℝ (range h))
    (S:Set (EVec d))(hhn:∀ i u,u∈S→h i u≠0)
    (b c:ℕ)(hOld:allPairSlices h S b)(hNew:allNewAnnuli h g S c):
    Complexity d (max (b+(2*k+2)) c+k*k+2*k+1) S:=by
  classical
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hgdep
  have hEval:∀ u:EVec d,g u=∑ j:Fin k,a j*h j u:=by
    intro u
    have H:=LinearMap.congr_fun ha u
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using H.symm
  let M:ℝ:=2*(k:ℝ)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hMp:0<M:=by dsimp [M];positivity
  have hM2:M≤(2:ℝ)^(2*k):=by
    unfold M
    have H:=Nat.two_mul_sq_add_one_le_two_pow_two_mul k
    have H1:2*k≤2*k^2+1:=by nlinarith
    exact_mod_cast H1.trans H
  let O:Fin k×Fin k→Set (EVec d):=fun q=>
    if q.1≠q.2 ∧ a q.1≠0 ∧ a q.2≠0 then
      ratioInterval (h q.1) (h q.2) (|a q.1| /(M * |a q.2|)) M S else ∅
  let N:Fin k×Fin 2→Set (EVec d):=fun q=>
    if a q.1≠0 then ratioAnnulus (h q.1) g (if q.2=0 then |a q.1| /2 else |a q.1|) S else ∅
  let B:=max (b+(2*k+2)) c
  have hO:∀ q,Complexity d B (O q):=by
    intro q
    unfold O
    split_ifs with hq
    · have hr:0 < |a q.1| /(M * |a q.2|):=div_pos (abs_pos.mpr hq.2.1) (mul_pos hMp (abs_pos.mpr hq.2.2))
      exact complexity_mono_cost (complexity_ratioInterval (h q.1) (h q.2) S hr hM2 (hOld q.1 q.2 hq.1)) (le_max_left ..)
    · exact complexity_empty d B
  have hN:∀ q,Complexity d B (N q):=by
    intro q
    unfold N
    split_ifs with hq
    · have hr:0 < |a q.1| /2:=div_pos (abs_pos.mpr hq) (by norm_num)
      exact complexity_mono_cost (hNew q.1 _ hr) (le_max_right ..)
    · exact complexity_mono_cost (hNew q.1 _ (abs_pos.mpr hq)) (le_max_right ..)
    · exact complexity_empty d B
  have hcover:S⊆(⋃ q,O q)∪⋃ q,N q:=by
    intro u hu
    let A:Fin k→ℝ:=fun j=>a j*h j u
    let amax:ℝ:=Finset.univ.sup' ⟨⟨0,hk⟩,Finset.mem_univ _⟩ (fun j=>|A j|)
    obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (show (Finset.univ:Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,Finset.mem_univ _⟩) (fun j=>|A j|)
    have hi':amax=|A i| :=hi
    have hmax:∀ j,|A j| ≤amax:=fun j=>Finset.le_sup' (fun j=>|A j|) (Finset.mem_univ j)
    have hpos:0<amax:=by
      by_cases H:0<amax
      · exact H
      exfalso
      have h0:∀ j,A j=0:=fun j=>abs_eq_zero.mp (le_antisymm ((hmax j).trans (le_of_not_gt H)) (abs_nonneg _))
      have ha0:∀ j,a j=0:=fun j=>(mul_eq_zero.mp (h0 j)).resolve_right (hhn j u hu)
      apply hg
      rw [←ha];simp [ha0]
    have hi0:a i≠0:=by
      intro he
      rw [hi',show A i=0 by simp [A,he],abs_zero] at hpos
      exact lt_irrefl _ hpos
    by_cases hcomp:∃ j:Fin k,j≠i∧amax/M≤ |A j|
    · obtain ⟨j,hji,hj⟩:=hcomp
      have hj0:a j≠0:=by
        intro he;rw [show A j=0 by simp [A,he],abs_zero] at hj
        exact (not_lt_of_ge hj) (div_pos hpos hMp)
      have hjI:i≠j:=Ne.symm hji
      have hratio:|a i| /(M * |a j|)≤ |h j u/h i u| ∧ |h j u/h i u| ≤M*(|a i| /(M * |a j|)):=by
        rw [abs_div,div_le_div_iff₀ (mul_pos hMp (abs_pos.mpr hj0)) (abs_pos.mpr (hhn i u hu))]
        have H:|a i| *|h i u| ≤ |a j| *|h j u| *M:=by
          rw [div_le_iff₀ hMp,hi'] at hj
          simpa [A,abs_mul] using hj
        constructor
        · nlinarith
        · have H0:=hmax j
          rw [hi'] at H0
          simp only [A,abs_mul] at H0
          have he:M*(|a i| /(M * |a j|))=|a i| /|a j| :=by field_simp [hMp.ne',abs_ne_zero.mpr hj0] <;> ring
          rw [he,div_le_div_iff₀ (abs_pos.mpr (hhn i u hu)) (abs_pos.mpr hj0)]
          nlinarith
      apply Or.inl
      refine mem_iUnion.mpr ⟨(i,j),?_⟩
      have hq:i≠j∧a i≠0∧a j≠0:=⟨hjI,hi0,hj0⟩
      change u∈(if i≠j∧a i≠0∧a j≠0 then ratioInterval (h i) (h j) (|a i|/(M*|a j|)) M S else ∅)
      rw [if_pos hq]
      exact ⟨hu,hhn i u hu,hratio.1,hratio.2⟩
    · push_neg at hcomp
      let R:=∑ j∈Finset.univ.erase i,A j
      have hR:|R| ≤amax/2:=by
        calc
          _≤∑ j∈Finset.univ.erase i,|A j| :=Finset.abs_sum_le_sum_abs _ _
          _≤∑ _j∈Finset.univ.erase i,amax/M:=
            Finset.sum_le_sum (fun j hj=>(hcomp j (Finset.mem_erase.mp hj).1).le)
          _=((k-1:ℕ):ℝ)*(amax/M):=by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _≤amax/2:=by
            have hk1:((k-1:ℕ):ℝ)≤k:=by exact_mod_cast Nat.sub_le k 1
            have H:=mul_le_mul_of_nonneg_right hk1 (div_nonneg hpos.le hMp.le)
            exact H.trans_eq (by dsimp [M];field_simp [hkR.ne'] <;> ring)
      have hSum:g u=A i+R:=by
        rw [hEval]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hBounds:amax/2≤ |g u| ∧ |g u| ≤2*amax:=by
        have H1:=abs_add (A i) R
        rw [←hi'] at H1
        have H2:=abs_sub (A i+R) R
        rw [add_sub_cancel_right,←hi'] at H2
        rw [hSum]
        exact ⟨by linarith,by linarith⟩
      have hI:|a i| /2≤ |g u/h i u| ∧ |g u/h i u| ≤2 * |a i| :=by
        rw [abs_div]
        have hu0:0 < |h i u| :=abs_pos.mpr (hhn i u hu)
        constructor
        · apply (le_div_iff₀ hu0).mpr
          rw [hi',show |A i|=|a i| *|h i u| by simp [A,abs_mul]] at hBounds
          linarith [hBounds.1]
        · apply (div_le_iff₀ hu0).mpr
          rw [hi',show |A i|=|a i| *|h i u| by simp [A,abs_mul]] at hBounds
          nlinarith [hBounds.2]
      apply Or.inr
      by_cases hmid:|g u/h i u| ≤ |a i|
      · refine mem_iUnion.mpr ⟨(i,0),?_⟩
        change u∈(if a i≠0 then ratioAnnulus (h i) g (if (0:Fin 2)=0 then |a i|/2 else |a i|) S else ∅)
        rw [if_pos hi0,if_pos rfl]
        exact ⟨hu,hhn i u hu,hI.1,by linarith⟩
      · refine mem_iUnion.mpr ⟨(i,1),?_⟩
        change u∈(if a i≠0 then ratioAnnulus (h i) g (if (1:Fin 2)=0 then |a i|/2 else |a i|) S else ∅)
        rw [if_pos hi0,if_neg (show (1:Fin 2)≠0 by decide)]
        exact ⟨hu,hhn i u hu,(lt_of_not_ge hmid).le,hI.2⟩
  have hOU:Complexity d (B+k*k) (⋃ q,O q):=by
    have H:=complexity_finset_union (Finset.univ:Finset (Fin k×Fin k)) O (fun q _=>hO q)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Finset.mem_univ, iUnion_true] using H
  have hNU:Complexity d (B+k*2) (⋃ q,N q):=by
    have H:=complexity_finset_union (Finset.univ:Finset (Fin k×Fin 2)) N (fun q _=>hN q)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Finset.mem_univ, iUnion_true] using H
  apply complexity_hereditary _ hcover
  apply Complexity.union
  · exact complexity_mono_cost hOU (by omega)
  · exact complexity_mono_cost hNU (by omega)

end
end Directional
