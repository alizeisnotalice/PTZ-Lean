import R339.CSWZBranchRounding
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma rounded_cell_width {n:ℕ}{τ:ℝ}(hn:0 < n)(hτ:0 < τ)(hSmall:2/(n:ℝ) ≤ τ/2)
    {p:ℝ×ℝ}(hp:0 ≤ p.1)(hW:τ ≤ p.2-p.1):
    τ/2 ≤ (branchRounded n p).2-(branchRounded n p).1∧
    p.2-p.1 ≤ 2*((branchRounded n p).2-(branchRounded n p).1):=by
  have hp':p.1 ≤ p.2:=by linarith
  obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn hp hp'
  have H: (branchRounded n p).2-(branchRounded n p).1 ≥ p.2-p.1-2/(n:ℝ):=by
    rw [show (2:ℝ)/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
    linarith only [hA,hB]
  exact ⟨by linarith only [H,hW,hSmall],by linarith only [H,hW,hSmall]⟩

lemma rounded_cell_interior_subset {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:0 ≤ p.1)(hp':p.1 ≤ p.2):
    Ioo (branchRounded n p).1 (branchRounded n p).2⊆Ioo p.1 p.2:=by
  obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn hp hp'
  exact fun x hx=>⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

lemma rounded_pairwise {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchRounded n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro a ha b hb hab
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  have hpq:p≠q:=fun H=>hab (congrArg (branchRounded n) H)
  exact (hD hp hq hpq).mono (rounded_cell_interior_subset hn (hB p hp).1 (hB p hp).2.1.le)
    (rounded_cell_interior_subset hn (hB q hq).1 (hB q hq).2.1.le)

lemma rounded_injective {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hW:∀p∈L,(branchRounded n p).1 < (branchRounded n p).2):
    Set.InjOn (branchRounded n) (L:Set (ℝ×ℝ)):=by
  intro p hp q hq hE
  by_contra! H
  let x:ℝ:=((branchRounded n p).1+(branchRounded n p).2)/2
  have hx:Ioo (branchRounded n p).1 (branchRounded n p).2 x:=by
    exact ⟨by unfold x;linarith only [hW p hp],by unfold x;linarith only [hW p hp]⟩
  have hx1:x∈Ioo p.1 p.2:=rounded_cell_interior_subset hn (hB p hp).1 (hB p hp).2.1.le hx
  have hx2:x∈Ioo q.1 q.2:=rounded_cell_interior_subset hn (hB q hq).1 (hB q hq).2.1.le (hE▸hx)
  exact Set.disjoint_left.mp (hD hp hq H) hx1 hx2

lemma rounded_grid_repr {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:p.2 ≤ 1)
    (hW:(branchRounded n p).1 < (branchRounded n p).2):
    ∃a b:ℕ,a < b∧b ≤ n∧branchRounded n p=((a:ℝ)/(n:ℝ),(b:ℝ)/(n:ℝ)):=by
  let a:=⌈(n:ℝ)*p.1⌉₊
  let b:=⌊(n:ℝ)*p.2⌋₊
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have hAB:(a:ℝ) < (b:ℝ):=(div_lt_div_iff_of_pos_right hnR).mp hW
  refine ⟨a,b,by exact_mod_cast hAB,?_,rfl⟩
  exact Nat.floor_le_of_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hnR.le)

lemma rounded_length_sum {n:ℕ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hInj:Set.InjOn (branchRounded n) (L:Set (ℝ×ℝ))):
    (∑p∈L,(p.2-p.1))-(L.card:ℝ)*2/(n:ℝ) ≤
        ∑p∈L.image (branchRounded n),(p.2-p.1):=by
  rw [Finset.sum_image hInj]
  have H:∀p∈L,p.2-p.1-2/(n:ℝ) ≤ (branchRounded n p).2-(branchRounded n p).1:=by
    intro p hp
    obtain ⟨ha,hA,hB',hb⟩:=branchRounded_bounds hn (hB p hp).1 (hB p hp).2.1.le
    rw [show (2:ℝ)/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
    linarith only [hA,hB']
  calc
    _=∑p∈L,(p.2-p.1-2/(n:ℝ)):=by rw [Finset.sum_sub_distrib];simp [nsmul_eq_mul];ring
    _≤_:=Finset.sum_le_sum H

/-- Uniform dyadic-branching decomposition on the actual integer
grid after scaling to [0,1]. The total uncovered length and the
relative error remain controlled with no finite-size assumption
hidden in the proof. -/
theorem actual_branch_decomposition_grid (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x)→
        ∃L:Finset (ℝ×ℝ),branchDecomposition f s eps L∧
          (∀p∈L,τ ≤ p.2-p.1)∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ)/(n:ℝ),(b:ℝ)/(n:ℝ)))∧
          1-e0/(t-s)-3*ω ≤ (∑p∈L,(p.2-p.1)):=by
  obtain ⟨τ,hτ,hDec⟩:=actual_branch_decomposition_uniform D hst (show 0 < eps/8 by positivity) hω
  obtain ⟨J,hJ⟩:=exists_nat_gt (max 1 (max (4/τ) (max (32*((D:ℝ)+|s|+1)/(eps*τ)) (2/(ω*τ)))))
  refine ⟨τ/2,by positivity,J,?_⟩
  intro n hn
  have hJn:(1:ℝ) < n:=(le_max_left _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))
  have hn0:0 < n:=by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn0
  have h1:4/τ < (n:ℝ):=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn)))
  have hSmall:2/(n:ℝ) ≤ τ/2:=by
    apply (div_le_iff₀ hnR).mpr
    have H:4<(n:ℝ)*τ:=(div_lt_iff₀ hτ).mp h1
    nlinarith only [H]
  have h2:32*((D:ℝ)+|s|+1)/(eps*τ) < (n:ℝ):=(le_max_left _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))))
  have hBudget:2*((D:ℝ)+|s|)/(n:ℝ) ≤ (eps/8)*(τ/2):=by
    have H:= (div_lt_iff₀ (mul_pos he hτ)).mp h2
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [H]
  have h3:2/(ω*τ) < (n:ℝ):=(le_max_right _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hJ.trans_le (by exact_mod_cast hn))))
  have hLoss:2/(n:ℝ) ≤ ω*τ:=by
    exact (div_le_iff₀ hnR).mpr (by nlinarith only [(div_lt_iff₀ (mul_pos hω hτ)).mp h3])
  refine ⟨hn0,?_⟩
  intro f hf hf0 hLow
  obtain ⟨L,hL,hW,hLen⟩:=hDec f hf hf0 hLow
  let Z:=L.image (branchRounded n)
  have hR:∀p∈L,τ/2 ≤ (branchRounded n p).2-(branchRounded n p).1∧p.2-p.1 ≤ 2*((branchRounded n p).2-(branchRounded n p).1):=
    fun p hp=>rounded_cell_width hn0 hτ hSmall (hL.1 p hp).1 (hW p hp)
  have hRPos:∀p∈L,(branchRounded n p).1 < (branchRounded n p).2:=fun p hp=>by linarith only [(hR p hp).1,hτ]
  have hZD:=rounded_pairwise hn0 L hL.1 hL.2.1
  refine ⟨Z,⟨?_,hZD,?_⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn0 (hL.1 q hq).1 (hL.1 q hq).2.1.le
    exact ⟨(hL.1 q hq).1.trans ha,hRPos q hq,hb.trans (hL.1 q hq).2.2⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨ha,hA,hB,hb⟩:=branchRounded_bounds hn0 (hL.1 q hq).1 (hL.1 q hq).2.1.le
    rcases hL.2.2 q hq with hLin|hSup
    · have H:=branchLinear_restrict (show 0 ≤ eps/8 by positivity) (hL.1 q hq).2.1 ha (hRPos q hq) hb (hR q hq).2 hLin
      exact Or.inl (by convert H using 2 <;> ring)
    · have hBudget':2*((D:ℝ)+|s|)*(1/(n:ℝ)) ≤ (eps/8)*(τ/2):=by convert hBudget using 1 <;> ring
      have hE:2*((D:ℝ)+|s|)*(1/(n:ℝ)) ≤ (eps/8)*((branchRounded n q).2-(branchRounded n q).1):=
        hBudget'.trans (mul_le_mul_of_nonneg_left (hR q hq).1 (by positivity))
      have H:=branchSuperlinear_restrict hf (show 0 ≤ eps/8 by positivity) (show 0 ≤ 1/(n:ℝ) by positivity)
        ha (hRPos q hq) hb (hR q hq).2 (by linarith only [hA]) (by linarith only [hB]) hE hSup
      exact Or.inr (by convert H using 2 <;> ring)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact (hR q hq).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact rounded_grid_repr hn0 (hL.1 q hq).2.2 (hRPos q hq)
  · have hInj:=rounded_injective hn0 L hL.1 hL.2.1 hRPos
    have hSum:=rounded_length_sum hn0 L hL.1 hInj
    have hCard:(L.card:ℝ)*τ ≤ 1:=by
      have H: (L.card:ℝ)*τ ≤ ∑p∈L,(p.2-p.1):=by simpa [nsmul_eq_mul] using Finset.sum_le_sum hW
      exact H.trans (finite_interval_sum_le_one L hL.1 hL.2.1)
    have hLoss':(L.card:ℝ)*2/(n:ℝ) ≤ ω:=by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCard hω.le])
    linarith only [hSum,hLen,hLoss']

end
end R339.CSWZ
