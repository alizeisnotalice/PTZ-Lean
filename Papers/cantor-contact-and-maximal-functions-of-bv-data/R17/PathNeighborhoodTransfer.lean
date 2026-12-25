import R17.GridMarkovLaw
import R17.TerminalSuffixOccupation
import R17.GridErrorPackets

namespace R17
open Finset Real Metric
open scoped BigOperators Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma euclidean_norm_le_coord_sum (v:X d):‖v‖≤∑i:Fin d,|v i|:=by
  have he:(∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v:=by
    ext j
    change EuclideanSpace.proj j (∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · simp
    · intro i hi hne;simp [Ne.symm hne]
    · simp
  conv_lhs=>rw [←he]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_smul,EuclideanSpace.norm_single,Real.norm_eq_abs]

lemma halvingScale_ratio (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤j):
    s j/s l=(1/2:ℝ)^(j-l):=by
  induction j,hl using Nat.le_induction with
  | base=>simp [(hs l).ne']
  | succ j hj ih=>
    rw [hhalf,show s j/2/s l=(s j/s l)/2 by ring,ih,show j+1-l=j-l+1 by omega,pow_succ]
    ring

lemma halvingScale_mono (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤j):s j≤s l:=by
  induction j,hl using Nat.le_induction with
  | base=>exact le_rfl
  | succ j hj ih=>rw [hhalf];linarith [hs j]

lemma path_endpoint_distance {N:ℕ} (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k):
    ‖x-gridCenter (s N) (p (Fin.last N)).1‖≤25*(d:ℝ)*s k:=by
  refine (euclidean_norm_le_coord_sum _).trans ?_
  have H:∀i:Fin d,|(x-gridCenter (s N) (p (Fin.last N)).1) i|≤25*s k:=by
    intro i
    change |x i-gridCenter (s N) (p (Fin.last N)).1 i|≤_
    have H1:=refinementPath_center_drop s hs hhalf N p hp k hk i
    exact (abs_sub_le _ (gridCenter (s k) (p ⟨k,by omega⟩).1 i) _).trans
      ((add_le_add (hx i) H1).trans (by linarith [hs N]))
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

lemma path_active_neighborhood {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤k) (hk:k≤N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (z:LatticeIndex d M) (hz:tensorHat (s l) z.1 x≠0∨
      tensorHat (s l) z.1 (gridCenter (s N) (p (Fin.last N)).1)≠0):
    z∈gridNeighborhood 80 (p ⟨l,by omega⟩):=by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have H:∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
    rcases hz with hz|hz
    · exact refinementPath_active_near s hs hhalf p hp hl hk x z hx hz
    · apply refinementPath_active_near s hs hhalf p hp (hl.trans hk) le_rfl _ z _ hz
      intro i
      have H:|gridCenter (s N) (p (Fin.last N)).1 i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [Fin.last]
      rw [H]
      exact mul_nonneg (by norm_num) (hs N).le
  intro i
  have H1: |z.1 i-(p ⟨l,by omega⟩).1 i|≤(51:ℤ):=by exact_mod_cast H i
  change |(p ⟨l,by omega⟩).1 i-z.1 i|≤(80:ℤ)
  rw [abs_sub_comm]
  exact H1.trans (by norm_num)

/-- Quantitative path-endpoint to an actual receiver at any earlier
level. All spatial directions, row weights, defects, and derivative
costs refer to the real grid and the source clipped Markov process.
Only the explicit padded-interior and differentiability hypotheses
remain geometric/local assumptions here. -/
theorem pathNeighborhood_cost {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤u i)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hxin:∀l≤k,∀i,|x i|<s l*(M:ℝ))
    (hyin:∀l≤k,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s l*(M:ℝ))
    (hdiff:∀l≤k,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x)
    {j:ℕ} (hj:j≤k):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
    let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
    let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤
      (C+rowCap d*C)*pastDecay (fun l=>∑i,marginals Q u l i*c l i) (j+1):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
  let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let V:=fun l i=>if l≤k then gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i else 0
  have hC:0≤C:=by unfold C;exact mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hB:0≤rowCap d:=by unfold rowCap;positivity
  have hV:∀l i,0≤V l i∧V l i≤rowCap d:=by
    intro l i
    unfold V
    split_ifs with hl
    · exact ⟨gridMixedCost_nonneg (hs l) z₀ lab _ _ l x i,
        gridMixedCost_cap (hs l) hτ z₀ lab _ _ l (hxin l hl) (hdiff l hl) i⟩
    · exact ⟨le_rfl,hB⟩
  have hc:∀l i,0≤c l i:=fun l i=>add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _)
    (spatialDefect_nonneg _ _ _)
  have Hcompare:∀l≤k,∀i,
      gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i≤rowCompareConstant d τ*c l i∧
      rowL1 (P l i) (Q l i)≤rowCompareConstant d τ*(‖x-y‖/s l)*c l i:=by
    intro l hl i
    have H:=gridMixedRow_compare (hs l) hτ z₀ (p ⟨l,by omega⟩) lab (a l) (θ l) (ν l) l
      (hxin l hl) (hyin l hl) (path_active_neighborhood s hs hhalf p hp hl hk x hx) (hdiff l hl) i
    have hm:min l N=l:=min_eq_left (hl.trans hk)
    unfold c
    -- cast-proof irrelevance yields the literal same prefix label.
    have he:(p ⟨min l N,by omega⟩)=p ⟨l,by omega⟩:=by congr 1;apply Fin.ext;exact hm
    rw [he]
    exact H
  have hrow:∀i,V j i≤C*c j i:=by
    intro i
    unfold V
    rw [if_pos hj]
    refine (Hcompare j hj i).1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (hc j i)
    unfold C
    have H:(1:ℝ)≤1+25*(d:ℝ):=by linarith [show 0≤25*(d:ℝ) by positivity]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (rowCompareConstant_nonneg d τ)
  have hD:∀l<j,∀i,rowL1 (P l i) (Q l i)≤C*(1/2:ℝ)^(j-l)*c l i:=by
    intro l hl i
    have Hl: l≤k:=hl.le.trans hj
    have Hdist:=path_endpoint_distance s hs hhalf p hp hk x hx
    have Hmono:=halvingScale_mono s hs hhalf hj
    have Hd:‖x-y‖/s l≤25*(d:ℝ)*(1/2:ℝ)^(j-l):=by
      rw [←halvingScale_ratio s hs hhalf hl.le]
      apply (div_le_iff₀ (hs l)).mpr
      have H:=mul_le_mul_of_nonneg_left Hmono (by positivity : 0≤25*(d:ℝ))
      change ‖x-y‖≤25*(d:ℝ)*s k at Hdist
      refine (Hdist.trans H).trans_eq ?_
      field_simp [(hs l).ne']
    refine (Hcompare l Hl i).2.trans ?_
    have Cn:=rowCompareConstant_nonneg d τ
    have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hd Cn) (hc l i)
    have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 25*(d:ℝ)≤1+25*(d:ℝ) by linarith) Cn)
      (show 0≤(1/2:ℝ)^(j-l) by positivity)) (hc l i)
    refine H1.trans ?_
    calc
      _=rowCompareConstant d τ*(25*(d:ℝ))*(1/2:ℝ)^(j-l)*c l i:=by ring
      _≤_:=H2
  have H:=marginal_history_cost P Q u hu
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x)
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l y)
    V c (rowCap d) C hB hC hV hc hrow hD
  simpa only [V,if_pos hj] using H

end
end R17
