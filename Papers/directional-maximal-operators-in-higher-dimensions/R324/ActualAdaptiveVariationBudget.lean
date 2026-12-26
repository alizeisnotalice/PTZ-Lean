import R324.ActualAdaptiveDyadicReceive
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def adaptiveVarEnergy (a:ℕ→ℝ)(q:ℝ)(N:ℕ):ℝ≥0∞:=
  ∑'m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))*ENNReal.ofReal (adaptiveCompletedEnergy a (adaptiveLevel m) N)

/-- Deterministic self-normalized Lépingle budget. Every original
disjoint variation interval allocates to one actual reset within it;
same-level receiver indices are injective. -/
theorem actual_adaptive_variation_power_bound (a:ℕ→ℝ){q:ℝ}(hq:2<q)(N:ℕ):
    finiteVariationPower (fun i:Time N=>a i.val) q≤
      ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2))*adaptiveVarEnergy a q N:=by
  classical
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hDis:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let d:Interval N→ℝ:=fun p=>|a p.2.val-a p.1.val|
  let U:=S.filter (fun p=>0<d p)
  have hUS:U⊆S:=Finset.filter_subset _ _
  let C:=ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2))
  let P:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal ((d p)^q)
  have hEq:(∑p∈S,ENNReal.ofReal (‖a p.2.val-a p.1.val‖^q))=∑p∈U,P p:=by
    simp_rw [Real.norm_eq_abs]
    change (∑p∈S,P p)=∑p∈U,P p
    symm
    apply Finset.sum_subset hUS
    intro p hp hNot
    have hd0:d p=0:=le_antisymm (le_of_not_gt (fun h=>hNot (Finset.mem_filter.mpr ⟨hp,h⟩))) (abs_nonneg _)
    simp only [P,hd0,Real.zero_rpow (by linarith: q≠0),ENNReal.ofReal_zero]
  rw [hEq]
  have hRec:∀p∈U,∃m j:ℕ,p.1.val<j∧j≤p.2.val∧(d p)^q≤
      1024*(16*runningAbsMax a N)^(q-2)*(adaptiveLevel m)^(q-2)*adaptiveResetSquare a (adaptiveLevel m) j:=by
    intro p hp
    exact adaptive_dyadic_receive_q a hq (hDis.1 p (hUS hp)) (Nat.le_of_lt_succ p.2.isLt) (Finset.mem_filter.mp hp).2
  let m:Interval N→ℕ:=fun p=>if hp:p∈U then Classical.choose (hRec p hp) else 0
  let j:Interval N→ℕ:=fun p=>if hp:p∈U then Classical.choose (Classical.choose_spec (hRec p hp)) else 0
  have hSpec:∀p∈U,p.1.val<j p∧j p≤p.2.val∧(d p)^q≤
      1024*(16*runningAbsMax a N)^(q-2)*(adaptiveLevel (m p))^(q-2)*adaptiveResetSquare a (adaptiveLevel (m p)) (j p):=by
    intro p hp
    simp only [m,j,dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hRec p hp))
  let Q:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal ((adaptiveLevel (m p))^(q-2))*ENNReal.ofReal (adaptiveResetSquare a (adaptiveLevel (m p)) (j p))
  have hP:∀p∈U,P p≤C*Q p:=by
    intro p hp
    have h:=ENNReal.ofReal_le_ofReal (hSpec p hp).2.2
    unfold P C Q
    have hG:=runningAbsMax_nonneg a N
    have hL:= (adaptiveLevel_pos (m p)).le
    have h1:0≤1024*(16*runningAbsMax a N)^(q-2):=mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (by norm_num) hG) _)
    have h2:0≤(adaptiveLevel (m p))^(q-2):=Real.rpow_nonneg hL _
    rw [ENNReal.ofReal_mul (mul_nonneg h1 h2),ENNReal.ofReal_mul h1,mul_assoc] at h
    exact h
  refine (Finset.sum_le_sum hP).trans ?_
  rw [←Finset.mul_sum]
  apply mul_le_mul_left'
  let M:=U.image m
  rw [←Finset.sum_fiberwise_of_maps_to (s:=U) (t:=M) (g:=m) (fun p hp=>Finset.mem_image.mpr ⟨p,hp,rfl⟩) Q]
  unfold adaptiveVarEnergy
  refine (Finset.sum_le_sum (fun l hl=>?_)).trans (ENNReal.sum_le_tsum M)
  let T:=U.filter (fun p=>m p=l)
  let W:ℕ→ℝ≥0∞:=fun v=>ENNReal.ofReal (adaptiveResetSquare a (adaptiveLevel l) v)
  have hQ:∀p∈T,Q p=ENNReal.ofReal ((adaptiveLevel l)^(q-2))*W (j p):=by
    intro p hp
    unfold Q W
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hQ,←Finset.mul_sum]
  apply mul_le_mul_left'
  have hInj:Set.InjOn j (↑T:Set (Interval N)):=by
    intro p hp p' hp' he
    by_cases heq:p=p'
    · exact heq
    exfalso
    have hpU: p∈U := (Finset.mem_filter.mp hp).1
    have hpU': p'∈U := (Finset.mem_filter.mp hp').1
    rcases hDis.2 p (hUS hpU) p' (hUS hpU') heq with hh|hh
    · have h:= (hSpec p hpU).2.1.trans (show p.2.val≤p'.1.val from hh)
      rw [he] at h
      exact (not_le_of_gt (hSpec p' hpU').1) h
    · have h:= (hSpec p' hpU').2.1.trans (show p'.2.val≤p.1.val from hh)
      rw [←he] at h
      exact (not_le_of_gt (hSpec p hpU).1) h
  have hSub:T.image j⊆Finset.range (N+1):=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (lt_of_le_of_lt (hSpec p (Finset.mem_filter.mp hp).1).2.1 p.2.isLt)
  have hSum:(∑p∈T,W (j p))≤∑v∈Finset.range (N+1),W v:=by
    rw [←Finset.sum_image hInj]
    exact Finset.sum_le_sum_of_subset hSub
  exact hSum.trans_eq (by unfold W adaptiveCompletedEnergy;rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>adaptiveResetSquare_nonneg _ _ _)])
end
end R324
