import R339.ActualCoordinateProjection
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def massBin {ι:Type*}[DecidableEq ι](P:Finset ι)(m:ι→ℝ)(j:ℕ):Finset ι:=
  P.filter fun p=>dyScale (j+1)< m p∧m p≤ dyScale j

lemma massBin_mem {ι:Type*}[DecidableEq ι]{P:Finset ι}{m:ι→ℝ}{j:ℕ}{p:ι}:
  p∈massBin P m j↔p∈P∧dyScale (j+1)< m p∧m p≤ dyScale j:=Finset.mem_filter
lemma dyScale_succ_eq (j:ℕ):dyScale j=2*dyScale (j+1):=by unfold dyScale;rw [pow_succ];ring
lemma massBin_find {a:ℝ}{J:ℕ}(h0:dyScale J<a)(h1:a≤ 1):
    ∃j<J,dyScale (j+1)<a∧a≤ dyScale j:=by
  have ha:0<a:=(dyScale_pos J).trans h0
  by_cases he:a=1
  · have hJ:0<J:=by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h,dyScale,he] at h0
    refine ⟨0,hJ,?_⟩
    rw [he]
    norm_num [dyScale]
  · have ha1:a<1:=lt_of_le_of_ne h1 he
    obtain ⟨j,hlo,hup⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=a) (by norm_num) (by norm_num) ha ha1
    refine ⟨j,?_ ,hlo,hup⟩
    apply lt_of_not_ge
    intro hj
    exact (h0.trans_le hup).not_le (dyScale_le J j hj)
lemma massBin_disjoint {ι:Type*}[DecidableEq ι](P:Finset ι)(m:ι→ℝ){j k:ℕ}(h:j≠k):
    Disjoint (massBin P m j) (massBin P m k):=by
  apply Finset.disjoint_left.mpr
  intro p hj hk
  have hJ:=massBin_mem.mp hj
  have hK:=massBin_mem.mp hk
  rcases lt_or_gt_of_ne h with H|H
  · exact hJ.2.1.not_le (hK.2.2.trans (dyScale_le (j+1) k H))
  · exact hK.2.1.not_le (hJ.2.2.trans (dyScale_le (k+1) j H))

/-- Finite mass binning for actual nonnegative cell masses and captured
submasses. At most card(P)*2^{-J} is lost; one of J disjoint dyadic
mass bins captures at least the remaining mass divided by J. -/
theorem actual_mass_bin_pigeonhole {ι:Type*}[DecidableEq ι](P:Finset ι)(m w:ι→ℝ)(J:ℕ)
    (hm:∀p∈P,0≤ w p∧w p≤ m p∧m p≤ 1)(hJ:0<J):
    ∃j<J, ((∑p∈P,w p)-(P.card:ℝ)*dyScale J)/(J:ℝ)≤∑p∈massBin P m j,w p:=by
  let low:=P.filter fun p=>m p≤ dyScale J
  let high:=P.filter fun p=>dyScale J< m p
  have hSplit:(∑p∈P,w p)=∑p∈low,w p+∑p∈high,w p:=by
    simpa [low,high,not_le] using (Finset.sum_filter_add_sum_filter_not P (fun p=>m p≤ dyScale J) w).symm
  have hLow:∑p∈low,w p≤(P.card:ℝ)*dyScale J:=by
    calc
      _≤∑p∈low,dyScale J:=Finset.sum_le_sum fun p hp=>(hm p (Finset.mem_filter.mp hp).1).2.1.trans (Finset.mem_filter.mp hp).2
      _=(low.card:ℝ)*dyScale J:=by simp [nsmul_eq_mul]
      _≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (dyScale_pos J).le
  have hHigh:high=(Finset.range J).biUnion (massBin P m):=by
    ext p
    simp only [high,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range,massBin_mem]
    constructor
    · intro h
      obtain ⟨j,hj,ha,hb⟩:=massBin_find h.2 (hm p h.1).2.2
      exact ⟨j,hj,h.1,ha,hb⟩
    · rintro ⟨j,hj,hp,ha,hb⟩
      exact ⟨hp,(dyScale_le (j+1) J hj).trans_lt ha⟩
  have hSum:(∑p∈high,w p)=∑j∈Finset.range J,∑p∈massBin P m j,w p:=by
    rw [hHigh,Finset.sum_biUnion]
    exact fun j hj k hk hne=>massBin_disjoint P m hne
  let a:=((∑p∈P,w p)-(P.card:ℝ)*dyScale J)/(J:ℝ)
  by_contra! h
  have hSumLt:(∑j∈Finset.range J,∑p∈massBin P m j,w p)<∑j∈Finset.range J,a:=by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0,Finset.mem_range.mpr hJ⟩
    · intro j hj
      exact h j (Finset.mem_range.mp hj)
  have hJa:0<(J:ℝ):=by exact_mod_cast hJ
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hSumLt
  unfold a at hSumLt
  rw [mul_comm (J:ℝ),div_mul_cancel₀ _ hJa.ne'] at hSumLt
  linarith

lemma actual_mass_bin_subset {ι:Type*}[DecidableEq ι](P:Finset ι)(m w:ι→ℝ)(j:ℕ)
    (hm:∀p∈P,0≤ w p∧w p≤ m p∧m p≤ 1)
    (hmTotal:∑p∈P,m p≤ 1):
    let Q:=massBin P m j
    let R:=Q.filter fun p=>0<w p
    let a:=dyScale (j+1)
    (∑p∈Q,w p)≤ 2*a*(R.card:ℝ) ∧ a*(Q.card:ℝ)≤ 1:=by
  dsimp only
  let Q:=massBin P m j
  let R:=Q.filter fun p=>0<w p
  let a:=dyScale (j+1)
  have ha:0<a:=dyScale_pos _
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have hNon:∀p∈P,0≤ m p:=fun p hp=>(hm p hp).1.trans (hm p hp).2.1
  have hEq:∑p∈Q,w p=∑p∈R,w p:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have H:¬0<w p:=fun h=>hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact le_antisymm (le_of_not_gt H) (hm p (hQ hp)).1
  constructor
  · rw [hEq]
    calc
      _≤∑p∈R,2*a:=Finset.sum_le_sum fun p hp=>by
        have H:=massBin_mem.mp (Finset.mem_filter.mp hp).1
        exact (hm p H.1).2.1.trans (H.2.2.trans_eq (dyScale_succ_eq j))
      _=2*a*(R.card:ℝ):=by simp [nsmul_eq_mul];ring
  · calc
      a*(Q.card:ℝ)=∑p∈Q,a:=by simp [nsmul_eq_mul];ring
      _≤∑p∈Q,m p:=Finset.sum_le_sum fun p hp=>(massBin_mem.mp hp).2.1.le
      _≤∑p∈P,m p:=Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p hp _=>hNon p hp)
      _≤ 1:=hmTotal
end
end R339.Actual
