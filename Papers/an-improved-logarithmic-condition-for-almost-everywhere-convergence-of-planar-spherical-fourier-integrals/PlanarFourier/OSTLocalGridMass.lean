import PlanarFourier.OSTShortSum
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma localLengthSum {ρ:TreeClass}{B:Finset (MultiTile ρ)}
    (K:Finset {J:Dyadic//localGridCell B J})(U:Dyadic)(c:ℝ)(hc:0≤c)
    (hK:∀J∈K,J.1.cell⊆U.dilate c):∑J∈K,J.1.len≤c*U.len:=by
  have H:ENNReal.ofReal (∑J∈K,J.1.len)≤ENNReal.ofReal (c*U.len):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun J _=>J.1.len_pos.le)]
    simp_rw [←Dyadic.cell_volume]
    rw [←measure_biUnion_finset (fun I _ J _ hne=>localGrid_pairwise hne) (fun J _=>J.1.cell_measurable)]
    refine (measure_mono (iUnion₂_subset hK)).trans_eq ?_
    rw [Dyadic.dilate,Real.volume_Ico]
    congr 1;ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc U.len_pos.le)).mp H

lemma localGrid_dilate_mono (T:Dyadic){a b:ℝ}(hab:a≤b):T.dilate a⊆T.dilate b:=by
  intro x hx
  change T.center-a*T.len/2≤x∧x<T.center+a*T.len/2 at hx
  change T.center-b*T.len/2≤x∧x<T.center+b*T.len/2
  have H:a*T.len/2≤b*T.len/2:=by gcongr;exact T.len_pos.le
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma localGrid_short_len_total {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(K:Finset {J:Dyadic//localGridCell B J})
    (hK:∀J∈K,J.1.scale≤T.time.scale):
    ∑J∈K,J.1.len≤11*T.len:=by
  apply localLengthSum K T.time 11 (by norm_num)
  intro J hJ
  have hL:J.1.len≤T.len:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (hK J hJ)
  refine (localGrid_near_top J.2 hT).trans (localGrid_dilate_mono _ ?_)
  have hR:J.1.len/T.len≤1:=(div_le_one₀ T.len_pos).mpr hL
  rw [mul_div_assoc]
  linarith

lemma localGrid_long_row {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(K:Finset {J:Dyadic//localGridCell B J})
    (k:ℤ)(hk:T.time.scale≤k):
    ∑J∈K.filter (fun J=>J.1.scale=k),J.1.len≤11*(2:ℝ)^k:=by
  let L:ℝ:=(2:ℝ)^k
  have h0:0<L:=by unfold L;positivity
  have h1:T.len≤L:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hk
  have H:=localLengthSum (K.filter (fun J=>J.1.scale=k)) T.time (1+10*L/T.len) (by (have hpos0:=T.len_pos; positivity)) (fun J hJ=>by
    have hJ':J.1.len=L:=by rw [Dyadic.len,(mem_filter.mp hJ).2]
    simpa [hJ'] using localGrid_near_top J.2 hT)
  have hR:(1+10*L/T.len)*T.len=T.len+10*L:=by field_simp [T.len_pos.ne'] <;> ring
  rw [show T.time.len=T.len from rfl,hR] at H
  exact H.trans (by linarith)

lemma dyadic_geometric_tail (K:Finset ℤ)(m:ℤ)(hm:∀k∈K,m≤k):
    ∑k∈K,((2:ℝ)^m)/((2:ℝ)^k)≤2:=by
  let f:ℤ→ℕ:=fun k=>(k-m).toNat
  have hf:∀k∈K,(f k:ℤ)=k-m:=fun k hk=>Int.toNat_of_nonneg (sub_nonneg.mpr (hm k hk))
  have hinj:Set.InjOn f K:=by
    intro k hk l hl h
    have H:(f k:ℤ)=(f l:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) h
    rw [hf k hk,hf l hl] at H
    omega
  have hEq:∀k∈K,(2:ℝ)^m/(2:ℝ)^k=(1/2:ℝ)^(f k):=by
    intro k hk
    have H:k=m+(f k:ℤ):=by rw [hf k hk];ring
    conv_lhs=>rw [H]
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast]
    field_simp <;> ring
  calc
    _=∑k∈K,(1/2:ℝ)^(f k):=Finset.sum_congr rfl hEq
    _=∑n∈ K.image f,(1/2:ℝ)^n:=(Finset.sum_image hinj).symm
    _≤∑'n:ℕ,(1/2:ℝ)^n:=Summable.sum_le_tsum _ (fun _ _=>by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _=2:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num

/-- Exact global sum of local short-tile geometric budgets.  The
maximal dyadic cells can be countably infinite, and no artificial
bounded spatial truncation enters the estimate. -/
lemma localGrid_geometry_finite {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T)(K:Finset {J:Dyadic//localGridCell B J}):
    ∑J∈K,shortGeometryBudget T J.1≤33*T.len:=by
  let A:=K.filter (fun J=>J.1.scale≤T.time.scale)
  let C:=K.filter (fun J=>¬J.1.scale≤T.time.scale)
  let R:=C.image (fun J=>J.1.scale)
  have hA:∀J∈A,shortGeometryBudget T J.1=J.1.len:=by
    intro J hJ
    have H:J.1.len≤T.len:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (mem_filter.mp hJ).2
    unfold shortGeometryBudget
    rw [min_eq_left ((one_le_div₀ J.1.len_pos).mpr H)]
    ring
  have hC:∀J∈C,shortGeometryBudget T J.1=T.len^2/J.1.len:=by
    intro J hJ
    have H:T.len≤J.1.len:=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (le_of_lt (lt_of_not_ge (mem_filter.mp hJ).2))
    unfold shortGeometryBudget
    rw [min_eq_right ((div_le_one₀ J.1.len_pos).mpr H)]
    field_simp [J.1.len_ne_zero] <;> ring
  have hI:∑J∈A,shortGeometryBudget T J.1≤11*T.len:=by
    rw [Finset.sum_congr rfl hA]
    exact localGrid_short_len_total hT A (fun J hJ=>(mem_filter.mp hJ).2)
  have hR:∀k∈R,T.time.scale≤k:=by
    intro k hk
    obtain ⟨J,hJ,rfl⟩:=mem_image.mp hk
    exact (lt_of_not_ge (mem_filter.mp hJ).2).le
  have hII:∑J∈C,shortGeometryBudget T J.1≤22*T.len:=by
    rw [Finset.sum_congr rfl hC]
    have hEq:∑J∈C,T.len^2/J.1.len=∑k∈R,
      (T.len/(2:ℝ)^k)^2*∑J∈C.filter (fun J=>J.1.scale=k),J.1.len:=by
      rw [←Finset.sum_fiberwise_of_maps_to (fun (J:{J:Dyadic//localGridCell B J}) hJ=> (Finset.mem_image_of_mem (fun (L:{J:Dyadic//localGridCell B J})=>L.1.scale) hJ : J.1.scale∈R))
        (fun J=>T.len^2/J.1.len)]
      refine Finset.sum_congr rfl (fun k hk=>?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J hJ=>?_)
      rw [Dyadic.len,(mem_filter.mp hJ).2]
      field_simp <;> ring
    rw [hEq]
    calc
      _≤∑k∈R,(T.len/(2:ℝ)^k)^2*(11*(2:ℝ)^k):=Finset.sum_le_sum
        (fun k hk=>mul_le_mul_of_nonneg_left (localGrid_long_row hT C k (hR k hk)) (by positivity))
      _=(11*T.len)*∑k∈R,T.len/(2:ℝ)^k:=by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk=>?_)
        field_simp <;> ring
      _≤22*T.len:=by
        have H:=dyadic_geometric_tail R T.time.scale hR
        have :=mul_le_mul_of_nonneg_left H (show 0≤11*T.len by (have hpos0:=T.len_pos; positivity))
        simpa [TreeTop.len,Dyadic.len] using (show (11*T.len)*∑k∈R,(2:ℝ)^T.time.scale/(2:ℝ)^k≤22*T.len from by linarith)
  have H:=Finset.sum_filter_add_sum_filter_not K (fun J=>J.1.scale≤T.time.scale) (shortGeometryBudget T ∘ Subtype.val)
  change (∑J∈A,shortGeometryBudget T J.1)+(∑J∈C,shortGeometryBudget T J.1)=_ at H
  simp only [Function.comp_apply] at H
  linarith

lemma localGrid_geometry_tsum {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}
    (hT:∀P∈B,treeMember P T):
    ∑'J:{J:Dyadic//localGridCell B J},ENNReal.ofReal (shortGeometryBudget T J.1)≤ENNReal.ofReal (33*T.len):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro K
  rw [←ENNReal.ofReal_sum_of_nonneg (fun J _=>by unfold shortGeometryBudget;(have hpos0:=J.1.len_pos; positivity))]
  exact ENNReal.ofReal_le_ofReal (localGrid_geometry_finite hT K)

end
end PlanarFourier.OST
