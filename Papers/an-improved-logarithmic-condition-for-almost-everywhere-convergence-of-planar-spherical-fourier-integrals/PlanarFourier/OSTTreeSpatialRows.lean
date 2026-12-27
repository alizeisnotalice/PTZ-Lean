import PlanarFourier.OSTSmallTile
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2200000

lemma middle_in_dilate12 {ρ:TreeClass}(P:MultiTile ρ):P.middle⊆P.freq.dilate 12:=by
  intro x hx
  change P.lowerCenter-P.freq.len≤x∧x<P.freq.center+P.freq.len at hx
  rw [P.lowerCenter_eq] at hx
  have hm:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  change P.freq.center-12*P.freq.len/2≤x∧x<P.freq.center+12*P.freq.len/2
  exact ⟨by nlinarith [hx.1,mul_nonneg (sub_nonneg.mpr hm) P.freq.len_pos.le],
    by linarith [hx.2,P.freq.len_pos]⟩

lemma same_tree_freq_of_scale {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}
    (hS:separated S){P Q:MultiTile ρ}(hp:P∈S)(hq:Q∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)(hs:P.time.scale=Q.time.scale):
    P.freq=Q.freq:=by
  have hL:P.time.len=Q.time.len:=by simp [Dyadic.len,hs]
  have hW:Q.freq.len=P.freq.len:=by rw [P.freq_len,Q.freq_len,hL]
  exact (hS P hp Q hq).2 hW ⟨T.freq,middle_in_dilate12 P (hP.2 T.freq_mem_band),
    middle_in_dilate12 Q (hQ.2 T.freq_mem_band)⟩

lemma same_tree_time_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}{T:TreeTop}
    (hS:separated S){P Q:MultiTile ρ}(hp:P∈S)(hq:Q∈S)
    (hP:treeMember P T)(hQ:treeMember Q T)(hs:P.time.scale=Q.time.scale)(hne:P≠Q):
    Disjoint P.time.cell Q.time.cell:=by
  have hf:=same_tree_freq_of_scale hS hp hq hP hQ hs
  apply Dyadic.same_scale_disjoint hs
  intro ht
  apply hne
  cases P;cases Q;simp_all

lemma packetWeight_measurable (N:ℕ){L:ℝ}(hL:0<L)(c:ℝ):Measurable (packetWeight N L c):=by
  unfold packetWeight
  exact ((measurable_const.add ((continuous_abs.measurable.comp
    (measurable_id.sub_const c)).div_const L)).pow_const N).inv

/-- A normalized row sum on genuine disjoint time intervals.
No assumption of a fixed number of spatial cells is made. -/
lemma disjoint_time_weight_row {α:Type}(B:Finset α)(I:α→Dyadic)(L c:ℝ)
    (hL:0<L)(hLen:∀i∈B,(I i).len=L)
    (hpair:∀i∈B,∀j∈B,i≠j→Disjoint (I i).cell (I j).cell):
    ∑ i∈B,packetWeight 4 L c (I i).center≤(2:ℝ)^4*weightMass 4:=by
  let w:=packetWeight 4 L c
  have hw:Measurable w:=packetWeight_measurable 4 hL c
  have hw0:∀x,0≤w x:=packetWeight_nonneg 4 hL c
  have hp:∀i∈B,∀x∈(I i).cell,w (I i).center≤(2:ℝ)^4*w x:=by
    intro i hi x hx
    have hxc:|x-(I i).center|≤L/2:=by
      change (I i).lo≤x∧x<(I i).hi at hx
      rw [(I i).hi_eq_lo_add,hLen i hi] at hx
      unfold Dyadic.center
      rw [hLen i hi]
      exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have H:=abs_add (x-(I i).center) ((I i).center-c)
    rw [show x-(I i).center+((I i).center-c)=x-c by ring] at H
    have hbase:1+|x-c|/L≤2*(1+|(I i).center-c|/L):=by
      have Hb:|x-c|/L≤|(I i).center-c|/L+1/2:=by
        apply (div_le_iff₀ hL).mpr
        rw [add_mul,div_mul_cancel₀ _ hL.ne'];linarith
      linarith [div_nonneg (abs_nonneg ((I i).center-c)) hL.le]
    unfold w packetWeight
    have Hp: (1+|x-c|/L)^4≤(2:ℝ)^4*(1+|(I i).center-c|/L)^4:=by
      rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) hbase 4
    rw [inv_eq_one_div,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa using Hp
  have hInt:∀i∈B,ENNReal.ofReal (L*w (I i).center)≤
      ∫⁻x in (I i).cell,ENNReal.ofReal ((2:ℝ)^4*w x):=by
    intro i hi
    calc
      _=∫⁻_x in (I i).cell,ENNReal.ofReal (w (I i).center):=by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,(I i).cell_volume,hLen i hi,
          ENNReal.ofReal_mul hL.le,mul_comm]
      _≤_:=lintegral_mono_ae ((ae_restrict_iff' (I i).cell_measurable).mpr
        (Eventually.of_forall (fun x hx=>ENNReal.ofReal_le_ofReal (hp i hi x hx))))
  have hsum:∑i∈B,∫⁻x in (I i).cell,ENNReal.ofReal ((2:ℝ)^4*w x)≤
      ∫⁻x,ENNReal.ofReal ((2:ℝ)^4*w x):=by
    have hEq:∀i:α,(∫⁻x in (I i).cell,ENNReal.ofReal ((2:ℝ)^4*w x))=
      ∫⁻x,(I i).cell.indicator (fun x=>ENNReal.ofReal ((2:ℝ)^4*w x)) x:=
      fun i=>(lintegral_indicator (I i).cell_measurable _).symm
    simp_rw [hEq]
    have hmf:∀i∈B,Measurable ((I i).cell.indicator (fun x:ℝ=>ENNReal.ofReal ((2:ℝ)^4*w x))):=
      fun i _=>(ENNReal.measurable_ofReal.comp (hw.const_mul ((2:ℝ)^4))).indicator (I i).cell_measurable
    rw [←lintegral_finset_sum B hmf]
    apply lintegral_mono
    intro x
    change (∑ b∈B,(I b).cell.indicator (fun z=>ENNReal.ofReal ((2:ℝ)^4*w z)) x)≤ENNReal.ofReal ((2:ℝ)^4*w x)
    by_cases hx:∃i∈B,x∈(I i).cell
    · obtain ⟨i,hi,hxi⟩:=hx
      rw [Finset.sum_eq_single i]
      · simp [hxi]
      · intro j hj hji
        exact indicator_of_notMem (fun hxj=>Set.disjoint_left.mp (hpair i hi j hj (Ne.symm hji)) hxi hxj) _
      · intro H;exact False.elim (H hi)
    · rw [Finset.sum_eq_zero (fun i hi=>indicator_of_notMem (fun H=>hx ⟨i,hi,H⟩) _)];exact zero_le _
  have H:ENNReal.ofReal (L*∑i∈B,w (I i).center)≤
      ENNReal.ofReal ((2:ℝ)^4*(L*weightMass 4)):=by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hL.le (hw0 _))]
    refine (Finset.sum_le_sum hInt).trans (hsum.trans_eq ?_)
    rw [←ofReal_integral_eq_lintegral_ofReal ((packetWeight_integrable (by norm_num) hL c).const_mul _)
      (Eventually.of_forall (fun x=>mul_nonneg (by norm_num) (hw0 x))),
      integral_const_mul,packetWeight_integral 4 hL]
  have hn:0≤(2:ℝ)^4*(L*weightMass 4):=by (have hw:=weightMass_nonneg 4; positivity)
  have Hr: L*∑i∈B,w (I i).center≤(2:ℝ)^4*(L*weightMass 4):=(ENNReal.ofReal_le_ofReal_iff hn).mp H
  exact (mul_le_mul_left hL).mp (by simpa [mul_left_comm,mul_assoc] using Hr)

lemma tree_time_weight_row {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}(k:ℤ)(c:ℝ)
    (hS:separated S)(hB:B⊆fullTree S T):
    ∑P∈B.filter (fun P=>P.time.scale=k),packetWeight 4 ((2:ℝ)^k) c P.time.center≤
      (2:ℝ)^4*weightMass 4:=by
  apply disjoint_time_weight_row _ MultiTile.time _ _ (by positivity)
  · intro P hp
    rw [Dyadic.len,(mem_filter.mp hp).2]
  · intro P hp Q hq hne
    exact same_tree_time_disjoint hS
      (mem_fullTree.mp (hB (mem_filter.mp hp).1)).1 (mem_fullTree.mp (hB (mem_filter.mp hq).1)).1
      (mem_fullTree.mp (hB (mem_filter.mp hp).1)).2 (mem_fullTree.mp (hB (mem_filter.mp hq).1)).2
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hne

end
end PlanarFourier.OST
