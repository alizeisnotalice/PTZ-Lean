import PlanarFourier.OSTGoodPartition
import PlanarFourier.OSTOverlapBessel
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped Classical ENNReal BigOperators
noncomputable section

lemma center_mem_cell (I:Dyadic):I.center∈I.cell:=by
  change I.lo≤I.center∧I.center<I.hi
  rw [I.hi_eq_lo_add]
  unfold Dyadic.center
  constructor <;> linarith [I.len_pos]

lemma cell_center_dist (I:Dyadic){x:ℝ}(hx:x∈I.cell):|x-I.center|≤I.len/2:=by
  change I.lo≤x∧x<I.hi at hx
  rw [I.hi_eq_lo_add] at hx
  unfold Dyadic.center
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

/-- The stopped cells can be larger than a packet. The literal
no-5J-tile condition then guarantees distance≥|J|. Both size
regimes give the same center-to-point polynomial comparison. -/
lemma good_cell_weight_compare {ρ:TreeClass}{A:Finset (MultiTile ρ)}
    {P:MultiTile ρ}{J:Dyadic}(hP:P∈A)(hJ:noTileFive A J)(N:ℕ){x:ℝ}(hx:x∈J.cell):
    packetWeight N P.time.len P.time.center J.center≤
      (2:ℝ)^N*packetWeight N P.time.len P.time.center x:=by
  have hL:=P.time.len_pos
  have hbase:1+|x-P.time.center|/P.time.len≤2*(1+|J.center-P.time.center|/P.time.len):=by
    have hdist:|x-P.time.center|≤|x-J.center|+|J.center-P.time.center|:=by
      rw [show x-P.time.center=(x-J.center)+(J.center-P.time.center) by ring]
      exact abs_add _ _
    have hcell:=cell_center_dist J hx
    have hd:= (div_le_div_iff_of_pos_right hL).mpr hdist
    rw [add_div] at hd
    by_cases h:J.len≤P.time.len
    · have hh : |x-J.center|/P.time.len≤1/2:= (div_le_iff₀ hL).2 (by linarith)
      linarith [div_nonneg (abs_nonneg (J.center-P.time.center)) hL.le]
    · have hd0:=noTileFive_far hP hJ (le_of_lt (lt_of_not_ge h)) (center_mem_cell J)
      have hh:|x-J.center|/P.time.len≤|J.center-P.time.center|/P.time.len:=
        (div_le_div_iff_of_pos_right hL).2 (by linarith [J.len_pos])
      linarith
  have hbpos:0<1+|x-P.time.center|/P.time.len:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) hL.le)
  have hcpos:0<1+|J.center-P.time.center|/P.time.len:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) hL.le)
  have hh:=pow_le_pow_left₀ hbpos.le hbase N
  unfold packetWeight
  rw [mul_pow] at hh
  have hp:0<(1+|x-P.time.center|/P.time.len)^N:=pow_pos hbpos N
  have hq:0<(1+|J.center-P.time.center|/P.time.len)^N:=pow_pos hcpos N
  rw [←one_div,←div_eq_mul_inv]
  exact (div_le_div_iff₀ hq hp).2 (by simpa only [one_mul] using hh)

/-- Exact finite row bounded using the actual polynomial integral
and the disjoint measurable stopping cells. -/
theorem good_weight_row {ρ:TreeClass}{A:Finset (MultiTile ρ)}{P:MultiTile ρ}
    (hP:P∈A)(R:Finset Dyadic)
    (hR:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell)(hStop:∀ J∈R,noTileFive A J):
    ∑ J∈R,(J.len/P.time.len)*packetWeight 4 P.time.len P.time.center J.center≤8192:=by
  let L:=P.time.len
  have hL:=P.time.len_pos
  have hterm(J:Dyadic)(hJ:J∈R):
      ENNReal.ofReal ((J.len/L)*packetWeight 4 L P.time.center J.center)≤
      (16:ℝ≥0∞)*(∫⁻ x in J.cell,timeWeight P.time 4 x):=by
    have hh:∀ᵐ x∂volume.restrict J.cell,
        ENNReal.ofReal (packetWeight 4 L P.time.center J.center/L)≤16*timeWeight P.time 4 x:=by
      filter_upwards [ae_restrict_mem J.cell_measurable] with x hx
      have hb:=good_cell_weight_compare hP (hStop J hJ) 4 hx
      rw [packetWeight_as_normalized P.time 4 x] at hb
      norm_num at hb
      rw [timeWeight,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ hL).2 (hb.trans_eq (by ring))
    have h:=lintegral_mono_ae hh
    rw [setLIntegral_const,Dyadic.cell_volume,lintegral_const_mul _ (timeWeight_measurable _ _)] at h
    refine le_trans ?_ h
    rw [←ENNReal.ofReal_mul (div_nonneg (packetWeight_nonneg _ hL _ _) hL.le)]
    apply le_of_eq
    congr 1
    unfold L
    ring
  have hs : ENNReal.ofReal (∑ J∈R,(J.len/L)*packetWeight 4 L P.time.center J.center)≤8192:=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun J _=>mul_nonneg (div_nonneg J.len_pos.le hL.le) (packetWeight_nonneg _ hL _ _))]
    calc
      _≤∑ J∈R,16*(∫⁻ x in J.cell,timeWeight P.time 4 x):=sum_le_sum hterm
      _≤16*(∫⁻ x,timeWeight P.time 4 x):=by
        rw [←Finset.mul_sum,←lintegral_biUnion_finset hR (fun J _=>J.cell_measurable)]
        apply mul_le_mul_left'
        simpa only [Measure.restrict_univ] using
          lintegral_mono_set (f:=timeWeight P.time 4) (Set.subset_univ (⋃ J∈R,J.cell))
      _≤_:=by exact (mul_le_mul_left' (normalized_weight4_integral P.time) 16).trans_eq (by norm_num)
  rw [←ENNReal.ofReal_ofNat] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hs

/-- Uniform center row at any real location, not merely a center of
the same dyadic grid. Integer rounding changes the normalized
distance by at most one. -/
theorem arbitrary_grid_weight_row (A:Finset Dyadic)(k:ℤ)(x:ℝ)
    (hk:∀ I∈A,I.scale=k):
    ∑ I∈A,packetWeight 4 I.len I.center x≤32*pSeriesConst 4:=by
  let L:ℝ:=(2:ℝ)^k
  let u:=x/L-1/2
  let j:ℤ:=⌊u⌋
  have hL:0<L:=by unfold L;positivity
  have hInj:Set.InjOn (fun I:Dyadic=>I.index) (A:Set Dyadic):=by
    intro I hI J hJ h
    exact Dyadic.ext ((hk I hI).trans (hk J hJ).symm) h
  have hterm(I:Dyadic)(hI:I∈A):packetWeight 4 I.len I.center x≤16*(1+|(I.index:ℝ)-j|)^(-4:ℝ):=by
    have he:I.len=L:=by unfold Dyadic.len L;rw [hk I hI]
    have hd:|x-I.center|/I.len=|u-I.index|:=by
      calc
        _=|(x-I.center)/L|:=by rw [he,abs_div,abs_of_pos hL]
        _=_:=by
          congr 1
          unfold Dyadic.center Dyadic.lo u
          rw [he]
          field_simp [hL.ne']
          ring
    have hu:|u-(j:ℝ)|≤1:=by
      have h1:(j:ℝ)≤u:=Int.floor_le u
      have h2:u<(j:ℝ)+1:=Int.lt_floor_add_one u
      rw [abs_le]
      constructor <;> linarith
    have hdist:|(I.index:ℝ)-j|≤|u-I.index|+1:=by
      calc
        _≤|(I.index:ℝ)-u|+|u-(j:ℝ)|:=by rw [show (I.index:ℝ)-j=((I.index:ℝ)-u)+(u-j) by ring];exact abs_add _ _
        _≤_:=by rw [abs_sub_comm (I.index:ℝ) u];linarith
    have hbase:1+|(I.index:ℝ)-j|≤2*(1+|u-I.index|):=by linarith [abs_nonneg (u-(I.index:ℝ))]
    unfold packetWeight
    rw [hd,←Real.rpow_natCast,←Real.rpow_neg (by positivity)]
    norm_num only [Nat.cast_ofNat]
    have h:=Real.rpow_le_rpow_of_nonpos (by positivity:0<1+|(I.index:ℝ)-j|) hbase (by norm_num:-4≤(0:ℝ))
    rw [Real.mul_rpow (by norm_num) (by positivity),show (2:ℝ)^(-4:ℝ)=1/16 by norm_num [Real.rpow_neg,Real.rpow_natCast]] at h
    linarith
  calc
    _≤∑ I∈A,16*(1+|(I.index:ℝ)-j|)^(-4:ℝ):=sum_le_sum hterm
    _=16*(∑ i∈A.image Dyadic.index,(1+|(i:ℝ)-j|)^(-4:ℝ)):=by
      rw [←mul_sum,(sum_image (f:=fun i:ℤ=>(1+|(i:ℝ)-j|)^(-4:ℝ)) hInj).symm]
    _≤_:=by
      have h:=integer_weight_row (by decide:1<(4:ℕ)) (A.image Dyadic.index) j
      norm_num only [Nat.cast_ofNat] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num:0≤(16:ℝ))).trans_eq (by ring)

lemma scale_ratio_kernel_sum (K:Finset ℤ)(j:ℤ):
    ∑ k∈K,min ((2:ℝ)^(k-j)) ((2:ℝ)^(j-k))≤4:=by
  let A:=K.filter (fun k=>k≤j)
  let B:=K.filter (fun k=>j<k)
  have he:A∪B=K:=by
    ext k
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩);exact h;exact h
    · intro hk
      rcases le_or_gt k j with hj|hj
      · exact Or.inl ⟨hk,hj⟩
      · exact Or.inr ⟨hk,hj⟩
  have hD:Disjoint A B:=by apply Finset.disjoint_left.mpr;intro k hk hl;exact (not_lt_of_ge (mem_filter.mp hk).2 (mem_filter.mp hl).2)
  have hA:∑ k∈A,(2:ℝ)^(k-j)≤2:=by
    have h:=scale_sum_geometric A j (fun k hk=>(mem_filter.mp hk).2)
    have hj:0<(2:ℝ)^j:=by positivity
    simp_rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0),←Finset.sum_div]
    exact (div_le_iff₀ hj).2 h
  have hB:∑ k∈B,(2:ℝ)^(j-k)≤2:=by
    let f (k:ℤ):ℤ:= -k
    have hf:Set.InjOn f (B:Set ℤ):=fun a _ b _ h=>neg_injective h
    have h:=scale_sum_geometric (B.image f) (-j) (fun k hk=>by
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hk
      unfold f;have hb':j<b:=(mem_filter.mp hb).2;omega)
    have hj:0<(2:ℝ)^(-j):=by positivity
    rw [sum_image hf] at h
    calc
      _=(∑ k∈B,(2:ℝ)^(-k))/(2:ℝ)^(-j):=by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro k hk
        rw [←zpow_sub₀ (by norm_num:(2:ℝ)≠0)]
        congr 1;ring
      _≤_:= (div_le_iff₀ hj).2 h
  rw [←he,sum_union hD]
  exact (add_le_add (sum_le_sum (fun _ _=>min_le_left _ _)) (sum_le_sum (fun _ _=>min_le_right _ _))).trans (by linarith)

lemma good_column_term {ρ:TreeClass}{A:Finset (MultiTile ρ)}{P:MultiTile ρ}{J:Dyadic}
    (hP:P∈A)(hJ:noTileFive A J):
    J.len^3/P.time.len^2*packetWeight 20 P.time.len P.time.center J.center≤
      J.len*min (J.len/P.time.len) (P.time.len/J.len)*packetWeight 4 P.time.len P.time.center J.center:=by
  let d:=J.len/P.time.len
  let b:=1+|J.center-P.time.center|/P.time.len
  have hd:0<d:=div_pos J.len_pos P.time.len_pos
  have hb:1≤b:=by unfold b;exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _) P.time.len_pos.le)
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hInv:P.time.len/J.len=d⁻¹:=by unfold d;field_simp
  have he:J.len^3/P.time.len^2=J.len*d^2:=by unfold d;ring
  rw [he,hInv]
  change J.len*d^2*(b^20)⁻¹≤J.len*min d d⁻¹*(b^4)⁻¹
  by_cases h:d≤1
  · have hmin:d≤d⁻¹:=h.trans ((one_le_inv₀ hd).2 h)
    rw [min_eq_left hmin]
    have hbpow:b^4≤b^20:=pow_le_pow_right₀ hb (by decide)
    have hInvp:=inv_anti₀ (by positivity:b^4>0) hbpow
    have hd2:d^2≤d:=by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h)]
    have hh:d^2*(b^20)⁻¹≤d*(b^4)⁻¹:=
      mul_le_mul hd2 hInvp (inv_nonneg.mpr (pow_nonneg hb0.le _)) hd.le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh J.len_pos.le
  · have hd1:1<d:=lt_of_not_ge h
    have hscale:P.time.len≤J.len:=by
      unfold d at hd1
      simpa only [one_mul] using ((lt_div_iff₀ P.time.len_pos).1 hd1).le
    have hfar:=noTileFive_far hP hJ hscale (center_mem_cell J)
    have hdb:d≤b:=by unfold d b;have hh: J.len/P.time.len≤|J.center-P.time.center|/P.time.len:= (div_le_div_iff_of_pos_right P.time.len_pos).2 hfar;linarith
    have hdmin:d⁻¹≤d:= (inv_le_one_of_one_le₀ hd1.le).trans hd1.le
    rw [min_eq_right hdmin]
    have H:d^3≤b^16:= (pow_le_pow_left₀ hd.le hdb 3).trans (pow_le_pow_right₀ hb (by decide))
    have Hb:b^4*b^16=b^20:=by rw [←pow_add]
    have hh:d^2*(b^20)⁻¹≤d⁻¹*(b^4)⁻¹:=by
      have hcross:d^2*(d*b^4)≤1*b^20:=by
        calc
          _=d^3*b^4:=by ring
          _≤b^16*b^4:=mul_le_mul_of_nonneg_right H (pow_nonneg hb0.le _)
          _=_:=by rw [mul_comm, Hb,one_mul]
      have hdiv: d^2/b^20≤1/(d*b^4):=
        (div_le_div_iff₀ (pow_pos hb0 _) (mul_pos hd (pow_pos hb0 _))).2 hcross
      simpa [div_eq_mul_inv,mul_inv_rev,mul_comm] using hdiv
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh J.len_pos.le

/-- The column bound genuinely sums all scales; the large-cell
case is paid by the separation forced by the stopping property. -/
theorem good_weight_column {ρ:TreeClass}{A S:Finset (MultiTile ρ)}
    (hS:separated S)(hA:A⊆S)(T:TreeTop)(hO:∀ P∈A,lOverlaps P T)
    (J:Dyadic)(hJ:noTileFive A J):
    ∑ P∈A,J.len^3/P.time.len^2*packetWeight 20 P.time.len P.time.center J.center≤
      128*pSeriesConst 4*J.len:=by
  classical
  let K:=A.image (fun P=>P.time.scale)
  let V (k:ℤ):Finset (MultiTile ρ):=A.filter (fun P=>P.time.scale=k)
  let f (k:ℤ):ℝ:=min ((2:ℝ)^(k-J.scale)) ((2:ℝ)^(J.scale-k))
  have hterm (P:MultiTile ρ)(hP:P∈A):
      J.len^3/P.time.len^2*packetWeight 20 P.time.len P.time.center J.center≤
      J.len*f P.time.scale*packetWeight 4 P.time.len P.time.center J.center:=by
    have HH:=good_column_term hP hJ
    unfold f
    simpa [Dyadic.len,zpow_sub₀ (by norm_num:(2:ℝ)≠0),min_comm] using HH
  have hrow(k:ℤ):
      ∑ P∈V k,packetWeight 4 P.time.len P.time.center J.center≤32*pSeriesConst 4:=by
    have hInj:Set.InjOn (fun P:MultiTile ρ=>P.time) (V k:Set (MultiTile ρ)):=by
      intro P hP Q hQ he
      exact same_time_lOverlaps_eq hS (hA (mem_filter.mp hP).1) (hA (mem_filter.mp hQ).1) he
        (hO P (mem_filter.mp hP).1) (hO Q (mem_filter.mp hQ).1)
    rw [←sum_image (f:=fun I:Dyadic=>packetWeight 4 I.len I.center J.center) hInj]
    exact arbitrary_grid_weight_row ((V k).image MultiTile.time) k J.center
      (fun I hI=>by obtain ⟨P,hP,rfl⟩:=mem_image.mp hI;exact (mem_filter.mp hP).2)
  calc
    _≤∑ P∈A,J.len*f P.time.scale*packetWeight 4 P.time.len P.time.center J.center:=sum_le_sum hterm
    _=∑ k∈K,∑ P∈V k,J.len*f P.time.scale*packetWeight 4 P.time.len P.time.center J.center:=by
      symm;unfold K V;exact sum_fiberwise_of_maps_to (fun P hP=>mem_image_of_mem _ hP) _
    _≤∑ k∈K,J.len*f k*(32*pSeriesConst 4):=by
      apply sum_le_sum
      intro k hk
      have he (P:MultiTile ρ)(hP:P∈V k):P.time.scale=k:=(mem_filter.mp hP).2
      calc
        _=J.len*f k*(∑P∈V k,packetWeight 4 P.time.len P.time.center J.center):=by
          rw [mul_sum]
          exact sum_congr rfl (fun P hP=>by rw [he P hP])
        _≤_:=mul_le_mul_of_nonneg_left (hrow k) (mul_nonneg J.len_pos.le (by unfold f;positivity))
    _≤_:=by
      rw [←Finset.sum_mul,←Finset.mul_sum]
      have h:=scale_ratio_kernel_sum K J.scale
      have hf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h J.len_pos.le) (by have h:=pSeriesConst_nonneg 4;positivity :0≤32*pSeriesConst 4)
      exact hf.trans_eq (by ring)

end
end PlanarFourier.OST
