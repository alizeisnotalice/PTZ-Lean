import PlanarFourier.OSTFullMaximal
import PlanarFourier.OSTTimeWeightIntegral
namespace PlanarFourier.OST
open Set Metric MeasureTheory Filter Real Finset
open scoped Classical ENNReal BigOperators Topology
noncomputable section

lemma dyadic_dilate_one (I:Dyadic):I.dilate 1=I.cell:=by
  unfold Dyadic.dilate Dyadic.cell Dyadic.center
  rw [I.hi_eq_lo_add]
  congr 1 <;> ring

lemma dilate_subset_mono {I:Dyadic}{a b:ℝ}(h:a≤b):I.dilate a⊆I.dilate b:=by
  apply ico_subset_of_bounds
  all_goals nlinarith [mul_nonneg (sub_nonneg.mpr h) I.len_pos.le]

def badLayer (F:Set ℝ)(lam:ℝ)(ℓ:ℕ)(I:Dyadic):Prop:=
  I.dilate ((2:ℝ)^ℓ)⊆fullMaxBad F lam ∧
  ¬I.dilate ((2:ℝ)^(ℓ+1))⊆fullMaxBad F lam

lemma exists_badLayer {F:Set ℝ}{lam:ℝ}(hG:volume (fullMaxBad F lam)≠∞)
    {I:Dyadic}(hI:I.cell⊆fullMaxBad F lam):
    ∃ ℓ:ℕ,badLayer F lam ℓ I:=by
  have hex:∃ j:ℕ,¬I.dilate ((2:ℝ)^j)⊆fullMaxBad F lam:=by
    have hlim:Tendsto (fun j:ℕ=>(2:ℝ)^j*I.len) atTop atTop:=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).atTop_mul_const I.len_pos
    obtain ⟨j,hj⟩:∃ j:ℕ,(volume (fullMaxBad F lam)).toReal<(2:ℝ)^j*I.len:=(hlim.eventually_gt_atTop _).exists
    refine ⟨j,?_⟩
    intro hs
    have hm:=measure_mono (μ:=volume) hs
    rw [dilate_volume] at hm
    have h:=ENNReal.toReal_mono hG hm
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by norm_num) _) I.len_pos.le)] at h
    exact (not_le_of_gt hj) h
  let j:=Nat.find hex
  have hj:=Nat.find_spec hex
  have hj0:0<j:=by
    by_contra! h
    have hz:j=0:=by omega
    change ¬I.dilate ((2:ℝ)^j)⊆fullMaxBad F lam at hj
    rw [hz,pow_zero,dyadic_dilate_one] at hj
    exact hj hI
  refine ⟨j-1,?_,?_⟩
  · by_contra h
    exact (not_le_of_gt (show j-1<j by omega)) (Nat.find_min' hex h)
  · rw [show j-1+1=j by omega];exact hj

lemma positive_grid_gap {I J:Dyadic}(hscale:J.scale≤I.scale)(h:J.lo>I.lo):
    I.lo+J.len≤J.lo:=by
  let n:ℕ:=(I.scale-J.scale).toNat
  have hn:(n:ℤ)=I.scale-J.scale:=Int.toNat_of_nonneg (sub_nonneg.mpr hscale)
  have hlen:I.len=(2:ℝ)^n*J.len:=by
    unfold Dyadic.len
    rw [←zpow_natCast,←zpow_add₀ (by norm_num:(2:ℝ)≠0),hn]
    congr 1;ring
  unfold Dyadic.lo at h ⊢
  rw [hlen] at h ⊢
  have hcast: ((I.index*(2^n:ℕ):ℤ):ℝ)=(I.index:ℝ)*(2:ℝ)^n:=by push_cast;rfl
  have h' :(I.index:ℝ)*(2:ℝ)^n<(J.index:ℝ):=by
    apply (mul_lt_mul_right J.len_pos).mp
    simpa only [mul_assoc] using h
  rw [←hcast] at h'
  have hZ : I.index*(2^n:ℕ)+1≤J.index:=by exact_mod_cast (Int.add_one_le_iff.mpr (show (I.index*(2^n:ℕ):ℤ)<J.index by exact_mod_cast h'))
  have hR : (I.index:ℝ)*(2:ℝ)^n+1≤J.index:=by exact_mod_cast hZ
  nlinarith [mul_le_mul_of_nonneg_right hR J.len_pos.le]

lemma positive_grid_gap_right {I J:Dyadic}(hscale:J.scale≤I.scale)(h:J.hi<I.hi):
    J.hi+J.len≤I.hi:=by
  let n:ℕ:=(I.scale-J.scale).toNat
  have hn:(n:ℤ)=I.scale-J.scale:=Int.toNat_of_nonneg (sub_nonneg.mpr hscale)
  have hlen:I.len=(2:ℝ)^n*J.len:=by
    unfold Dyadic.len
    rw [←zpow_natCast,←zpow_add₀ (by norm_num:(2:ℝ)≠0),hn]
    congr 1;ring
  unfold Dyadic.hi at h ⊢
  rw [hlen] at h ⊢
  have h' :(J.index:ℝ)+1<((I.index:ℝ)+1)*(2:ℝ)^n:=by
    apply (mul_lt_mul_right J.len_pos).mp
    convert h using 1 <;> ring
  have hZ : J.index+2≤(I.index+1)*(2^n:ℕ):=by
    have hh:J.index+1<(I.index+1)*(2^n:ℕ):=by exact_mod_cast h'
    omega
  have hR : (J.index:ℝ)+2≤((I.index:ℝ)+1)*(2:ℝ)^n:=by exact_mod_cast hZ
  nlinarith [mul_le_mul_of_nonneg_right hR J.len_pos.le]

/-- Nested distinct members of the same bad layer must be adjacent
to one of the two boundary faces of their maximal ancestor. -/
theorem badLayer_nested_boundary {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}{I J:Dyadic}
    (hI:badLayer F lam ℓ I)(hJ:badLayer F lam ℓ J)(hsub:J.cell⊆I.cell):
    J.lo=I.lo∨J.hi=I.hi:=by
  have hb:=Dyadic.subset_bounds hsub
  by_contra! hn
  have hlo:I.lo<J.lo:=lt_of_le_of_ne hb.1 hn.1.symm
  have hhi:J.hi<I.hi:=lt_of_le_of_ne hb.2 hn.2
  have hs:J.scale≤I.scale:=Dyadic.scale_le_of_subset hsub
  have hL:=positive_grid_gap hs hlo
  have hR:=positive_grid_gap_right hs hhi
  have hlen:2*J.len≤I.len:=by
    rw [I.hi_eq_lo_add,J.hi_eq_lo_add] at *
    linarith [J.len_pos]
  have hpos:1≤(2:ℝ)^ℓ:=one_le_pow₀ (by norm_num)
  have hDil:J.dilate ((2:ℝ)^(ℓ+1))⊆I.dilate ((2:ℝ)^ℓ):=by
    apply ico_subset_of_bounds
    all_goals
      unfold Dyadic.center
      rw [pow_succ]
      have hscale':(2:ℝ)^ℓ*J.len≤(2:ℝ)^ℓ*(I.len/2):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hrest:=mul_le_mul_of_nonneg_left (by linarith : J.len≤I.len/2) (sub_nonneg.mpr hpos)
      rw [I.hi_eq_lo_add,J.hi_eq_lo_add] at hR
      nlinarith only [hL,hR,hrest,J.len_pos]
  exact hJ.2 (hDil.trans hI.1)

lemma same_scale_left_unique {I J:Dyadic}(h:I.scale=J.scale)(hlo:I.lo=J.lo):I=J:=by
  have hl:I.len=J.len:=by unfold Dyadic.len;rw [h]
  apply Dyadic.ext h
  unfold Dyadic.lo at hlo
  rw [←hl] at hlo
  exact_mod_cast (mul_right_cancel₀ I.len_ne_zero hlo)
lemma same_scale_right_unique {I J:Dyadic}(h:I.scale=J.scale)(hhi:I.hi=J.hi):I=J:=by
  have hl:I.len=J.len:=by unfold Dyadic.len;rw [h]
  apply same_scale_left_unique h
  rw [Dyadic.hi_eq_lo_add,Dyadic.hi_eq_lo_add,←hl] at hhi
  linarith

lemma nested_badLayer_scale_card {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}(A:Finset Dyadic)(I:Dyadic)(k:ℤ)
    (hI:badLayer F lam ℓ I)(hA:∀ J∈A,badLayer F lam ℓ J)
    (hsub:∀ J∈A,J.cell⊆I.cell)(hk:∀ J∈A,J.scale=k):
    A.card≤2:=by
  let U:=A.filter (fun J=>J.lo=I.lo)
  let V:=A.filter (fun J=>J.hi=I.hi)
  have he:U∪V=A:=by
    ext J
    simp only [U,V,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
    · intro h
      rcases badLayer_nested_boundary hI (hA J h) (hsub J h) with hl|hr
      · exact Or.inl ⟨h,hl⟩
      · exact Or.inr ⟨h,hr⟩
  have hU:U.card≤1:=by
    rw [Finset.card_le_one]
    intro J hJ K hK
    exact same_scale_left_unique ((hk J (mem_filter.mp hJ).1).trans (hk K (mem_filter.mp hK).1).symm)
      ((mem_filter.mp hJ).2.trans (mem_filter.mp hK).2.symm)
  have hV:V.card≤1:=by
    rw [Finset.card_le_one]
    intro J hJ K hK
    exact same_scale_right_unique ((hk J (mem_filter.mp hJ).1).trans (hk K (mem_filter.mp hK).1).symm)
      ((mem_filter.mp hJ).2.trans (mem_filter.mp hK).2.symm)
  rw [←he]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem nested_badLayer_length {F:Set ℝ}{lam:ℝ}{ℓ:ℕ}(A:Finset Dyadic)(I:Dyadic)
    (hI:badLayer F lam ℓ I)(hA:∀ J∈A,badLayer F lam ℓ J)
    (hsub:∀ J∈A,J.cell⊆I.cell):
    ∑ J∈A,J.len≤4*I.len:=by
  let K:=A.image Dyadic.scale
  let B (k:ℤ):=A.filter (fun J=>J.scale=k)
  have hk:∀ k∈K,k≤I.scale:=by
    intro k hk
    obtain ⟨J,hJ,rfl⟩:=mem_image.mp hk
    exact Dyadic.scale_le_of_subset (hsub J hJ)
  have hB (k:ℤ):∑ J∈B k,J.len≤2*(2:ℝ)^k:=by
    have hc:=nested_badLayer_scale_card (B k) I k hI (fun J hJ=>hA J (mem_filter.mp hJ).1)
      (fun J hJ=>hsub J (mem_filter.mp hJ).1) (fun J hJ=>(mem_filter.mp hJ).2)
    calc
      _=∑ J∈B k,(2:ℝ)^k:=by apply sum_congr rfl;intro J hJ;rw [Dyadic.len,(mem_filter.mp hJ).2]
      _=(B k).card*(2:ℝ)^k:=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  calc
    _=∑ k∈K,∑ J∈B k,J.len:=by symm;exact sum_fiberwise_of_maps_to (fun J hJ=>mem_image.mpr ⟨J,hJ,rfl⟩) _
    _≤∑ k∈K,2*(2:ℝ)^k:=sum_le_sum (fun k _=>hB k)
    _≤_:=by rw [←mul_sum];exact (mul_le_mul_of_nonneg_left (scale_sum_geometric K _ hk) (by norm_num)).trans_eq (by unfold Dyadic.len;ring)

end
end PlanarFourier.OST
