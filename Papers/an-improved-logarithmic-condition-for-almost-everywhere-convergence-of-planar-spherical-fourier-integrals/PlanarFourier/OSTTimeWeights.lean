import PlanarFourier.OSTEnergyGeometry
import Mathlib.Analysis.PSeries
namespace PlanarFourier.OST
open Set Finset MeasureTheory Filter Real
open scoped ENNReal Classical BigOperators Topology
noncomputable section

def timeWeightReal (I:Dyadic)(N:ℕ)(x:ℝ):ℝ:=
  (1+|x-I.center|/I.len)^(-(N:ℝ))/I.len

def timeWeight (I:Dyadic)(N:ℕ)(x:ℝ):ℝ≥0∞:=ENNReal.ofReal (timeWeightReal I N x)

lemma timeWeightReal_nonneg (I:Dyadic)(N:ℕ)(x:ℝ):0≤timeWeightReal I N x:=by unfold timeWeightReal;exact div_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) I.len_pos.le)) _) I.len_pos.le
lemma timeWeight_measurable (I:Dyadic)(N:ℕ):Measurable (timeWeight I N):=by
  unfold timeWeight timeWeightReal
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.div_const
  exact nonneg_rpow_measurable
    (measurable_const.add ((continuous_abs.measurable.comp (measurable_id.sub_const _)).div_const _))
    (fun x=>add_nonneg zero_le_one (div_nonneg (abs_nonneg _) I.len_pos.le)) _

/-- Pointwise integral comparison for two true time intervals, used
to turn the Gram bound into an integral over a disjoint family. -/
lemma center_weight_le_local {I J:Dyadic}(h:J.len≤I.len)(N:ℕ){x:ℝ}(hx:x∈J.cell):
    (1+|J.center-I.center|/I.len)^(-(N:ℝ))/I.len≤
      (2:ℝ)^N*timeWeightReal I N x:=by
  have hJ : |x-J.center|≤J.len/2:=by
    rw [abs_le]
    change J.lo≤x∧x<J.hi at hx
    unfold Dyadic.center
    rw [J.hi_eq_lo_add] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hdist: |x-I.center|≤|J.center-I.center|+J.len/2:=by
    calc
      _≤|x-J.center|+|J.center-I.center|:=by
        rw [show x-I.center=(x-J.center)+(J.center-I.center) by ring]
        exact abs_add _ _
      _≤_:=by linarith
  have hbase : 1+|x-I.center|/I.len≤2*(1+|J.center-I.center|/I.len):=by
    have hi:=I.len_pos
    have hh:= (div_le_div_iff_of_pos_right hi).mpr hdist
    have hhJ:(J.len/2)/I.len≤1/2:= (div_le_iff₀ hi).mpr (by linarith)
    rw [add_div] at hh
    linarith [div_nonneg (abs_nonneg (J.center-I.center)) hi.le]
  have hxbase:0<1+|x-I.center|/I.len:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) I.len_pos.le)
  have hjbase:0≤1+|J.center-I.center|/I.len:=add_nonneg zero_le_one (div_nonneg (abs_nonneg _) I.len_pos.le)
  have hp:=Real.rpow_le_rpow_of_nonpos hxbase hbase (neg_nonpos.mpr (Nat.cast_nonneg N))
  rw [Real.mul_rpow (by norm_num) hjbase,Real.rpow_neg (by norm_num:(0:ℝ)≤2),Real.rpow_natCast] at hp
  have hpow:(2:ℝ)^N≠0:=by positivity
  have hp':(1+|J.center-I.center|/I.len)^(-(N:ℝ))≤
      (2:ℝ)^N*(1+|x-I.center|/I.len)^(-(N:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_left hp (pow_nonneg (by norm_num:(0:ℝ)≤2) N)
    rw [←mul_assoc,mul_inv_cancel₀ hpow,one_mul] at hh
    exact hh
  unfold timeWeightReal
  calc
    _≤((2:ℝ)^N*(1+|x-I.center|/I.len)^(-(N:ℝ)))/I.len:=
      div_le_div_of_nonneg_right hp' I.len_pos.le
    _=_:=by rw [mul_div_assoc]

def pSeriesWeight (N:ℕ)(k:ℕ):ℝ:=((k:ℝ)+1)^(-(N:ℝ))
def pSeriesConst (N:ℕ):ℝ:=∑' k:ℕ,pSeriesWeight N k

lemma pSeriesWeight_nonneg (N k:ℕ):0≤pSeriesWeight N k:=by unfold pSeriesWeight;positivity
lemma pSeriesConst_nonneg (N:ℕ):0≤pSeriesConst N:=tsum_nonneg (pSeriesWeight_nonneg N)
lemma pSeries_summable {N:ℕ}(h:1<N):Summable (pSeriesWeight N):=by
  unfold pSeriesWeight
  have hs:Summable (fun k:ℕ=>(k:ℝ)^(-(N:ℝ))):=
    (Real.summable_nat_rpow).mpr (by exact_mod_cast (show (-(N:ℤ))< -1 by omega))
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hs

lemma integer_weight_row {N:ℕ}(hN:1<N)(A:Finset ℤ)(j:ℤ):
    (∑ k∈A,(1+|(k:ℝ)-(j:ℝ)|)^(-(N:ℝ)))≤2*pSeriesConst N:=by
  classical
  let U:=A.filter (fun k=>k≤j)
  let V:=A.filter (fun k=>j<k)
  have hUV:U∪V=A:=by
    ext k
    simp only [U,V,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩);exact h;exact h
    · intro hk
      rcases le_or_gt k j with hj|hj
      · exact Or.inl ⟨hk,hj⟩
      · exact Or.inr ⟨hk,hj⟩
  have hD:Disjoint U V:=by apply Finset.disjoint_left.mpr;intro k hk hl;exact (not_lt_of_ge (mem_filter.mp hk).2) (mem_filter.mp hl).2
  let f (k:ℤ):ℕ:=(j-k).toNat
  let g (k:ℤ):ℕ:=(k-j).toNat
  have hf:Set.InjOn f (U:Set ℤ):=by
    intro k hk l hl he
    have h1:= (mem_filter.mp hk).2
    have h2:= (mem_filter.mp hl).2
    dsimp [f] at he;omega
  have hg:Set.InjOn g (V:Set ℤ):=by
    intro k hk l hl he
    have h1:= (mem_filter.mp hk).2
    have h2:= (mem_filter.mp hl).2
    dsimp [g] at he;omega
  have hU : ∑ k∈U,(1+|(k:ℝ)-(j:ℝ)|)^(-(N:ℝ))≤pSeriesConst N:=by
    calc
      _=∑ k∈U,pSeriesWeight N (f k):=by
        apply sum_congr rfl
        intro k hk
        have hkj:= (mem_filter.mp hk).2
        have hcast:(f k:ℝ)=(j:ℝ)-k:=by exact_mod_cast (show (f k:ℤ)=j-k by unfold f;omega)
        unfold pSeriesWeight
        rw [hcast,abs_of_nonpos (by exact_mod_cast (sub_nonpos.mpr hkj))]
        congr 1;ring
      _=∑ k∈U.image f,pSeriesWeight N k:=(sum_image (f:=pSeriesWeight N) hf).symm
      _≤_:= (pSeries_summable hN).sum_le_tsum _ (fun k _=>pSeriesWeight_nonneg N k)
  have hV : ∑ k∈V,(1+|(k:ℝ)-(j:ℝ)|)^(-(N:ℝ))≤pSeriesConst N:=by
    calc
      _=∑ k∈V,pSeriesWeight N (g k):=by
        apply sum_congr rfl
        intro k hk
        have hkj:= (mem_filter.mp hk).2
        have hcast:(g k:ℝ)=(k:ℝ)-j:=by exact_mod_cast (show (g k:ℤ)=k-j by unfold g;omega)
        unfold pSeriesWeight
        rw [hcast,abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hkj.le))]
        congr 1;ring
      _=∑ k∈V.image g,pSeriesWeight N k:=(sum_image (f:=pSeriesWeight N) hg).symm
      _≤_:=(pSeries_summable hN).sum_le_tsum _ (fun k _=>pSeriesWeight_nonneg N k)
  rw [←hUV,sum_union hD]
  linarith

lemma center_gap_eq {I J:Dyadic}(h:I.scale=J.scale):
    |I.center-J.center|/I.len=|(I.index:ℝ)-(J.index:ℝ)|:=by
  have hlen:I.len=J.len:=by unfold Dyadic.len;rw [h]
  unfold Dyadic.center Dyadic.lo
  rw [←hlen,show (I.index:ℝ)*I.len+I.len/2-((J.index:ℝ)*I.len+I.len/2)=
    ((I.index:ℝ)-(J.index:ℝ))*I.len by ring,abs_mul,abs_of_pos I.len_pos,
    mul_div_cancel_right₀ _ I.len_ne_zero]

lemma scale_sum_geometric (A:Finset ℤ)(k:ℤ)(h:∀ j∈A,j≤k):
    ∑ j∈A,(2:ℝ)^j≤2*(2:ℝ)^k:=by
  classical
  let f (j:ℤ):ℕ:=(k-j).toNat
  have hf:Set.InjOn f (A:Set ℤ):=by
    intro j hj i hi he
    have h1:=h j hj
    have h2:=h i hi
    dsimp [f] at he;omega
  have hs:Summable (fun j:ℕ=>(1/2:ℝ)^j):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    _=(2:ℝ)^k*(∑ j∈A,(1/2:ℝ)^(f j)):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have hcast:(f j:ℤ)=k-j:=Int.toNat_of_nonneg (sub_nonneg.mpr (h j hj))
      rw [show (1/2:ℝ)=2⁻¹ by norm_num,inv_pow,←zpow_natCast,←zpow_neg,
        ←zpow_add₀ (by norm_num:(2:ℝ)≠0),hcast]
      congr 1;ring
    _=(2:ℝ)^k*(∑ j∈A.image f,(1/2:ℝ)^j):=by rw [sum_image hf]
    _≤(2:ℝ)^k*(∑' j:ℕ,(1/2:ℝ)^j):=mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _=>by positivity)) (by positivity)
    _=_:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num;ring

end
end PlanarFourier.OST
