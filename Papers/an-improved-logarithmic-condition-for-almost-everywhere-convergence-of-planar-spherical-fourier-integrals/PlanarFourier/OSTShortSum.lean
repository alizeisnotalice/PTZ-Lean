import PlanarFourier.OSTTreeSpatialRows
import Mathlib.Analysis.SpecificLimits.Basic
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma dyadic_geometric_prefix (K:Finset ℤ)(m j:ℤ)(hm:∀k∈K,k≤m):
    ∑ k∈K,(((2:ℝ)^k)/((2:ℝ)^j))^2≤(4/3:ℝ)*(((2:ℝ)^m)/((2:ℝ)^j))^2:=by
  let f:ℤ→ℕ:=fun k=>(m-k).toNat
  have hf:∀k∈K,(f k:ℤ)=m-k:=fun k hk=>Int.toNat_of_nonneg (sub_nonneg.mpr (hm k hk))
  have hinj:Set.InjOn f K:=by
    intro k hk l hl h
    have H: (f k:ℤ)=(f l:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) h
    rw [hf k hk,hf l hl] at H
    omega
  have hEq:∀k∈K,(((2:ℝ)^k)/((2:ℝ)^j))^2=
      (((2:ℝ)^m)/((2:ℝ)^j))^2*(1/4:ℝ)^(f k):=by
    intro k hk
    have hk':k=m-(f k:ℤ):=by rw [hf k hk];ring
    conv_lhs=> rw [hk']
    rw [sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_natCast]
    rw [show (2:ℝ)^m*((2:ℝ)^f k)⁻¹/(2:ℝ)^j=
      ((2:ℝ)^m/(2:ℝ)^j)*((2:ℝ)^f k)⁻¹ by ring,mul_pow]
    have H:(((2:ℝ)^f k)⁻¹)^2=(1/4:ℝ)^(f k):=by
      rw [inv_pow,←pow_mul,Nat.mul_comm,pow_mul,←inv_pow]
      norm_num
    rw [H]
  calc
    _=∑k∈K,(((2:ℝ)^m)/((2:ℝ)^j))^2*(1/4:ℝ)^(f k):=Finset.sum_congr rfl hEq
    _=(((2:ℝ)^m)/((2:ℝ)^j))^2*∑k∈K,(1/4:ℝ)^(f k):=(Finset.mul_sum ..).symm
    _=(((2:ℝ)^m)/((2:ℝ)^j))^2*∑n∈K.image f,(1/4:ℝ)^n:=by rw [Finset.sum_image hinj]
    _≤(((2:ℝ)^m)/((2:ℝ)^j))^2*∑'n:ℕ,(1/4:ℝ)^n:=
      mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun _ _=>by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))) (by positivity)
    _=_:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];ring

lemma tileShort_scalar {ρ:TreeClass}{B:Finset (MultiTile ρ)}{J:Dyadic}
    (hJ:localGridCell B J){P:MultiTile ρ}(hP:P∈B)(hshort:P.time.scale≤J.scale+7)
    {q r:ℝ}(hqr:q.HolderConjugate r):
    P.time.len^(1/q)*J.len^(1/r)*packetWeight 8 P.time.len J.center P.time.center≤
      2048*J.len*(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center:=by
  let L:=P.time.len
  let D:=J.len
  have hL:0<L:=P.time.len_pos
  have hD:0<D:=J.len_pos
  have hshort':L≤128*D:=by
    change (2:ℝ)^P.time.scale≤128*(2:ℝ)^J.scale
    have H: (2:ℝ)^P.time.scale≤(2:ℝ)^(J.scale+7):=
      (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hshort
    simpa [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(7:ℤ)=128 by norm_num,mul_comm] using H
  have hR:0<L/D:=by positivity
  have h128:L/D≤128:=(div_le_iff₀ hD).mpr hshort'
  have hq0:=hqr.pos
  have hqin:1/q≤1:=(div_le_one₀ hq0).mpr hqr.lt.le
  have hexp:1/q+1/r=1:=by simpa only [one_div] using hqr.inv_add_inv_eq_one
  have hfact:L^(1/q)*D^(1/r)=D*(L/D)^(1/q):=by
    rw [Real.div_rpow hL.le hD.le]
    have H:D^(1/q)*D^(1/r)=D:=by rw [←Real.rpow_add hD,hexp,Real.rpow_one]
    have hdiv:D/D^(1/q)=D^(1/r):=(div_eq_iff (Real.rpow_pos_of_pos hD _).ne').mpr (by simpa [mul_comm] using H.symm)
    calc
      _=L^(1/q)*(D/D^(1/q)):=by rw [hdiv]
      _=_:=by ring
  have hrp:(L/D)^(1/q)≤128:=by
    rcases le_total (L/D) 1 with h|h
    · exact (Real.rpow_le_one hR.le h (one_div_nonneg.mpr hq0.le)).trans (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le h hqin).trans (by simpa using h128)
  have hp0:=packetWeight_nonneg 4 hL J.center P.time.center
  have hweight:packetWeight 8 L J.center P.time.center≤16*(L/D)^2*packetWeight 4 L J.center P.time.center:=by
    rcases le_total L D with h|h
    · have H:=smallTile_weight_split hJ hP h
      refine H.trans ?_
      have hrat:L/D≤1:=(div_le_one₀ hD).mpr h
      have h4:(L/D)^4≤(L/D)^2:=by
        nlinarith [sq_nonneg (L/D),mul_nonneg (sq_nonneg (L/D))
          (sub_nonneg.mpr (show (L/D)^2≤1 by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hrat)]))]
      have h2:(2*L/D)^4≤16*(L/D)^2:=by
        rw [show 2*L/D=2*(L/D) by ring,mul_pow];norm_num;linarith
      exact mul_le_mul_of_nonneg_right h2 hp0
    · have hrat:1≤L/D:=(one_le_div₀ hD).mpr h
      have hB:1≤1+|P.time.center-J.center|/L:=le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hL.le)
      have H:packetWeight 8 L J.center P.time.center≤packetWeight 4 L J.center P.time.center:=by
        unfold packetWeight
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hB (by norm_num))
      refine H.trans ?_
      have hh:1≤16*(L/D)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hrat) hR.le]
      exact le_mul_of_one_le_left hp0 hh
  rw [hfact]
  have hp8:=packetWeight_nonneg 8 hL J.center P.time.center
  calc
    _≤D*128*packetWeight 8 L J.center P.time.center:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hD.le) hp8
    _≤D*128*(16*(L/D)^2*packetWeight 4 L J.center P.time.center):=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _=_:=by ring

def shortTiles {ρ:TreeClass}(B:Finset (MultiTile ρ))(J:Dyadic):Finset (MultiTile ρ):=
  B.filter (fun P=>P.time.scale≤J.scale+7)
def shortGeometryBudget (T:TreeTop)(J:Dyadic):ℝ:=
  J.len*(min 1 (T.len/J.len))^2

lemma shortTile_row_total {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(hJ:localGridCell B J):
    ∑P∈shortTiles B J,(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center≤
      (2:ℝ)^18*(4/3)*weightMass 4*(min 1 (T.len/J.len))^2:=by
  let A:=shortTiles B J
  let K:=A.image (fun P=>P.time.scale)
  let m:=min T.time.scale (J.scale+7)
  have hM:∀k∈K,k≤m:=by
    intro k hk
    obtain ⟨P,hp,rfl⟩:=Finset.mem_image.mp hk
    refine le_min (Dyadic.scale_le_of_subset (mem_fullTree.mp (hB (mem_filter.mp hp).1)).2.1)
      (mem_filter.mp hp).2
  have hEq:∑P∈A,(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center=
      ∑k∈K, ( ((2:ℝ)^k)/J.len)^2*
        ∑P∈A.filter (fun P=>P.time.scale=k),packetWeight 4 ((2:ℝ)^k) J.center P.time.center:=by
    have hmap:∀P∈A,P.time.scale∈K:=fun P hP=>Finset.mem_image_of_mem (fun Q:MultiTile ρ=>Q.time.scale) hP
    rw [←Finset.sum_fiberwise_of_maps_to hmap
      (fun P:MultiTile ρ=>(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center)]
    refine Finset.sum_congr rfl (fun k hk=>?_ )
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P hp=>?_ )
    rw [Dyadic.len,(mem_filter.mp hp).2]
  have hA:A⊆fullTree S T:=fun P hp=>hB (mem_filter.mp hp).1
  have hh:∀k∈K,(∑ P∈A.filter (fun P=>P.time.scale=k),packetWeight 4 ((2:ℝ)^k) J.center P.time.center)≤
      (2:ℝ)^4*weightMass 4:=fun k _=>tree_time_weight_row k J.center hsep hA
  have hgeom:=dyadic_geometric_prefix K m J.scale hM
  have hpow:(((2:ℝ)^m)/J.len)^2≤(2:ℝ)^14*(min 1 (T.len/J.len))^2:=by
    have hL:0<J.len:=J.len_pos
    have h0:0<T.len:=T.len_pos
    have hI:(2:ℝ)^m≤T.len:=by
      exact (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (min_le_left _ _)
    have hII:(2:ℝ)^m≤128*J.len:=by
      have H: (2:ℝ)^m≤(2:ℝ)^(J.scale+7):=(zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (min_le_right _ _)
      rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(7:ℤ)=128 by norm_num] at H
      simpa [Dyadic.len,mul_comm] using H
    have H:(2:ℝ)^m/J.len≤128*min 1 (T.len/J.len):=by
      rcases le_total (T.len/J.len) 1 with h|h
      · rw [min_eq_right h]
        exact (div_le_div_of_nonneg_right hI hL.le).trans (by nlinarith [show 0≤T.len/J.len by positivity])
      · rw [min_eq_left h,mul_one];exact (div_le_iff₀ hL).mpr hII
    have :=pow_le_pow_left₀ (by positivity:0≤(2:ℝ)^m/J.len) H 2
    convert this using 1 <;> ring
  calc
    _=∑k∈K,(((2:ℝ)^k)/J.len)^2*∑P∈A.filter (fun P=>P.time.scale=k),packetWeight 4 ((2:ℝ)^k) J.center P.time.center:=hEq
    _≤∑k∈K,(((2:ℝ)^k)/J.len)^2*((2:ℝ)^4*weightMass 4):=
      Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left (hh k hk) (by positivity))
    _=(∑k∈K,(((2:ℝ)^k)/J.len)^2)*((2:ℝ)^4*weightMass 4):=(Finset.sum_mul ..).symm
    _≤((4/3:ℝ)*(((2:ℝ)^m)/J.len)^2)*((2:ℝ)^4*weightMass 4):=
      mul_le_mul_of_nonneg_right hgeom (by (have hw:=weightMass_nonneg 4; positivity))
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num:0≤(4/3:ℝ)))
        (show 0≤(2:ℝ)^4*weightMass 4 by (have hw:=weightMass_nonneg 4; positivity))
      convert H using 1 <;> ring

end
end PlanarFourier.OST
