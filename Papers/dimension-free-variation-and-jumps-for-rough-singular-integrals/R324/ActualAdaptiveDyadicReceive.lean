import R324.ActualAdaptiveEnergy
import R324.ActualDyadicDecaySummation
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def adaptiveLevel (m:ℕ):ℝ:=((2:ℝ)⁻¹)^m/4
lemma adaptiveLevel_pos (m:ℕ):0<adaptiveLevel m:=by unfold adaptiveLevel;positivity
lemma adaptiveLevel_le (m:ℕ):adaptiveLevel m≤1/4:=by
  unfold adaptiveLevel
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
lemma adaptiveLevel_choose {d G:ℝ}(hd:0<d)(hG:0<G)(hD:d≤2*G):
    ∃m:ℕ,2*adaptiveLevel m*G<d∧d≤16*adaptiveLevel m*G:=by
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (d/G) (div_pos hd hG)
  have hk:k≥(-1:ℤ):=by
    by_contra h
    have hp:(2:ℝ)^k≤(2:ℝ)^(-2:ℤ):=zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hρ:d/G≤2:=(div_le_iff₀ hG).2 hD
    have hh:=mul_le_mul hp hρ (div_nonneg hd.le hG.le) (show 0≤(2:ℝ)^(-2:ℤ) by positivity)
    norm_num at hh
    linarith
  let m:ℕ:=(k+1).toNat
  have hm:(m:ℤ)=k+1:=Int.toNat_of_nonneg (by omega)
  have hC:(2:ℝ)^k*adaptiveLevel m=1/8:=by
    unfold adaptiveLevel
    rw [←mul_div_assoc,inv_pow,←zpow_natCast,←zpow_neg,←zpow_add₀ (by norm_num:(2:ℝ)≠0)]
    rw [hm,show k + -(k+1) = (-1:ℤ) by ring]
    norm_num
  have hp:0<(2:ℝ)^k:=by positivity
  have h1:G≤(2:ℝ)^k*d:=by
    have h:= (le_div_iff₀ hG).1 (show 1≤((2:ℝ)^k*d)/G from by simpa only [mul_div_assoc] using hk1)
    simpa using h
  have h2:(2:ℝ)^k*d<2*G:=(div_lt_iff₀ hG).1 (show ((2:ℝ)^k*d)/G<2 from by simpa only [mul_div_assoc] using hk2)
  refine ⟨m,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    calc
      _=G/4:=by rw [show (2:ℝ)^k*(2*adaptiveLevel m*G)=2*((2:ℝ)^k*adaptiveLevel m)*G by ring,hC];ring
      _<G:=by linarith
      _≤_:=h1
  · apply le_of_mul_le_mul_left _ hp
    calc
      _≤2*G:=h2.le
      _=(2:ℝ)^k*(16*adaptiveLevel m*G):=by rw [show (2:ℝ)^k*(16*adaptiveLevel m*G)=16*((2:ℝ)^k*adaptiveLevel m)*G by ring,hC];ring

/-- Each nonzero literal disjoint increment is received by one relative
dyadic stopping scale and a reset inside that interval. The reset
amplitude pays d/32; relative level pays d/(16 G_t). -/
lemma adaptive_dyadic_receive (a:ℕ→ℝ){s t:ℕ}(hst:s<t)(hd:0 < |a t-a s|):
    ∃m j:ℕ,s<j∧j≤t∧|a t-a s| ≤ 32*|a j-adaptiveHeld a (adaptiveLevel m) (j-1)|∧
      |a t-a s| ≤ 16*adaptiveLevel m*runningAbsMax a t∧
      adaptiveLevel m*runningAbsMax a j < |a j-adaptiveHeld a (adaptiveLevel m) (j-1)|:=by
  have hD:|a t-a s| ≤ 2*runningAbsMax a t:=(abs_sub _ _).trans (by
    linarith only [runningAbsMax_ge a hst.le,runningAbsMax_ge a (le_refl t)])
  have hG:0<runningAbsMax a t:=by linarith
  obtain ⟨m,hm1,hm2⟩:=adaptiveLevel_choose hd hG hD
  obtain ⟨j,hjs,hjt,hGJ,hReset⟩:=adaptive_jump_receive a (adaptiveLevel_pos m) (adaptiveLevel_le m) hst hm1
  have hB:adaptiveLevel m*(runningAbsMax a t/2)≤adaptiveLevel m*runningAbsMax a j:=
    mul_le_mul_of_nonneg_left hGJ (adaptiveLevel_pos m).le
  exact ⟨m,j,hjs,hjt,by linarith only [hm2,hB,hReset],hm2,hReset⟩

lemma adaptive_dyadic_receive_q (a:ℕ→ℝ){q:ℝ}(hq:2<q){s t T:ℕ}(hst:s<t)(htT:t≤T)
    (hd:0 < |a t-a s|):
    ∃m j:ℕ,s<j∧j≤t∧
      |a t-a s|^q≤1024*((16*runningAbsMax a T)^(q-2))*((adaptiveLevel m)^(q-2))*adaptiveResetSquare a (adaptiveLevel m) j:=by
  obtain ⟨m,j,hjs,hjt,hR,hM,hReset⟩:=adaptive_dyadic_receive a hst hd
  refine ⟨m,j,hjs,hjt,?_⟩
  have hM':|a t-a s| ≤ 16*runningAbsMax a T*adaptiveLevel m:=by
    refine hM.trans ?_
    calc
      _≤16*adaptiveLevel m*runningAbsMax a T:=mul_le_mul_of_nonneg_left (runningAbsMax_mono a htT) (by unfold adaptiveLevel;positivity)
      _=_:=by ring
  have hD:|a t-a s|^2≤1024*(adaptiveResetSquare a (adaptiveLevel m) j):=by
    unfold adaptiveResetSquare
    rw [if_neg (by omega),if_pos hReset]
    have h:=pow_le_pow_left₀ (abs_nonneg _) hR 2
    rw [mul_pow,sq_abs (a j-adaptiveHeld a (adaptiveLevel m) (j-1))] at h
    norm_num at h ⊢
    exact h
  have hP:|a t-a s|^(q-2)≤(16*runningAbsMax a T)^(q-2)*(adaptiveLevel m)^(q-2):=by
    have h:=Real.rpow_le_rpow hd.le hM' (show 0≤q-2 by linarith)
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (runningAbsMax_nonneg a T)) (adaptiveLevel_pos m).le] at h
    exact h
  calc
    _=|a t-a s|^2*|a t-a s|^(q-2):=by
      rw [←Real.rpow_natCast,←Real.rpow_add hd]
      congr 1
      push_cast
      ring
    _≤_:= (mul_le_mul hD hP (Real.rpow_nonneg hd.le _) (mul_nonneg (by norm_num) (adaptiveResetSquare_nonneg _ _ _))).trans_eq (by ring)
end
end R324
