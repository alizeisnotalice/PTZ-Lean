import R411.LowerNorm
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def lineExponent (n : ℕ) (p : ℝ) : ℝ := ((n:ℝ)/p-1)/((n:ℝ)-1)
def netConst (n : ℕ) : ℝ := (n:ℝ)*4^n
def netThreshold (n : ℕ) : ℝ := netConst n*32^(n-1)
def netDelta (n N : ℕ) : ℝ := (netConst n/N)^(1/((n:ℝ)-1))
lemma netConst_pos {n : ℕ} (hn : 1≤n) : 0<netConst n := by unfold netConst; positivity
lemma netThreshold_pos {n : ℕ} (hn : 1≤n) : 0<netThreshold n := mul_pos (netConst_pos hn) (by positivity)
lemma netDelta_pos {n N : ℕ} (hn : 2≤n) (hN : 1≤N) : 0<netDelta n N :=
  Real.rpow_pos_of_pos (div_pos (netConst_pos (by omega)) (by positivity)) _
lemma netDelta_pow {n N : ℕ} (hn : 2≤n) (hN : 1≤N) : netDelta n N^(n-1)=netConst n/N := by
  have hn' : 0<((n:ℝ)-1) := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-1 by omega)
  have hNn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hbase := div_nonneg (netConst_pos (show 1≤n by omega)).le hNn.le
  unfold netDelta
  rw [← Real.rpow_natCast,← Real.rpow_mul hbase,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,one_div,inv_mul_cancel₀ (ne_of_gt hn'),Real.rpow_one]
lemma netDelta_small {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    netDelta n N≤1/32 := by
  have H := netDelta_pow hn hN
  have hd := netDelta_pos hn hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (netConst n/N:ℝ)≤(1/32:ℝ)^(n-1) := by
    apply (div_le_iff₀ hN0).2
    have hbig' := mul_le_mul_of_nonneg_right hbig (show 0≤(1/32:ℝ)^(n-1) by positivity)
    unfold netThreshold at hbig'
    rw [one_div,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (32:ℝ)≠0)),mul_one] at hbig'
    simpa only [one_div,inv_pow,mul_comm (N:ℝ)] using hbig'
  apply le_of_not_gt
  intro hbad
  have Hlt : (1/32:ℝ)^(n-1)<netDelta n N^(n-1) := pow_lt_pow_left₀ hbad (by norm_num) (by omega)
  exact (not_lt_of_ge (H.trans_le hN1)) Hlt
lemma netDelta_scaling {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (p : ℝ) :
    netDelta n N^(1-(n:ℝ)/p)=(netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold netDelta lineExponent
  rw [← Real.rpow_mul (div_nonneg (netConst_pos (by omega)).le hN0.le),
    show 1/((n:ℝ)-1)*(1-(n:ℝ)/p)=-(((n:ℝ)/p-1)/((n:ℝ)-1)) by ring,
    Real.div_rpow (netConst_pos (by omega)).le hN0.le,Real.rpow_neg hN0.le,div_inv_eq_mul]
def largeStrongConst (n : ℕ) (p : ℝ) : ℝ :=
  (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
    (netConst n)^(-lineExponent n p)
lemma largeStrongConst_pos {n : ℕ} (hn : 2≤n) (p : ℝ) : 0<largeStrongConst n p := by
  unfold largeStrongConst
  exact mul_pos (div_pos (mul_pos radialAmplitude_pos (Real.rpow_pos_of_pos (radialAnnulusVol_pos (by omega)) _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos _) _)))
    (Real.rpow_pos_of_pos (netConst_pos (by omega)) _)
lemma largeStrong_product {n N : ℕ} (hn : 2≤n) (hN : 1≤N) {p : ℝ} (hp : 0<p) :
    largeStrongConst n p*(N:ℝ)^(lineExponent n p)*
      ((3*netDelta n N)^(n/p:ℝ)*(unitBallVol n)^(1/p))=
         radialAmplitude*netDelta n N*(radialAnnulusVol n)^(1/p) := by
  have hd := netDelta_pos hn hN
  have hw := unitBallVol_pos n
  unfold largeStrongConst
  rw [Real.mul_rpow (by norm_num) hd.le,← mul_assoc,
    show (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
      (netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p) =
      (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
      ((netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p)) by ring,
    ← netDelta_scaling hn hN p]
  have hpow : netDelta n N^(1-(n:ℝ)/p)*netDelta n N^(n/p:ℝ)=netDelta n N := by
    rw [← Real.rpow_add hd,show 1-(n:ℝ)/p+(n:ℝ)/p=1 by ring,Real.rpow_one]
  let A := radialAmplitude*(radialAnnulusVol n)^(1/p)
  let B := (3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p)
  have hB : 0<B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hw _)
  change A/B*netDelta n N^(1-(n:ℝ)/p)*((3:ℝ)^(n/p:ℝ)*netDelta n N^(n/p:ℝ))*(unitBallVol n)^(1/p)=_
  calc _ = (A/B*B)*(netDelta n N^(1-(n:ℝ)/p)*netDelta n N^(n/p:ℝ)) := by unfold B; ring
       _ = A*netDelta n N := by rw [div_mul_cancel₀ _ (ne_of_gt hB),hpow]
       _ = _ := by unfold A; ring

lemma largeStrong_lower {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
      ∀ kind p,0<p→
        ENNReal.ofReal (largeStrongConst n p*(N:ℝ)^(lineExponent n p))*actualInputLp p (radialTest (n:=n) (netDelta n N))≤
        actualOutputLp p (actualFiniteMax kind V (radialTest (n:=n) (netDelta n N))) := by
  have hd := netDelta_pos hn hN
  obtain ⟨V,hcard,hv,hstrong,_⟩ := radialNet_strong_weak (show 1≤n by omega) hd (netDelta_small hn hN hbig)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [netDelta_pow hn hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_right (netConst_pos (show 1≤n by omega))).mp (by simpa [mul_comm] using H)
    exact_mod_cast Hreal
  refine ⟨V,⟨hc,hv⟩,?_⟩
  intro kind p hp
  rw [radialTest_inputLp hd hp,← ENNReal.ofReal_mul (mul_nonneg (largeStrongConst_pos hn p).le (Real.rpow_nonneg (by positivity) _)),
    largeStrong_product hn hN hp]
  exact hstrong kind p hp
def largeWeakConst (n : ℕ) : ℝ := largeStrongConst n 1/2
lemma largeWeakConst_pos {n : ℕ} (hn : 2≤n) : 0<largeWeakConst n := div_pos (largeStrongConst_pos hn _) (by norm_num)
lemma lineExponent_one {n : ℕ} (hn : 2≤n) : lineExponent n 1=1 := by
  unfold lineExponent
  rw [div_one,div_self]
  have H : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  linarith
theorem largeWeak_lower {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
      ∀ kind,ENNReal.ofReal (largeWeakConst n*(N:ℝ))*actualInputLp 1 (radialTest (n:=n) (netDelta n N))≤
        actualWeakL1 (actualFiniteMax kind V (radialTest (n:=n) (netDelta n N))) := by
  have hd := netDelta_pos hn hN
  obtain ⟨V,hcard,hv,_,hweak⟩ := radialNet_strong_weak (show 1≤n by omega) hd (netDelta_small hn hN hbig)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [netDelta_pow hn hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_right (netConst_pos (show 1≤n by omega))).mp (by simpa [mul_comm] using H)
    exact_mod_cast Hreal
  refine ⟨V,⟨hc,hv⟩,?_⟩
  intro kind
  rw [radialTest_inputLp hd (by norm_num : (0:ℝ)<1),← ENNReal.ofReal_mul
    (mul_nonneg (largeWeakConst_pos hn).le (by positivity))]
  apply (ENNReal.ofReal_le_ofReal ?_).trans (hweak kind)
  have H := largeStrong_product hn hN (by norm_num : (0:ℝ)<1)
  simp only [lineExponent_one hn,div_one,Real.rpow_one] at H
  unfold largeWeakConst
  simp only [div_one,Real.rpow_one]
  linarith only [H]

end
end R411
