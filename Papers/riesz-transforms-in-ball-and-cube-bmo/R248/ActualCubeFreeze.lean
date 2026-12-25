import R248.ActualCubeDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual algebra of the transverse-radius freeze from §6. The arguments
are real coordinate quantities, regardless of the later angular receiver. -/
namespace R248.Actual
open Real Finset Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem sin_difference_bound (a b:ℝ):|Real.sin a-Real.sin b|≤ |a-b|:=by
  rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _≤(2*|Real.sin ((a-b)/2)|)*1:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _≤_:=by rw [mul_one];have H:=Real.abs_sin_le_abs (x:=(a-b)/2);rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H;linarith

theorem cube_transverse_freeze_geometry {d s₀ t:ℝ}
    (hd:256≤d) (h₀:|s₀-1|≤4/Real.sqrt d) (ht:|t|≤1):
    let s:=Real.sqrt (s₀^2+(3/d)*t^2)
    let z:=Real.sqrt 3*t/s
    let z₀:=Real.sqrt 3*t/s₀
    0<s₀ ∧ 0<s ∧ s₀≤s ∧ |s-s₀|≤3/d ∧
      |z-z₀|≤12/d ∧ |s-1|≤8/Real.sqrt d ∧ |z|≤ |z₀| ∧
      1≤Real.sqrt 3/s₀:=by
  dsimp only
  let s:=Real.sqrt (s₀^2+(3/d)*t^2)
  let z:=Real.sqrt 3*t/s
  let z₀:=Real.sqrt 3*t/s₀
  have hd0:0<d:=by linarith
  have hsd:16≤Real.sqrt d:=(Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hDev:4/Real.sqrt d≤1/4:=by apply (div_le_iff₀ (Real.sqrt_pos.2 hd0)).mpr;linarith
  have hlo:3/4≤s₀:=by linarith [(abs_le.mp (h₀.trans hDev)).1]
  have hhi:s₀≤5/4:=by linarith [(abs_le.mp (h₀.trans hDev)).2]
  have hp:0<s₀:=by linarith
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  have hs2:s^2=s₀^2+(3/d)*t^2:=Real.sq_sqrt (by positivity)
  have hs0:s₀≤s:=(Real.le_sqrt hp.le (by positivity)).mpr (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
  have ht2:t^2≤1:=by rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by norm_num)
  have hProd:0≤(s-s₀)*(s+s₀-1):=mul_nonneg (sub_nonneg.mpr hs0) (by linarith)
  have hDiff:0≤s-s₀:=sub_nonneg.mpr hs0
  have hD:s-s₀≤3/d:=by
    have hP:0≤3/d*(1-t^2):=mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hZ:|z-z₀|≤12/d:=by
    have hE:z-z₀=Real.sqrt 3*t*(s₀-s)/(s*s₀):=by
      unfold z z₀
      field_simp [hs.ne',hp.ne'];ring
    rw [hE,abs_div,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (mul_pos hs hp),
      abs_of_nonpos (by linarith : s₀-s≤0)]
    apply (div_le_iff₀ (mul_pos hs hp)).mpr
    have hS3:Real.sqrt 3≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have H1:Real.sqrt 3*|t|≤2:=by
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht).trans hS3
    have H2:Real.sqrt 3*|t| *  -(s₀-s)≤6/d:=by
      have HH:=mul_le_mul H1 (show -(s₀-s)≤3/d by linarith) (by linarith : 0≤-(s₀-s)) (by norm_num : 0≤(2:ℝ))
      exact HH.trans_eq (by ring)
    have H3:1/2≤s*s₀:=by
      have H:=mul_le_mul_of_nonneg_right hs0 hp.le
      nlinarith
    exact H2.trans (by rw [show 6/d=(12/d)*(1/2:ℝ) by ring];exact mul_le_mul_of_nonneg_left H3 (by positivity))
  have hD':|s-s₀|≤3/d:=by rw [abs_of_nonneg hDiff];exact hD
  have hTime:3/d≤4/Real.sqrt d:=by
    apply (div_le_div_iff₀ hd0 (Real.sqrt_pos.2 hd0)).2
    have H:=Real.sq_sqrt hd0.le
    nlinarith [mul_nonneg (Real.sqrt_nonneg d) (show 0≤4*Real.sqrt d-3 by linarith)]
  have hNear:|s-1|≤8/Real.sqrt d:=by
    have H:=abs_sub_le s s₀ 1
    rw [show 8/Real.sqrt d=4/Real.sqrt d+4/Real.sqrt d by ring]
    exact H.trans (add_le_add (hD'.trans hTime) h₀)
  have hAbs:|z|≤ |z₀|:=by
    unfold z z₀
    rw [abs_div,abs_div,abs_of_pos hs,abs_of_pos hp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp hs0
  have hRange:1≤Real.sqrt 3/s₀:=by
    apply (le_div_iff₀ hp).mpr
    have H:(5/4:ℝ)≤Real.sqrt 3:=(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hp,hs,hs0,hD',hZ,hNear,hAbs,hRange⟩

theorem freeze_sine_coefficients {K:ℕ} (wfreq:ℕ→ℝ) (a b:ℕ→ℝ)
    {A L Δz Δs z w:ℝ} (hA:0≤A) (hL:0≤L) (hΔz:0≤Δz) (hΔs:0≤Δs)
    (hz:|z-w|≤Δz) (hwfreq:∀ k∈range K,0≤wfreq k)
    (ha:∀ k∈range K,|a k-b k|≤L*(1+wfreq k)*Δs)
    (hb:∀ k∈range K,|b k|≤A):
    |(∑ k∈range K,a k*Real.sin (wfreq k*z))-(∑ k∈range K,b k*Real.sin (wfreq k*w))|≤
      L*Δs*(K+∑ k∈range K,wfreq k)+A*Δz*∑ k∈range K,wfreq k:=by
  rw [←Finset.sum_sub_distrib]
  have ht:∀ k∈range K, |a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)|≤
     L*(1+wfreq k)*Δs+A*wfreq k*Δz:=by
    intro k hk
    have H: a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)=
       (a k-b k)*Real.sin (wfreq k*z)+b k*(Real.sin (wfreq k*z)-Real.sin (wfreq k*w)):=by ring
    rw [H]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (ha k hk)
    · have H':|Real.sin (wfreq k*z)-Real.sin (wfreq k*w)|≤wfreq k*Δz:=by
        refine (sin_difference_bound _ _).trans ?_
        rw [←mul_sub,abs_mul,abs_of_nonneg (hwfreq k hk)]
        exact mul_le_mul_of_nonneg_left hz (hwfreq k hk)
      exact (mul_le_mul (hb k hk) H' (abs_nonneg _) hA).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  simp_rw [show ∀ k:ℕ,L*(1+wfreq k)*Δs+A*wfreq k*Δz=L*Δs*(1+wfreq k)+A*Δz*wfreq k from fun k=>by ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib]
  simp


theorem freeze_sine_coefficients_weighted {K:ℕ} (wfreq a b e:ℕ→ℝ)
    {A Δz z w:ℝ} (hA:0≤A) (hz:|z-w|≤Δz) (hf:∀ k∈range K,0≤wfreq k)
    (ha:∀ k∈range K,|a k-b k|≤e k) (hb:∀ k∈range K,|b k|≤A):
    |(∑ k∈range K,a k*Real.sin (wfreq k*z))-(∑ k∈range K,b k*Real.sin (wfreq k*w))|≤
      ∑ k∈range K,e k+A*Δz*∑ k∈range K,wfreq k:=by
  rw [←Finset.sum_sub_distrib]
  have ht:∀ k∈range K, |a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)|≤
     e k+A*wfreq k*Δz:=by
    intro k hk
    have H: a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)=
       (a k-b k)*Real.sin (wfreq k*z)+b k*(Real.sin (wfreq k*z)-Real.sin (wfreq k*w)):=by ring
    rw [H]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (ha k hk)
    · have H':|Real.sin (wfreq k*z)-Real.sin (wfreq k*w)|≤wfreq k*Δz:=by
        refine (sin_difference_bound _ _).trans ?_
        rw [←mul_sub,abs_mul,abs_of_nonneg (hf k hk)]
        exact mul_le_mul_of_nonneg_left hz (hf k hk)
      exact (mul_le_mul (hb k hk) H' (abs_nonneg _) hA).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  simp_rw [show ∀ k:ℕ,A*wfreq k*Δz=A*Δz*wfreq k from fun k=>by ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]

end
end R248.Actual
