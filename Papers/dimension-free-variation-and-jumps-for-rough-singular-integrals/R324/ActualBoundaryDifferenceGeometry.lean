import R324.ActualGaussianDensityReceiver
import R324.ActualHeatDoubleFactor
namespace R324
open MeasureTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def boundarySmallPair (j l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  (if l≤j then heatSmallPair 0 j f x else 0)-heatConvolution (heatScale l) (heatSmallPair 0 j f) x
def scaleRatio (k:ℤ):ℝ≥0:=(4:ℝ≥0)^k
lemma heatScale_ratio (j l:ℤ):heatScale j=scaleRatio (j-l)*heatScale l:=by
  unfold heatScale scaleRatio
  have he:(2:ℝ≥0)^j=(2:ℝ≥0)^(j-l)*(2:ℝ≥0)^l:=by rw [←zpow_add₀ (by norm_num:(2:ℝ≥0)≠0)];congr 1;ring
  rw [he,mul_pow]
  congr 1
  calc
    _=((2:ℝ≥0)^(j-l))^((2:ℕ):ℤ):=by rw [zpow_natCast]
    _=(2:ℝ≥0)^((j-l)*2):=by rw [zpow_mul,zpow_natCast];rfl
    _=(2:ℝ≥0)^(2*(j-l)):=by congr 1;ring
    _=((2:ℝ≥0)^(2:ℤ))^(j-l):=by rw [zpow_mul]
    _=_:=by norm_num
lemma boundarySmallPair_expansion (j l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    boundarySmallPair j l f x=
      if l≤j then
        (heatConvolution (heatScale j/2) f x-heatConvolution (heatScale j/2+heatScale l) f x)-
        (heatConvolution (heatScale j) f x-heatConvolution (heatScale j+heatScale l) f x)
      else heatConvolution (heatScale l+heatScale j) f x-heatConvolution (heatScale l+heatScale j/2) f x:=by
  unfold boundarySmallPair heatSmallPair heatPairDifference
  change (if l≤j then heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j) f x-
        heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j) f x else 0)-
      heatConvolution (heatScale l)
        (heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j) f) x=_
  rw [heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _)]
  simp_rw [actual_heat_semigroup _ _ hf.1 hf.2.2.choose_spec.2]
  norm_num
  have h1:(2:ℝ≥0)⁻¹*heatScale j=heatScale j/2:=by apply NNReal.eq;push_cast;ring
  rw [h1]
  split_ifs
  · rw [add_comm (heatScale j/2) (heatScale l),add_comm (heatScale j) (heatScale l)]
    ring
  · ring

def boundaryHeatA (k:ℤ)(j:ℤ):ℝ≥0:=
  if 0≤k then 2*(heatScale j/2+scaleRatio (-k)*heatScale j)
  else 2*(scaleRatio (-k)*heatScale j+heatScale j)
def boundaryHeatB (k:ℤ)(j:ℤ):ℝ≥0:=
  2*(heatScale j+scaleRatio (-k)*heatScale j)
def boundaryGeom (k:ℤ):ℝ≥0∞:=ENNReal.ofReal ((4:ℝ)^(-((Int.natAbs k):ℤ)))
lemma boundaryHeatA_mono (k:ℤ):Monotone (boundaryHeatA k):=by
  intro i j hij
  unfold boundaryHeatA
  split_ifs
  · exact mul_le_mul_left' (add_le_add (div_le_div_of_nonneg_right (heatScale_mono hij) (by norm_num)) (mul_le_mul_left' (heatScale_mono hij) _)) _
  · exact mul_le_mul_left' (add_le_add (mul_le_mul_left' (heatScale_mono hij) _) (heatScale_mono hij)) _
lemma boundaryHeatB_mono (k:ℤ):Monotone (boundaryHeatB k):=by
  intro i j hij
  unfold boundaryHeatB
  exact mul_le_mul_left' (add_le_add (heatScale_mono hij) (mul_le_mul_left' (heatScale_mono hij) _)) _
/-- Actual localized boundary heat kernel pointwise majorant. For fixed
relative integer k=j-l, a positive vector family at monotone times and
geometric payment 4^{-abs k}. This is a genuine physical estimate. -/
theorem actual_boundarySmallPair_majorant (j l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    ENNReal.ofReal ‖boundarySmallPair j l f x‖≤12*boundaryGeom (j-l)*
      (positiveHeat (boundaryHeatA (j-l) j) (fun y=>ENNReal.ofReal ‖f y‖) x+
       positiveHeat (boundaryHeatB (j-l) j) (fun y=>ENNReal.ofReal ‖f y‖) x):=by
  let a:=heatScale j
  let b:=heatScale l
  let k:=j-l
  let F:=fun y=>ENNReal.ofReal ‖f y‖
  have ha:0<a:=heatScale_pos j
  have hb:0<b:=heatScale_pos l
  have hBa:b=scaleRatio (-k)*a:=by unfold a b k;rw [show -(j-l)=l-j by ring];exact heatScale_ratio l j
  have haB:a=scaleRatio k*b:=heatScale_ratio j l
  rw [boundarySmallPair_expansion j l hf]
  by_cases h:l≤j
  · have hk:0≤k:=by unfold k;omega
    rw [if_pos h]
    change ENNReal.ofReal ‖(heatConvolution (a/2) f x-heatConvolution (a/2+b) f x)-
      (heatConvolution a f x-heatConvolution (a+b) f x)‖≤_
    have h1:=actual_heat_variance_difference_majorant (u:=a/2) (v:=a/2+b) (by positivity) le_self_add hf x
    have h2:=actual_heat_variance_difference_majorant (u:=a) (v:=a+b) ha le_self_add hf x
    have hRatio:((b:ℝ)/(a:ℝ))=(4:ℝ)^(-k):=by
      rw [hBa]
      unfold scaleRatio
      push_cast
      exact mul_div_cancel_right₀ _ (ne_of_gt (show 0<(a:ℝ) by exact_mod_cast ha))
    have hG:boundaryGeom k=ENNReal.ofReal ((4:ℝ)^(-k)):=by
      unfold boundaryGeom
      rw [Int.natAbs_of_nonneg hk]
    have he1:6*(((((a/2+b):ℝ≥0):ℝ)-((a/2:ℝ≥0):ℝ))/((a/2:ℝ≥0):ℝ))=12*((4:ℝ)^(-k)):=by
      push_cast
      rw [←hRatio]
      field_simp [ne_of_gt (show 0<(a:ℝ) by exact_mod_cast ha)] <;> ring
    have he2:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))=6*((4:ℝ)^(-k)):=by push_cast;rw [←hRatio];ring
    have hA:boundaryHeatA k j=2*(a/2+b):=by unfold boundaryHeatA;rw [if_pos hk,←hBa]
    have hB:boundaryHeatB k j=2*(a+b):=by unfold boundaryHeatB;rw [←hBa]
    have h1':ENNReal.ofReal ‖heatConvolution (a/2) f x-heatConvolution (a/2+b) f x‖≤12*boundaryGeom k*positiveHeat (boundaryHeatA k j) F x:=by
      unfold F
      rw [hA,hG,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
      convert h1 using 2
      congr 1
      linarith only [he1]
    have h2':ENNReal.ofReal ‖heatConvolution a f x-heatConvolution (a+b) f x‖≤12*boundaryGeom k*positiveHeat (boundaryHeatB k j) F x:=by
      unfold F
      rw [hB,hG,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
      refine h2.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      have hE:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))=6*((4:ℝ)^(-k)):=he2
      have hH:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))≤12*((4:ℝ)^(-k)):=by
        rw [hE]
        nlinarith [zpow_pos (by norm_num:0<(4:ℝ)) (-k)]
      simpa [mul_div_assoc] using hH
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add h1' h2').trans_eq (by ring)
  · have hk:k<0:=by unfold k;omega
    rw [if_neg h,norm_sub_rev]
    change ENNReal.ofReal ‖heatConvolution (b+a/2) f x-heatConvolution (b+a) f x‖≤_
    have h1:=actual_heat_variance_difference_majorant (u:=b+a/2) (v:=b+a) (by positivity)
      (add_le_add_left (by apply div_le_self <;> norm_num) _) hf x
    have hG:boundaryGeom k=ENNReal.ofReal ((4:ℝ)^k):=by
      unfold boundaryGeom
      have he:-((Int.natAbs k):ℤ)=k:=by omega
      rw [he]
    have hA:boundaryHeatA k j=2*(b+a):=by unfold boundaryHeatA;rw [if_neg (not_le_of_gt hk),←hBa]
    have hRatio:(a:ℝ)/(b:ℝ)=(4:ℝ)^k:=by
      rw [haB]
      unfold scaleRatio
      push_cast
      exact mul_div_cancel_right₀ _ (ne_of_gt (show 0<(b:ℝ) by exact_mod_cast hb))
    rw [hG,hA,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
    refine h1.trans ((mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _).trans (mul_le_mul_left' le_self_add _))
    have hbR:0<(b:ℝ):=by exact_mod_cast hb
    have haR:0<(a:ℝ):=by exact_mod_cast ha
    push_cast
    rw [←hRatio]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity:0<(b:ℝ)+(a:ℝ)/2)).2
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    apply (le_div_iff₀ hbR).2
    nlinarith only [mul_nonneg hbR.le haR.le,sq_nonneg (a:ℝ)]
end
end R324
