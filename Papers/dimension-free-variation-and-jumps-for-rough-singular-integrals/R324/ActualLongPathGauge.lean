import R324.ActualDoubleLocalizedDecayL2
import R324.ActualDoubleLongRawMVJ
import R324.ActualBalancedSplit
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}
def longGaugeSq (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ≥0∞:=
  if kind=0 then finiteMaxSq a else
  if kind=1 then (finiteVariationPower a q)^(2/q) else
  ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞)
def longGauge (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ:=Real.sqrt (longGaugeSq kind q lam a).toReal
lemma longGaugeSq_finite (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q):
    longGaugeSq kind q lam a≠⊤:=by
  unfold longGaugeSq
  split_ifs
  · exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)) (finiteMaxSq_le_square_sum a)
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (finiteVariationPower_ne_top a q)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
lemma longGauge_measurable {X:Type*}[MeasurableSpace X](kind:Fin 3)(q lam:ℝ)
    (a:X→Time N→ℂ)(hm:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>longGauge kind q lam (a x)):=by
  unfold longGauge longGaugeSq
  refine Measurable.sqrt (Measurable.ennreal_toReal ?_)
  split_ifs
  · exact finiteMaxSq_measurable _ hm
  · exact (finiteVariationPower_measurable _ hm _).pow_const _
  · exact measurable_const.mul (jumpCount_ennreal_measurable _ hm _)
lemma longGauge_nonneg (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):0≤longGauge kind q lam a:=Real.sqrt_nonneg _
lemma longGauge_moment (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q){p:ℝ}(hp:0<p):
    ENNReal.ofReal ((longGauge kind q lam a)^p)=(longGaugeSq kind q lam a)^(p/2):=by
  unfold longGauge
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul ENNReal.toReal_nonneg,show (1/2:ℝ)*p=p/2 by ring,
    ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal (longGaugeSq_finite kind q lam a hq)]
lemma longGaugeSq_split (kind:Fin 3)(q lam:ℝ)(a b:Time N→ℂ)(hq:2<q):
    longGaugeSq kind q lam (fun i=>a i+b i)≤4*(longGaugeSq kind q (lam/2) a+longGaugeSq kind q (lam/2) b):=by
  unfold longGaugeSq
  split_ifs with h0 h1
  · exact (finiteMaxSq_add a b).trans (mul_le_mul_right' (by norm_num) _)
  · exact finiteVariationSquared_triangle_gate (fun i=>a i+b i) a b hq.le (fun i j=>by
      rw [show a j+b j-(a i+b i)=(a j-a i)+(b j-b i) by ring];exact norm_add_le _ _)
  · have h:=finiteJumpCount_add a b (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring] at h
    have hc:(finiteJumpCount (fun i=>a i+b i) lam:ℝ≥0∞)≤
      (finiteJumpCount a (lam/2):ℝ≥0∞)+(finiteJumpCount b (lam/2):ℝ≥0∞):=by exact_mod_cast h
    refine (mul_le_mul_left' hc _).trans_eq ?_
    rw [show ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2) by
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring]
    ring
lemma longGauge_split (kind:Fin 3)(q lam:ℝ)(a b:Time N→ℂ)(hq:2<q):
    longGauge kind q lam (fun i=>a i+b i)≤2*(longGauge kind q (lam/2) a+longGauge kind q (lam/2) b):=by
  let A:=longGaugeSq kind q (lam/2) a
  let B:=longGaugeSq kind q (lam/2) b
  have hA:A≠⊤:=longGaugeSq_finite _ _ _ _ hq
  have hB:B≠⊤:=longGaugeSq_finite _ _ _ _ hq
  have hF:4*(A+B)≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
  have hp:=ENNReal.toReal_mono hF (longGaugeSq_split kind q lam a b hq)
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hA hB] at hp
  norm_num at hp
  unfold longGauge
  change Real.sqrt _≤2*(Real.sqrt A.toReal+Real.sqrt B.toReal)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a:=A)),Real.sq_sqrt (ENNReal.toReal_nonneg (a:=B)),
      mul_nonneg (Real.sqrt_nonneg A.toReal) (Real.sqrt_nonneg B.toReal)]⟩
lemma localizedTailOperator_add_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    localizedTailOperator K S h l (f+g) x=localizedTailOperator K S h l f x+localizedTailOperator K S h l g x:=by
  unfold localizedTailOperator localizedAnnulusOperator dyadicAnnulusOperator
  simp_rw [heatDifference_add_bounded _ hf hg,shiftConvolution_add_plane _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) (hf.heatDifference _) (hg.heatDifference _)]
  rw [Finset.sum_add_distrib]
lemma doubleLocalizedTail_add_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    doubleLocalizedTail K S h l (f+g) x=doubleLocalizedTail K S h l f x+doubleLocalizedTail K S h l g x:=by
  rw [doubleLocalizedTail_original_eq hmK hK S h l (hf.add_plane hg),
    doubleLocalizedTail_original_eq hmK hK S h l hf,doubleLocalizedTail_original_eq hmK hK S h l hg,
    localizedTailOperator_add_bounded hmK hK S h l hf hg,localizedTailOperator_add_bounded hmK hK S (h-1) l hf hg]
  ring
end
end R324
