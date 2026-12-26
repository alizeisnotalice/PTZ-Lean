import R324.ActualLocalizedTailDecayBounded
import R324.ActualVariationTransfer
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
lemma doubleLocalizedTail_original_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedTail K S h l f x=4*localizedTailOperator K S h l f x-localizedTailOperator K S (h-1) l f x:=by
  unfold doubleLocalizedTail doubleLocalizedTotal localizedTailOperator
  have he:∀j:ℤ,doubleLocalizedAnnulus K j h f x=4*localizedAnnulusOperator K j h f x-localizedAnnulusOperator K j (h-1) f x:=by
    intro j
    unfold doubleLocalizedAnnulus heatDoubleFactor localizedAnnulusOperator dyadicAnnulusOperator
    change actualAnnulusAt K ((2:ℝ)^j) ((fun y=>(4:ℂ)*heatDifference (j-h) f y)-heatDifference (j-h+1) f) x=_
    rw [annulus_input_sub_actual hmK hK _ ((hf.heatDifference _).const_mul_plane _) (hf.heatDifference _),
      actual_annulus_input_const_mul,show j-(h-1)=j-h+1 by ring]
    rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.mul_sum]
lemma finiteMaxSq_double_sub {N:ℕ}(a b:Time N→ℂ):
    finiteMaxSq (fun i=>4*a i-b i)≤32*(finiteMaxSq a+finiteMaxSq b):=by
  apply finiteMaxSq_le
  intro i
  have hh:‖4*a i-b i‖^2≤32*(‖a i‖^2+‖b i‖^2):=by
    have h:=norm_sub_le (4*a i) (b i)
    rw [norm_mul,show ‖(4:ℂ)‖=4 by norm_num] at h
    have h2:=pow_le_pow_left₀ (norm_nonneg _) h 2
    exact h2.trans (by nlinarith [sq_nonneg (4*‖a i‖-‖b i‖),sq_nonneg ‖b i‖])
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(32:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_left' (add_le_add (finiteMaxSq_ge a i) (finiteMaxSq_ge b i)) _
lemma finiteVariationSq_double_sub {N:ℕ}(a b:Time N→ℂ){q:ℝ}(hq:2≤q):
    (finiteVariationPower (fun i=>4*a i-b i) q)^(2/q)≤
      64*((finiteVariationPower a q)^(2/q)+(finiteVariationPower b q)^(2/q)):=by
  let u:=fun i=>(4:ℝ)•a i
  let v:=fun i=>-b i
  have hq0:0<q:=by linarith
  have hSub:∀i j:Time N,‖4*a j-b j-(4*a i-b i)‖≤‖u j-u i‖+‖v j-v i‖:=by
    intro i j
    unfold u v
    rw [Complex.real_smul,Complex.real_smul]
    norm_num
    rw [show 4*a j-b j-(4*a i-b i)=(4*a j-4*a i)+(-b j- -b i) by ring]
    simpa only [sub_neg_eq_add] using norm_add_le (4*a j-4*a i) (-b j- -b i)
  have h1:=finiteVariationSquared_triangle_gate (fun i=>4*a i-b i) u v hq hSub
  have hU:finiteVariationPower u q=ENNReal.ofReal ((4:ℝ)^q)*finiteVariationPower a q:=finiteVariationPower_smul a (by norm_num) hq0.le
  have hV:finiteVariationPower v q≤finiteVariationPower b q:=finiteVariationPower_norm_le v b hq0.le
    (fun i j=>by unfold v;rw [show -b j- -b i=-(b j-b i) by ring,norm_neg])
  refine h1.trans ?_
  rw [hU,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity),
    ←Real.rpow_mul (by norm_num:0≤(4:ℝ)),show q*(2/q)=2 by field_simp,Real.rpow_two]
  norm_num
  have hV':(finiteVariationPower v q)^(2/q)≤(finiteVariationPower b q)^(2/q):=ENNReal.rpow_le_rpow hV (by positivity)
  refine (mul_le_mul_left' (add_le_add_left hV' _) _).trans ?_
  calc
    _=64*(finiteVariationPower a q)^(2/q)+4*(finiteVariationPower b q)^(2/q):=by ring
    _≤64*(finiteVariationPower a q)^(2/q)+64*(finiteVariationPower b q)^(2/q):=add_le_add_left (mul_le_mul_right' (by norm_num) _) _
    _=_:=by ring
lemma finiteJumpCount_neg_actual {N:ℕ}(a:Time N→ℂ)(u:ℝ):finiteJumpCount (fun i=>-a i) u=finiteJumpCount a u:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold FiniteJumpFamily
  simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
lemma finiteJumpCount_double_sub {N:ℕ}(a b:Time N→ℂ)(lam:ℝ):
    finiteJumpCount (fun i=>4*a i-b i) lam≤finiteJumpCount a (lam/8)+finiteJumpCount b (lam/2):=by
  have h:=finiteJumpCount_add (fun i=>(4:ℝ)•a i) (fun i=>-b i) (lam/2) (lam/2)
  rw [finiteJumpCount_smul _ (by norm_num:0<(4:ℝ)),finiteJumpCount_neg_actual,show lam/2+lam/2=lam by ring,show lam/2/4=lam/8 by ring] at h
  simpa only [Complex.real_smul,Complex.ofReal_ofNat,sub_eq_add_neg] using h

def doubleLongDecayFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=(offsetFactor m h)^2+(offsetFactor m (h-1))^2
def doubleLongDecayC2 (q:ℝ):ℝ≥0∞:=64*ENNReal.ofReal ((6000*variationScale q)^2)
lemma doubleLongDecayFactor_finite (m:ℕ)(h:ℤ):doubleLongDecayFactor m h≠⊤:=
  ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (offsetFactor_finite _ _),ENNReal.pow_ne_top (offsetFactor_finite _ _)⟩
lemma doubleLongDecayFactor_ne_zero (m:ℕ)(h:ℤ):doubleLongDecayFactor m h≠0:=by
  unfold doubleLongDecayFactor
  exact ne_of_gt ((pos_of_ne_zero (pow_ne_zero _ (ne_of_gt (offsetFactor_positive _ _)))).trans_le le_self_add)

theorem actual_doubleLocalized_decay_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hf:BoundedData volume f):
    (∫⁻x,finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(2/q))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let a:=fun x i=>localizedTailOperator K S h (l i) f x
  let b:=fun x i=>localizedTailOperator K S (h-1) (l i) f x
  have hmA:∀i,Measurable (fun x=>a x i):=fun i=>localizedTailOperator_measurable_actual hmK hK S h (l i) hf.1
  have hmB:∀i,Measurable (fun x=>b x i):=fun i=>localizedTailOperator_measurable_actual hmK hK S (h-1) (l i) hf.1
  have he:∀x i,doubleLocalizedTail K S h (l i) f x=4*a x i-b x i:=fun x i=>doubleLocalizedTail_original_eq hmK hK S h (l i) hf x
  have hA:=actual_originalLocalized_L2_bounded hmK hK hZero m hLA hAtom S h l hl hq (by positivity:0<lam/8) hf
  have hB:=actual_originalLocalized_L2_bounded hmK hK hZero m hLA hAtom S (h-1) l hl hq (by positivity:0<lam/2) hf
  refine ⟨?_,?_,?_⟩
  · simp_rw [he]
    refine (lintegral_mono (fun x=>finiteMaxSq_double_sub (a x) (b x))).trans ?_
    rw [lintegral_const_mul _ ((finiteMaxSq_measurable _ hmA).add (finiteMaxSq_measurable _ hmB)),
      lintegral_add_left (finiteMaxSq_measurable _ hmA)]
    refine (mul_le_mul_left' (add_le_add hA.1 hB.1) _).trans ?_
    unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor
    calc
      _=32*ENNReal.ofReal ((6000*variationScale q)^2)*((offsetFactor m h)^2+(offsetFactor m (h-1))^2)*
           (∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by ring
      _≤_:=mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_right' (by norm_num) _) _) _
  · simp_rw [he]
    refine (lintegral_mono (fun x=>finiteVariationSq_double_sub (a x) (b x) hq.le)).trans ?_
    have hm1:Measurable (fun x=>(finiteVariationPower (a x) q)^(2/q)):=(finiteVariationPower_measurable _ hmA _).pow_const _
    have hm2:Measurable (fun x=>(finiteVariationPower (b x) q)^(2/q)):=(finiteVariationPower_measurable _ hmB _).pow_const _
    rw [lintegral_const_mul _ (hm1.add hm2),lintegral_add_left hm1]
    exact (mul_le_mul_left' (add_le_add hA.2.1 hB.2.1) _).trans_eq (by unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor;ring)
  · have hPt:∀x,ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
      64*(ENNReal.ofReal ((lam/8)^2)*(finiteJumpCount (a x) (lam/8):ℝ≥0∞))+
       4*(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)):=by
      intro x
      simp_rw [he]
      have hh:=finiteJumpCount_double_sub (a x) (b x) lam
      have hcast:(finiteJumpCount (fun i=>4*a x i-b x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (a x) (lam/8):ℝ≥0∞)+(finiteJumpCount (b x) (lam/2):ℝ≥0∞):=by exact_mod_cast hh
      refine (mul_le_mul_left' hcast _).trans_eq ?_
      have h1:ENNReal.ofReal (lam^2)=64*ENNReal.ofReal ((lam/8)^2):=by rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      have h2:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      rw [mul_add]
      congr 1
      · rw [h1];ring
      · rw [h2];ring
    have hm1:=jumpCount_ennreal_measurable _ hmA (lam/8)
    have hm2:=jumpCount_ennreal_measurable _ hmB (lam/2)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_add_left (measurable_const.mul (measurable_const.mul hm1)),lintegral_const_mul _ (measurable_const.mul hm1),
      lintegral_const_mul _ hm1,lintegral_const_mul _ (measurable_const.mul hm2),lintegral_const_mul _ hm2]
    refine (add_le_add (mul_le_mul_left' hA.2.2 _) (mul_le_mul_left' hB.2.2 _)).trans ?_
    unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor
    calc
      _≤64*(ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)))+
          64*(ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m (h-1))^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))):=
        add_le_add_left (mul_le_mul_right' (by norm_num) _) _
      _=_:=by ring
end
end R324
