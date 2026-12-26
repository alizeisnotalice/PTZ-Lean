import R324.ActualWeightedFiniteVariationL2
import R324.ActualHeatVariationL2
import R324.ActualSummedOffsetJumpL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def variationScale (q:ℝ):ℝ:=1+(heatVarC2 q).toReal
lemma variationScale_pos (q:ℝ):0<variationScale q:=by unfold variationScale;positivity

theorem actual_localized_tail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*6000*offsetCost m A h*J)^2):=by
  let C:=offsetCost m A h
  have hC:0<C:=offsetCost_pos m hA h
  let g:=localizedTotalOperator K S h f
  have hg:FourierFunctionClass g:=hf.localizedTotal hmK hK S h
  let t:Time N→ℝ≥0:=fun i=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) h)
  let a:Plane→Time N→ℂ:=fun x i=>heatConvolution (t i) g x
  let b:Plane→Time N→ℂ:=fun x i=>localizedBoundaryOperator K S h (l i) f x
  obtain ⟨M,hM⟩:=hg.bounded
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ENNReal.ofReal ((64*C*J)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_left' hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:(∫⁻x,(finiteVariationPower (a x) q)^(2/q))≤8*heatVarC2 q*ENNReal.ofReal ((64*C*J)^2):=
    (actual_complex_heat_monotone_variation_L2 t ht hg.continuous.measurable hg.integrable hM hq).trans (mul_le_mul_left' hG _)
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_left' hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>ENNReal.ofReal (‖b x i‖^2)):=fun i=>((hf.localizedBoundary hmK hK S h (l i)).continuous.measurable.norm.pow_const 2).ennreal_ofReal
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  have hPt:∀x,(finiteVariationPower (fun i:Time N=>localizedTailOperator K S h (l i) f x) q)^(2/q)≤
      4*((finiteVariationPower (a x) q)^(2/q)+4*∑i,ENNReal.ofReal (‖b x i‖^2)):=by
    intro x
    have h:=finiteVariationSquared_triangle_gate (fun i=>localizedTailOperator K S h (l i) f x) (a x) (b x) hq.le
      (fun i j=>by change ‖localizedTailOperator K S h (l j) f x-localizedTailOperator K S h (l i) f x‖≤_;rw [←he x i,←he x j,show a x j+b x j-(a x i+b x i)=(a x j-a x i)+(b x j-b x i) by ring];exact norm_add_le _ _)
    exact h.trans (mul_le_mul_left' (add_le_add_left (finiteVariationSquared_le_square_sum (b x) hq.le) _) _)
  have hV:Measurable (fun x=>(finiteVariationPower (a x) q)^(2/q)):=(finiteVariationPower_measurable _ ha _).pow_const _
  have hB:Measurable (fun x=>∑i,ENNReal.ofReal (‖b x i‖^2)):=Finset.univ.measurable_sum (fun i _=>hb i)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hV.add (measurable_const.mul hB)),lintegral_add_left hV,
    lintegral_const_mul _ hB,lintegral_finset_sum _ (fun i _=>hb i)]
  refine (mul_le_mul_left' (add_le_add hAJ (mul_le_mul_left' hE 4)) 4).trans ?_
  rw [←ENNReal.ofReal_toReal (heatVarC2_ne_top hq),←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),
    ←ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  unfold variationScale
  have hX:0≤(heatVarC2 q).toReal:=ENNReal.toReal_nonneg
  have hC2:0≤(C*J)^2:=sq_nonneg _
  convert mul_le_mul_of_nonneg_right (show 4*(8*(heatVarC2 q).toReal*64^2+4*320^2)≤((1+(heatVarC2 q).toReal)*6000)^2 by
    nlinarith [sq_nonneg (heatVarC2 q).toReal]) hC2 using 1 <;> ring
end
end R324
