import R324.ActualWeightedFiniteMaxL2
import R324.ActualSummedOffsetJumpL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_localized_tail_max_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>localizedTailOperator K S h (l i) f x))≤
      ENNReal.ofReal ((6000*offsetCost m A h*J)^2):=by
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
  have hAJ:(∫⁻x,finiteMaxSq (a x))≤8*ENNReal.ofReal ((64*C*J)^2):=
    (actual_complex_heat_monotone_max_L2 t ht hg.continuous.measurable hg.integrable hM).trans (mul_le_mul_left' hG _)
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
  have hPt:∀x,finiteMaxSq (fun i:Time N=>localizedTailOperator K S h (l i) f x)≤
      2*(finiteMaxSq (a x)+∑i,ENNReal.ofReal (‖b x i‖^2)):=by
    intro x
    simp_rw [←he]
    exact (finiteMaxSq_add (a x) (b x)).trans (mul_le_mul_left' (add_le_add_left (finiteMaxSq_le_square_sum (b x)) _) _)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((finiteMaxSq_measurable _ ha).add (Finset.univ.measurable_sum (fun i _=>hb i))),
    lintegral_add_left (finiteMaxSq_measurable _ ha),lintegral_finset_sum _ (fun i _=>hb i)]
  refine (mul_le_mul_left' (add_le_add hAJ hE) 2).trans ?_
  rw [←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (C*J)])
end
end R324
