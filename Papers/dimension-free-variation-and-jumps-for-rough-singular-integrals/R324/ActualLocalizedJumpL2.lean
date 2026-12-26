import R324.ActualLocalizedL2Budgets
import R324.ActualComplexHeatJump
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_positive (m:ℕ)(h:ℤ):0<offsetFactor m h:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_pos.mpr (by positivity)
  · exact zero_lt_one
  · exact pos_iff_ne_zero.mpr (mul_ne_zero (by positivity) (ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos qReal_pos _))))
lemma offsetFactor_finite (m:ℕ)(h:ℤ):offsetFactor m h≠⊤:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top

def offsetCost (m:ℕ)(A:ℝ)(h:ℤ):ℝ:=A*(offsetFactor m h).toReal
lemma offsetCost_pos (m:ℕ){A:ℝ}(hA:0<A)(h:ℤ):0<offsetCost m A h:=
  mul_pos hA (ENNReal.toReal_pos (ne_of_gt (offsetFactor_positive _ _)) (offsetFactor_finite _ _))
lemma offsetCost_ofReal (m:ℕ){A:ℝ}(hA:0≤A)(h:ℤ):ENNReal.ofReal (offsetCost m A h)=ENNReal.ofReal A*offsetFactor m h:=by
  unfold offsetCost
  rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal (offsetFactor_finite _ _)]

theorem actual_localized_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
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
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ENNReal.ofReal ((128*C*J/2)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_left' hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:=actual_complex_heat_sequence_jump_L2 t ht hg.continuous.measurable hg.integrable hM
    (lam:=lam/2) (J:=128*C*J) (by positivity) (by positivity) hG
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_left' hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>b x i):=fun i=>(hf.localizedBoundary hmK hK S h (l i)).continuous.measurable
  have hP:=actual_jump_L2_perturbation volume a b ha hb (lam:=lam/2) (by positivity)
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  simp_rw [he,show 2*(lam/2)=lam by ring] at hP
  have hL:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hL,mul_assoc]
  refine (mul_le_mul_left' hP 4).trans ?_
  refine (mul_le_mul_left' (add_le_add hAJ (mul_le_mul_left' hE 4)) _).trans ?_
  change (4:ℝ≥0∞)*(ENNReal.ofReal (384*(128*C*J)^2)+4*ENNReal.ofReal ((320*C*J)^2))≤_
  have he1:(4:ℝ≥0∞)*ENNReal.ofReal ((320*C*J)^2)=ENNReal.ofReal (4*(320*C*J)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  rw [he1,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (C*J)]
end
end R324
