import R324.ActualShortOffsetOperator
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def shortOffsetRawC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  positiveAnnularVectorC K p*(2*2^(p/2)*heatAdaptiveLpC p)
theorem actual_short_offset_raw_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal ((shortOffsetOperator K S h f x)^p))≤
      shortOffsetRawC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hmf,hfi,M,hM,hB⟩:=hf
  let g:↥S→Plane→ℂ:=fun j=>heatDifference (j.val-h) f
  have hmg:∀j,Measurable (g j):=fun j=>heatDifference_measurable_actual _ hmf
  have hBg:∀j x,‖g j x‖≤2*M:=fun j=>heatDifference_bound_actual _ hmf hB
  have hV:=actual_short_abs_vector_Lp hmK hK (fun j:↥S=>(2:ℝ)^j.val) (fun j=>by positivity) g hmg hBg hp
  have hEq:∀x,(∑j:↥S,(shortAbsAmplitude K ((2:ℝ)^j.val) (g j) x)^2)=
      ∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2:=by
    intro x
    exact Finset.sum_attach S (fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)
  simp_rw [hEq] at hV
  simp_rw [shortOffsetOperator_power hmK hK S h ⟨hmf,hfi,M,hM,hB⟩ p (by linarith:0<p)]
  refine hV.trans ?_
  unfold shortOffsetRawC
  rw [mul_assoc]
  apply mul_le_mul_left'
  have he:∀x,vectorSq g x=∑j∈S.image (fun j=>j-h),ENNReal.ofReal (‖heatDifference j f x‖^2):=by
    intro x
    unfold vectorSq g
    have hAttach:(∑j:↥S,ENNReal.ofReal (‖heatDifference (j.val-h) f x‖^2))=
        ∑j∈S,ENNReal.ofReal (‖heatDifference (j-h) f x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖heatDifference (j-h) f x‖^2))
    rw [hAttach,Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
  simp_rw [he]
  exact actual_heatDifference_square_Lp _ hmf hfi hB hp

lemma angularMass_eq_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb):angularMass K=annularL1 K:=by
  unfold angularMass annularL1
  exact (ofReal_integral_eq_lintegral_ofReal hK.norm (Eventually.of_forall fun _=>norm_nonneg _)).symm
lemma angularMass_le_one_of_short_normalized {K:Circle→ℂ}(hK:Integrable K circleProb)(hA:circularEnergyL1 K≤1):
    angularMass K≤1:=by
  unfold circularEnergyL1 at hA
  rw [←angularMass_eq_annularL1 hK] at hA
  have h1:(angularMass K)^2≤1:=(le_mul_of_one_le_left' (by norm_num) (a:=(angularMass K)^2)).trans hA
  have hh:=ENNReal.rpow_le_rpow h1 (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one,ENNReal.one_rpow] at hh
  exact hh
def shortOffsetUniversalRawC (p:ℝ):ℝ≥0∞:=
  (if 2<p then (6*(realCenteredStrongC ((p/2)/(p/2-1)))^(1/((p/2)/(p/2-1))))^(p/2)
    else if p<2 then (6*(realCenteredStrongC ((p/(p-1)/2)/(p/(p-1)/2-1)))^(1/((p/(p-1)/2)/(p/(p-1)/2-1))))^(p/2)
    else 1)*(2*2^(p/2)*heatAdaptiveLpC p)
lemma shortOffsetRawC_le_universal {K:Circle→ℂ}(hK:Integrable K circleProb)(hA:circularEnergyL1 K≤1){p:ℝ}(hp:1<p):
    shortOffsetRawC K p≤shortOffsetUniversalRawC p:=by
  have hW:=angularMass_le_one_of_short_normalized hK hA
  have hW2:(angularMass K)^2≤1:=by simpa using pow_le_pow_left' hW 2
  unfold shortOffsetRawC shortOffsetUniversalRawC
  apply mul_le_mul_right'
  unfold positiveAnnularVectorC
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    calc
      _≤1*6*(realCenteredStrongC ((p/2)/(p/2-1)))^(1/((p/2)/(p/2-1))):=mul_le_mul_right' (mul_le_mul_right' hW2 _) _
      _=_:=by simp
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    calc
      _≤1*6*(realCenteredStrongC ((p/(p-1)/2)/(p/(p-1)/2-1)))^(1/((p/(p-1)/2)/(p/(p-1)/2-1))):=mul_le_mul_right' (mul_le_mul_right' hW2 _) _
      _=_:=by simp
  · exact hW2
end
end R324
