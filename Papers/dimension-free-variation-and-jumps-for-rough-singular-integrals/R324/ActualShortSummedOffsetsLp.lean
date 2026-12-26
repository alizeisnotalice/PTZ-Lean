import R324.ActualFiniteMinkowski
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortOffsetSumInput (H:Finset ℤ)(j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈H,heatDifference (j-h) f x
def shortVectorRoot (K:Circle→ℂ)(S:Finset ℤ)(f:ℤ→Plane→ℂ)(x:Plane):ℝ≥0∞:=
  (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (f j) x)^2)^(1/2:ℝ)
lemma shortVectorRoot_measurable {K:Circle→ℂ}(hmK:Measurable K)(S:Finset ℤ){f:ℤ→Plane→ℂ}(hf:∀j,Measurable (f j)):
    Measurable (shortVectorRoot K S f):=
  (Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ (hf j)).pow_const (2:ℕ))).pow_const _
lemma shortVectorRoot_eq_real {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)
    {f:ℤ→Plane→ℂ}(hf:∀j,BoundedData volume (f j))(x:Plane):
    shortVectorRoot K S f x=ENNReal.ofReal (Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (f j) x).toReal^2)):=by
  unfold shortVectorRoot
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite hmK hK _ (hf j) x)]

theorem shortVectorRoot_summed_offsets_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S H:Finset ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    shortVectorRoot K S (fun j=>shortOffsetSumInput H j f) x≤
      ∑h∈H,shortVectorRoot K S (fun j=>heatDifference (j-h) f) x:=by
  let a:=fun (h j:ℤ)=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (shortOffsetSumInput H j f) x).toReal
  have hfH:∀j,BoundedData volume (shortOffsetSumInput H j f):=fun j=>BoundedData.sum_plane _ _ (fun h=>hf.heatDifference _)
  have hPt:∀j,b j≤∑h∈H,a h j:=by
    intro j
    have hFin:(∑h∈H,shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)≠⊤:=
      ENNReal.sum_ne_top.mpr (fun h _=>shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)
    have hh:=ENNReal.toReal_mono hFin (shortAbsAmplitude_sum hmK hK ((2:ℝ)^j) H (fun h=>heatDifference (j-h) f) (fun h=>hf.heatDifference _) x)
    rw [ENNReal.toReal_sum (fun h _=>shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)] at hh
    exact hh
  have hTri:=finite_l2_triangle (J:=↥S) H (fun h j=>a h j.val)
  have he:(∑j:↥S,(∑h∈H,a h j.val)^2)=∑j∈S,(∑h∈H,a h j)^2:=Finset.sum_attach S (fun j:ℤ=>(∑h∈H,a h j)^2)
  have he2:∀h,(∑j:↥S,(a h j.val)^2)=∑j∈S,(a h j)^2:=fun h=>Finset.sum_attach S (fun j:ℤ=>(a h j)^2)
  rw [he] at hTri
  simp_rw [he2] at hTri
  have hReal:Real.sqrt (∑j∈S,(b j)^2)≤∑h∈H,Real.sqrt (∑j∈S,(a h j)^2):=by
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ ENNReal.toReal_nonneg (hPt j) 2))).trans hTri
  rw [shortVectorRoot_eq_real hmK hK S hfH]
  simp_rw [shortVectorRoot_eq_real hmK hK S (fun j=>hf.heatDifference _)]
  unfold a b at hReal
  refine (ENNReal.ofReal_le_ofReal hReal).trans_eq ?_
  exact ENNReal.ofReal_sum_of_nonneg (fun h _=>Real.sqrt_nonneg _)

theorem actual_short_summed_offsets_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S H:Finset ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,(shortVectorRoot K S (fun j=>shortOffsetSumInput H j f) x)^p)^(1/p)≤
      (shortDecayC p)^(1/p)*shortRootBudget m (shortDecayExponent p/p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let F:=fun h:ℤ=>shortVectorRoot K S (fun j=>heatDifference (j-h) f)
  have hmF:∀h,Measurable (F h):=fun h=>shortVectorRoot_measurable hmK S (fun j=>heatDifference_measurable_actual _ hf.1)
  have hP:=positiveMoment_mono volume (s:=p) (by linarith) (shortVectorRoot_summed_offsets_le hmK hK S H hf)
  have hS:=positiveMoment_finset_sum volume (s:=p) (by linarith) H F hmF
  have h:=hP.trans hS
  simp only [positiveMoment,if_pos (le_of_lt hp)] at h
  refine h.trans ?_
  have hB:∀h, (∫⁻x,(F h x)^p)^(1/p)≤(shortDecayC p)^(1/p)*(shortOffsetFactor m h)^(shortDecayExponent p/p)*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    intro h
    have hh:=actual_short_offset_interpolated_Lp hmK hK hZero m hA hAtom S h hf hp
    have hh2: (∫⁻x,(F h x)^p)≤shortDecayC p*(shortOffsetFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
      unfold F shortVectorRoot
      simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
      exact hh
    refine (ENNReal.rpow_le_rpow hh2 (by positivity:0≤1/p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul]
    congr 2
    ring
  refine (Finset.sum_le_sum (fun h _=>hB h)).trans ?_
  rw [←Finset.sum_mul,←Finset.mul_sum]
  exact mul_le_mul_right' (mul_le_mul_left' (short_offset_power_sum m H (div_pos (shortDecayExponent_pos hp) (by linarith))) _) _
end
end R324
