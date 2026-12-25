import R411.ScalarCZCutCount
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

lemma czPositiveTailUnit (r : ℝ) (hr : 0<r) :
    (∫⁻ t in Ioi r,ENNReal.ofReal (r/(abs t)^2))=1 := by
  have H (t : ℝ) (ht : t∈Ioi r) : r/(abs t)^2=r*t^(-2:ℝ) := by
    have ht' : 0<t := hr.trans ht
    rw [abs_of_pos ht',Real.rpow_neg ht'.le,Real.rpow_two,div_eq_mul_inv]
  have hI : IntegrableOn (fun t : ℝ=>r*t^(-2:ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr).const_mul r
  rw [lintegral_congr_ae (show (fun t=>ENNReal.ofReal (r/(abs t)^2))=ᵐ[volume.restrict (Ioi r)] (fun t=>ENNReal.ofReal (r*t^(-2:ℝ))) from by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht; rw [H t ht])]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht; exact mul_nonneg hr.le (Real.rpow_nonneg (hr.le.trans ht.le) _)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr]
  norm_num [Real.rpow_neg_one]
  field_simp [hr.ne']

def czTailWeight (i : CZInterval) (x : ℝ) : ℝ≥0∞ :=
  ({x : ℝ|2*czHalf i<abs (x-czCenter i)}).indicator
    (fun x=>ENNReal.ofReal ((2*czHalf i)/(abs (x-czCenter i))^2)) x

lemma czTailWeight_measurable (i : CZInterval) : Measurable (czTailWeight i) := by
  unfold czTailWeight
  exact (by fun_prop : Measurable (fun x : ℝ=>ENNReal.ofReal ((2*czHalf i)/(abs (x-czCenter i))^2))).indicator
    (measurableSet_lt measurable_const (by fun_prop))

lemma czTailWeight_mass (i : CZInterval) (hi : 0<czHalf i) :
    (∫⁻ x,czTailWeight i x)=2 := by
  let r := 2*czHalf i
  have hr : 0<r := by dsimp [r]; positivity
  let F : ℝ→ℝ≥0∞ := (symmetricTail r).indicator (fun t=>ENNReal.ofReal (r/(abs t)^2))
  have HE : czTailWeight i = fun x=>F (x-czCenter i) := by
    funext x
    unfold czTailWeight F symmetricTail r
    rfl
  rw [HE,lintegral_sub_right_eq_self]
  unfold F
  rw [lintegral_indicator (measurable_symmetricTail r)]
  have hE : symmetricTail r=Ioi r ∪ Iio (-r) := by
    ext x
    simp only [symmetricTail,mem_setOf_eq,lt_abs,mem_union,mem_Ioi,mem_Iio]
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · right; linarith
    · exact Or.inl h
    · right; linarith
  rw [hE,lintegral_union measurableSet_Iio (by rw [Set.disjoint_left]; intro x hx hy; linarith [show r<x from hx,show x< -r from hy])]
  have hneg : (∫⁻ t in Iio (-r),ENNReal.ofReal (r/(abs t)^2))=∫⁻ t in Ioi r,ENNReal.ofReal (r/(abs t)^2) := by
    have HE : (Neg.neg : ℝ→ℝ) ⁻¹' Iio (-r)=Ioi r := by ext t; simp
    have HM := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Iio (a:=-r))
    rw [HE] at HM
    rw [← HM.lintegral_comp_emb measurableEmbedding_neg]
    simp [abs_neg]
  rw [hneg,czPositiveTailUnit r hr]
  norm_num

def czBadBudget (f : ℝ→ℂ) (S : Finset CZInterval) (x : ℝ) : ℝ≥0∞ :=
  ∑ i∈S,ENNReal.ofReal (∫ y,‖czBad f i y‖)*czTailWeight i x

lemma czBadBudget_measurable (f : ℝ→ℂ) (S : Finset CZInterval) : Measurable (czBadBudget f S) :=
  Finset.measurable_sum _ (fun i _=>measurable_const.mul (czTailWeight_measurable i))

lemma czBadBudget_int {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    (∫⁻ x,czBadBudget f S x)≤4*ENNReal.ofReal (∫ x,‖f x‖) := by
  unfold czBadBudget
  rw [lintegral_finset_sum _ (fun i _=>measurable_const.mul (czTailWeight_measurable i))]
  have HE (i : CZInterval) (hi' : i∈S) : (∫⁻ x,ENNReal.ofReal (∫ y,‖czBad f i y‖)*czTailWeight i x)=
      ENNReal.ofReal (2*(∫ y,‖czBad f i y‖)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,czTailWeight_mass i (hi i hi'),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,mul_comm]
  rw [Finset.sum_congr rfl HE,← ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (by norm_num) (integral_nonneg fun x=>norm_nonneg (czBad f i x))),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  apply ENNReal.ofReal_le_ofReal
  have hB := Finset.sum_le_sum (fun i hi'=>czBad_mass_bound hf i (by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith))
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum] at hB
  linarith [czMass_sum_bound hf S hd]

end
end R411
