import R493.ScaleActual
import R493.MainDensityReceiver
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma dilation_image_preimage {d : ℕ} (t : ℝ) (ht : 0 < t) (X : Set (DVec d)) :
    (dilationChange t ht.ne')⁻¹' X=(fun x=>t⁻¹•x) '' X := by
  let A := dilationChange (d:=d) t ht.ne'
  ext x
  constructor
  · intro hx
    exact ⟨A x,hx,A.symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change A (A.symm y) ∈ X
    rwa [A.apply_symm_apply]

lemma dilation_weightedDensity_ae {d : ℕ} (t : ℝ) (ht : 0 < t)
    (X : Set (DVec d)) (hne : X.Nonempty) (f : ActualL2 d) :
    let A := dilationChange t ht.ne'
    let Z := A⁻¹' X
    weightedDensity Z 1 (actualPullback A f)=ᵐ[volume] fun x=>weightedDensity X t f (A x) := by
  dsimp only
  let A := dilationChange (d:=d) t ht.ne'
  filter_upwards [actualPullback_ae A f] with x hx
  unfold weightedDensity distanceWeight
  rw [hx,div_one,dilationChange_apply,dilation_pullback_infDist t ht X hne]
  change (1+Metric.infDist x (A⁻¹' X))⁻¹*‖f (A x)‖^2=
    (1+t*Metric.infDist x (A⁻¹' X)/t)⁻¹*‖f (A x)‖^2
  rw [mul_comm t, mul_div_cancel_right₀ _ ht.ne']

/-- Exact weighted change of variables including arbitrary measurable region. -/
theorem scaled_setMass {d : ℕ} (t : ℝ) (ht : 0 < t)
    (X V : Set (DVec d)) (hne : X.Nonempty) (hV : MeasurableSet V) (f : ActualL2 d) :
    let A := dilationChange t ht.ne'
    let Z := A⁻¹' X
    (∫ x in A⁻¹' V,weightedDensity Z 1 (actualPullback A f) x)=
      actualJacobianFactor A*(∫ x in V,weightedDensity X t f x) := by
  dsimp only
  let A := dilationChange (d:=d) t ht.ne'
  have he := dilation_weightedDensity_ae t ht X hne f
  have H : (∫ x in A⁻¹' V,weightedDensity (A⁻¹' X) 1 (actualPullback A f) x)=
      ∫ x in A⁻¹' V,weightedDensity X t f (A x) := integral_congr_ae (ae_restrict_of_ae he)
  rw [H,←integral_map A.continuous.measurable.aemeasurable
    (weightedDensity_measurable X t f).aestronglyMeasurable,
    ←Measure.restrict_map A.continuous.measurable hV,actualLinearChange_map,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (actualJacobianFactor_pos A).le]
  rfl

lemma scaled_totalMass {d : ℕ} (t : ℝ) (ht : 0 < t)
    (X : Set (DVec d)) (hne : X.Nonempty) (f : ActualL2 d) :
    let A := dilationChange t ht.ne'
    weightedMass (A⁻¹' X) 1 (actualPullback A f)=actualJacobianFactor A*weightedMass X t f := by
  have H := scaled_setMass t ht X Set.univ hne MeasurableSet.univ f
  simpa [weightedMass] using H

lemma scaled_farMass {d : ℕ} (t r : ℝ) (ht : 0 < t)
    (X : Set (DVec d)) (hne : X.Nonempty) (f : ActualL2 d) :
    let A := dilationChange t ht.ne'
    let Z := A⁻¹' X
    (∫ x in farFrom Z r 1,weightedDensity Z 1 (actualPullback A f) x)=
      actualJacobianFactor A*(∫ x in farFrom X r t,weightedDensity X t f x) := by
  dsimp only
  let A := dilationChange (d:=d) t ht.ne'
  have hEq : farFrom (A⁻¹' X) r 1=A⁻¹' farFrom X r t := by
    ext x
    simp only [farFrom,Set.mem_setOf_eq,Set.mem_preimage,mul_one]
    rw [dilationChange_apply,dilation_pullback_infDist t ht X hne,mul_comm r t,mul_le_mul_left ht]
  rw [hEq]
  exact scaled_setMass t ht X _ hne (farFrom_measurable X r t) f

lemma dyadicPhysical (i : ℕ) :
    ((2:ℝ)^(-((i:ℤ)+1)))=dyadicLength i/2 := by
  rw [←dyadicLength_step,dyadicLength_int]
  push_cast
  rfl

lemma dyadicFrequency (i j : ℕ) (hij : i ≤ j) :
    dyadicLength i*(2:ℝ)^j=(2:ℝ)^(j-i) := by
  unfold dyadicLength
  rw [show j=i+(j-i) by omega,pow_add,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  congr 1
  omega

end
end R493
