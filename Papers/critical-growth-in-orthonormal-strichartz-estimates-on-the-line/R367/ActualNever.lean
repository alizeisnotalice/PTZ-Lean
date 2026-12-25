import R367.ActualMasks
import R367.ActualWeightedCut
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

lemma same_mass (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] (n : ℕ) :
    (μ.prod μ) (pairSame μ id n) = (μ univ)^2 * ((2:ℝ≥0∞)⁻¹)^n := by
  rw [same_eq_union,measure_biUnion_finset]
  · simp only [region,Set.preimage_id_eq,Measure.prod_prod]
    calc
      ∑ i∈range (2^n), μ (cutCell μ n i)*μ (cutCell μ n i)
          = ∑ _i∈range (2^n), (μ univ / (2:ℝ≥0∞)^n)^2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [cell_mass μ n i (mem_range.1 hi),pow_two]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
          div_eq_mul_inv,mul_pow]
        have hp : (2:ℝ≥0∞)^n * ((2:ℝ≥0∞)^n)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by simp) (by simp)
        rw [pow_two (((2:ℝ≥0∞)^n)⁻¹)]
        calc
          (2:ℝ≥0∞)^n * (μ univ ^2 * (((2:ℝ≥0∞)^n)⁻¹ * ((2:ℝ≥0∞)^n)⁻¹))
            = ((2:ℝ≥0∞)^n * ((2:ℝ≥0∞)^n)⁻¹) * (μ univ ^2 * ((2:ℝ≥0∞)^n)⁻¹) := by ac_rfl
          _ = _ := by rw [hp,one_mul,ENNReal.inv_pow]
  · intro i hi j hj hij
    apply Set.disjoint_left.2
    intro z h1 h2
    exact Set.disjoint_left.1 (region_pairwise μ id n hij) h1.1 h2.1
  · intro i hi
    exact (region_measurable μ id measurable_id n i).prod (region_measurable μ id measurable_id n i)

/-- The set of pairs which never separate has zero actual product energy measure. -/
theorem never_mass_zero (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] :
    (μ.prod μ) (pairNever μ id) = 0 := by
  have hbound (n : ℕ) : (μ.prod μ) (pairNever μ id) ≤
      (μ univ)^2 * ((2:ℝ≥0∞)⁻¹)^n := by
    rw [← same_mass μ n]
    exact measure_mono (iInter_subset _ n)
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(2:ℝ≥0∞)⁻¹) (by norm_num)
  have ht' : Tendsto (fun n : ℕ => (μ univ)^2*((2:ℝ≥0∞)⁻¹)^n) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul (ma:=fun _ : ℕ => (μ univ)^2) tendsto_const_nhds
      (Or.inr (by simp)) ht (Or.inr (by exact ENNReal.pow_ne_top (measure_ne_top μ _) ))
    simpa using h
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht' hbound) bot_le

lemma timeWeight_ac_energy {w : ℝ→ℝ} (hw : Measurable w) (hw0 : ∀ t,0≤w t) :
    timeWeight w ≪ timeEnergy w := by
  intro S hS
  unfold timeWeight timeEnergy at *
  rw [withDensity_apply_eq_zero' hw.ennreal_ofReal.aemeasurable]
  rw [withDensity_apply_eq_zero' (hw.pow_const 2).ennreal_ofReal.aemeasurable] at hS
  have he : {x|ENNReal.ofReal (w x) ≠ 0} = {x|ENNReal.ofReal (w x^2) ≠ 0} := by
    ext x
    simp only [mem_setOf_eq,ne_eq,ENNReal.ofReal_eq_zero,not_le]
    constructor
    · intro hx; positivity
    · intro hx; by_contra h; have hz : w x = 0 := le_antisymm (le_of_not_gt h) (hw0 x)
      simp [hz] at hx
  rwa [he]

universe u
/-- Transfer the never-separated exceptional set to any actual space-time
measure with the weighted time marginal. -/
theorem never_weighted_zero {X:Type u} [MeasurableSpace X]
    (σ : Measure X) [SFinite σ] (T : X→ℝ) (hT : Measurable T)
    {w : ℝ→ℝ} (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    [IsFiniteMeasure (timeEnergy w)] (hMarginal : Measure.map T σ = timeWeight w) :
    (σ.prod σ) (pairNever (timeEnergy w) T) = 0 := by
  let μ := timeEnergy w
  have hac := timeWeight_ac_energy hw hw0
  have hzero : ((timeWeight w).prod (timeWeight w)) (pairNever μ id) = 0 :=
    (hac.prod hac) (never_mass_zero μ)
  have hp : MeasurePreserving T σ (timeWeight w) := ⟨hT,hMarginal⟩
  have hM : MeasurableSet (pairNever μ id) := MeasurableSet.iInter (fun n=>same_measurable μ id measurable_id n)
  have h := (hp.prod hp).measure_preimage hM.nullMeasurableSet
  have he : Prod.map T T ⁻¹' pairNever μ id = pairNever μ T := by
    ext z; simp only [Set.mem_preimage,pairNever,mem_iInter,pairSame,mem_setOf_eq,id_eq]
    rfl
  rw [he] at h
  rwa [hzero] at h

end
end R367
