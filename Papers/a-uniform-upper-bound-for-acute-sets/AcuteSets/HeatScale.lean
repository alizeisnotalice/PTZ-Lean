import AcuteSets.HeatLaw

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Pointwise BigOperators
variable {n m : ℕ}

theorem hitIntegral_univ {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    (∫ x,hitProbability C t x)=volume.real C := by
  have h := hitIntegral_fubini hC (A:=univ) MeasurableSet.univ t
  rw [Measure.restrict_univ] at h
  simp_rw [inter_univ,measureReal_def,shiftedBody_volume] at h
  rw [integral_const,measureReal_univ_eq_one,one_smul,←measureReal_def] at h
  exact h

/-- Equality of entering and exiting genuine normalized Gaussian heat
from actual translation invariance, including integrability on the
unbounded exterior. -/
theorem heatExit_eq_entry {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    heatExit C t=heatEntry C t := by
  have hi : Integrable (hitProbability C t) volume := integrableOn_univ.mp (hitProbability_integrable hC MeasurableSet.univ t)
  have hsum := integral_add_compl hC.measurableSet hi
  rw [hitIntegral_univ hC t] at hsum
  rw [heatExit,heatEntry,ambientNormalized,Measure.restrict_smul,Measure.restrict_smul,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,smul_eq_mul]
  have hc1 : IntegrableOn (fun _ : Point (n+1)=> (1:ℝ)) C volume := integrableOn_const hC.measure_ne_top
  rw [integral_sub hc1 hi.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
  congr 1
  linarith

theorem heatEntry_nonneg {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (t : ℝ) : 0≤heatEntry C t := by
  rw [heatEntry_eq_expectation hC hpos]
  exact integral_nonneg (fun v=>directionalLoss_nonneg hC hpos v t)

theorem directionalLoss_half_surface_bound (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (v : Point (n+1)) {t : ℝ} (ht : 0≤t) :
    directionalLoss (halfspaceBody N b) v (t/2)-directionalLoss (halfspaceBody N b) v t/2≤
      t^2/8*(surfaceSpeed N b B v)^2 := by
  have hh := directionalLoss_half_time hC (halfspaceBody_convex N b) hpos v t
  have hz := directionalLoss_surfaceSpeed N b hN hb hp hC hpos B hB v (t:=t/2) (by positivity)
  have hnon := directionalLoss_nonneg hC hpos v (t/2)
  have hsq := pow_le_pow_left₀ hnon hz 2
  have h := div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ)≤2)
  exact hh.trans (h.trans_eq (by ring))

/-- Exact original heat-scale bounds H(t)≤2t/5 and
H(t/2)−H(t)/2≤t²/32 for the genuine surface-normalized body. -/
theorem actual_heat_scale (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hb : ∀ i,0<b i) (hp : Function.Injective (fun i=>(N i,b i)))
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t : ℝ} (ht : 0≤t) :
    heatEntry (halfspaceBody N b) t≤2*t/5 ∧
      heatEntry (halfspaceBody N b) (t/2)-heatEntry (halfspaceBody N b) t/2≤t^2/32 := by
  let C := halfspaceBody N b
  let μ := standardGaussian (n+1)
  obtain ⟨hi1,hi2,_,hm1,hm2⟩ := surfaceSpeed_gaussian_moments N b B hN hpos hA
  have hd (a : ℝ) := directionalLoss_integrable hC hpos a
  constructor
  · have h := integral_mono (hd t) (hi1.const_mul t) (fun v=>directionalLoss_surfaceSpeed N b hN hb hp hC hpos B hB v ht)
    rw [←heatEntry_eq_expectation hC hpos,integral_const_mul] at h
    have hi := mul_le_mul_of_nonneg_left hm1.le ht
    exact h.trans (hi.trans_eq (by ring))
  · have h := integral_mono ((hd (t/2)).sub ((hd t).div_const 2)) (hi2.const_mul (t^2/8))
      (fun v=>directionalLoss_half_surface_bound N b hN hb hp hC hpos B hB v ht)
    rw [integral_sub' (hd (t/2)) ((hd t).div_const 2),integral_div,integral_const_mul,←heatEntry_eq_expectation hC hpos,←heatEntry_eq_expectation hC hpos] at h
    have hi := mul_le_mul_of_nonneg_left hm2 (by positivity : 0≤t^2/8)
    exact h.trans (hi.trans_eq (by ring))

end AcuteSets
