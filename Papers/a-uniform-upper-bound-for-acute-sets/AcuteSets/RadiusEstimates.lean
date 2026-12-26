import AcuteSets.RadiusDistribution

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter Real
open scoped ENNReal Topology InnerProductSpace BigOperators

/-- Closed-tail probability dominates the stop-loss function, by true
log-concavity, finite differences and probability continuity from above.
In particular the assertion remains valid at atoms and at R's endpoint. -/
theorem stopLoss_tail_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : ∀ g : ℝ→ℝ,Continuous g→Integrable g μ)
    (hpos : ∀ᵐ r ∂μ,0<r) (hmean : ∫ r,r ∂μ=1)
    (hLC : ∀ v,0≤v→∀ a,0<a→a<1→(stopLoss μ v)^a≤stopLoss μ (a*v))
    {v : ℝ} (hv : 0≤v) : stopLoss μ v≤tailProb μ v := by
  rcases eq_or_lt_of_le hv with h0|h0
  · have hE := stopLoss_exp_bound μ hi hpos hmean hLC hv
    rw [←h0,neg_zero,Real.exp_zero] at hE
    have hae : Ici (0:ℝ)=ᵐ[μ] univ := by
      filter_upwards [hpos] with r hr
      exact propext (iff_true_intro hr.le)
    rw [←h0,tailProb,measureReal_def,measure_congr hae,measure_univ,ENNReal.toReal_one]
    exact hE
  rcases eq_or_lt_of_le (stopLoss_nonneg μ v) with hz|hz
  · rw [←hz];exact measureReal_nonneg
  have hexp := stopLoss_exp_bound μ hi hpos hmean hLC hv
  have hlogupper := Real.log_le_log hz hexp
  rw [Real.log_exp] at hlogupper
  have hsmall := radiusEpsilon_limit.eventually_lt_const h0
  have hineq : ∀ᶠ j in atTop,stopLoss μ v≤tailProb μ (v-radiusEpsilon j) := by
    filter_upwards [hsmall] with j hj
    let e := radiusEpsilon j
    have he : 0<e := radiusEpsilon_pos j
    have he' : e<v := hj
    let a := (v-e)/v
    have ha : 0<a := div_pos (sub_pos.mpr he') h0
    have ha1 : a<1 := (div_lt_one h0).mpr (by linarith)
    have hav : a*v=v-e := by dsimp [a];field_simp [h0.ne']
    have h := hLC v hv a ha ha1
    rw [hav] at h
    have hFpos := (Real.rpow_pos_of_pos hz a).trans_le h
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hz a) h
    rw [Real.log_rpow hz] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlogupper (div_nonneg he.le h0.le)
    have heq : a*Real.log (stopLoss μ v)=Real.log (stopLoss μ v)-(e/v)*Real.log (stopLoss μ v) := by dsimp [a];field_simp [h0.ne'];ring
    have heq2 : e/v*(-v)= -e := by field_simp [h0.ne']
    rw [heq] at hlog
    rw [heq2] at hmul
    have hloglower : Real.log (stopLoss μ v)+e≤Real.log (stopLoss μ (v-e)) := by linarith
    have hExp := Real.exp_le_exp.mpr hloglower
    rw [Real.exp_add,Real.exp_log hz,Real.exp_log hFpos] at hExp
    have hres := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp e) hz.le).trans hExp
    have hdelta := stopLoss_difference μ hi (v:=v) he.le
    change stopLoss μ v≤tailProb μ (v-e)
    apply (mul_le_mul_left he).mp
    linarith
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (closed_tail_limit μ v) hineq

variable {n m : ℕ}

/-- Genuine normalized erosion log-concavity-from-zero derived from the
actual halfspaces and full Brunn–Minkowski. -/
theorem erosionFraction_from_zero (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    {v a : ℝ} (hv : 0≤v) (ha : 0<a) (ha1 : a<1) :
    (erosionFraction N b v)^a≤erosionFraction N b (a*v) := by
  let k := (volume.real (halfspaceBody N b))⁻¹
  have hk : 0<k := inv_pos.mpr hpos
  have hBM := erodedBody_BM hC (r:=0) (s:=v) (a:=1-a) (c:=a) le_rfl hv (sub_pos.mpr ha1) ha (by ring)
  rw [mul_zero,zero_add] at hBM
  have hh := mul_le_mul_of_nonneg_left hBM hk.le
  have he : k*((volume.real (erodedBody N b 0))^(1-a)*(volume.real (erodedBody N b v))^a)=
      (k*volume.real (erodedBody N b 0))^(1-a)*(k*volume.real (erodedBody N b v))^a := by
    rw [Real.mul_rpow hk.le measureReal_nonneg,Real.mul_rpow hk.le measureReal_nonneg]
    symm
    calc
      _ = (k^(1-a)*k^a)*((volume.real (erodedBody N b 0))^(1-a)*(volume.real (erodedBody N b v))^a) := by ring
      _ = _ := by rw [←Real.rpow_add_of_nonneg hk.le (sub_nonneg.mpr ha1.le) ha.le,show (1:ℝ)-a+a=1 by ring,Real.rpow_one]
  rw [he] at hh
  have he0 : k*volume.real (erodedBody N b 0)=1 := by
    have h := erosionFraction_zero N b hpos
    unfold erosionFraction at h
    rw [div_eq_mul_inv,mul_comm] at h
    exact h
  rw [he0,Real.one_rpow,one_mul] at hh
  unfold erosionFraction
  simpa only [div_eq_mul_inv,mul_comm] using hh

/-- All three moment/survival assertions in Lemma 4.2, for the actual
probability law derived from true normalized facet area. -/
theorem actual_radius_estimates (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    (∫ r,r ∂radiusLaw N b hne B)=1 ∧ ∀ v,0≤v→
      1-Real.exp (-v)≤(∫ r,min r v ∂radiusLaw N b hne B) ∧
      1-v≤tailProb (radiusLaw N b hne B) v := by
  let μ := radiusLaw N b hne B
  letI := radiusLaw_probability N b hC hpos hne B hA
  have hmean : ∫ r,r ∂μ=1 := radiusLaw_mean N b hN hC hpos hp hne B hB
  have hμpos := radiusLaw_positive_ae N b hN hne B
  have hi := radiusLaw_integrable N b hC hpos hne B
  have hLC (v : ℝ) (hv : 0≤v) (a : ℝ) (ha : 0<a) (ha1 : a<1) : (stopLoss μ v)^a≤stopLoss μ (a*v) := by
    unfold stopLoss
    rw [←erosionFraction_eq_radiusIntegral N b hN hC hp hne B hB hv,
      ←erosionFraction_eq_radiusIntegral N b hN hC hp hne B hB (mul_nonneg ha.le hv)]
    exact erosionFraction_from_zero N b hC hpos hv ha ha1
  refine ⟨hmean,fun v hv=>⟨?_,?_⟩⟩
  · have hh := min_stopLoss μ hi hmean v
    have h := stopLoss_exp_bound μ hi hμpos hmean hLC hv
    change 1-Real.exp (-v)≤∫ r,min r v ∂μ
    rw [hh]
    linarith
  · exact (stopLoss_lower μ hi hmean v).trans (stopLoss_tail_bound μ hi hμpos hmean hLC hv)

end AcuteSets
