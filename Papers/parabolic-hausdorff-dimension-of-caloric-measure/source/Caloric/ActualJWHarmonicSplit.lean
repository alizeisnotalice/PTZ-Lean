import Caloric.ActualJWHarmonicKernel
/-! Real first-exit potential and the exact decomposition at an
intermediate boundary into absorption and a genuinely continued
Brownian exit. All quantities are literal probabilities of finite
exits, not conditional distributions. Source-only. -/
noncomputable section
open scoped ENNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Metric MeasureTheory

def jwHitProb {n:ℕ}(D E:Set (Spatial n))(x:Spatial n):ℝ:=
  (harmonicMeasure D x E).toReal

theorem jwHitProb_nonneg {n:ℕ}(D E:Set (Spatial n))(x:Spatial n):0≤jwHitProb D E x:=
  ENNReal.toReal_nonneg

theorem jwHitProb_le_one {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (E:Set (Spatial n))(x:Spatial n):jwHitProb D E x≤1:=by
  unfold jwHitProb
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (harmonicMeasure_apply_le_one hD x E)

theorem jwHitProb_measurable {n:ℕ}{D E:Set (Spatial n)}
    (hD:IsOpen D)(hE:MeasurableSet E):Measurable (jwHitProb D E):=
  ENNReal.measurable_toReal.comp (harmonicMeasure_eval_measurable hD hE)

theorem jwHitProb_integrable {n:ℕ}{D E:Set (Spatial n)}
    (hD:IsOpen D)(hE:MeasurableSet E)(μ:Measure (Spatial n))[IsFiniteMeasure μ]:
    Integrable (jwHitProb D E) μ:=by
  apply Integrable.of_bound (jwHitProb_measurable hD hE).aestronglyMeasurable 1
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (jwHitProb_nonneg D E x)]
    exact jwHitProb_le_one hD E x

theorem jwHitProb_exterior_indicator {n:ℕ}{D E:Set (Spatial n)}
    (hD:IsOpen D)(hE:MeasurableSet E){x:Spatial n}(hx:x∉D):
    jwHitProb D E x=E.indicator (fun _=>1) x:=by
  unfold jwHitProb
  rw [harmonicMeasure_outside_dirac hD hx,Measure.dirac_apply' _ hE]
  by_cases h:x∈E <;> simp [h]

/-- A nested spatial first exit supported on two disjoint pieces:
A is a part of the global exterior, B the return interface.
Its actual hit law gives an absorption term plus an integral of
the actual global hitting probability against the actual return
measure. No Markov or support approximation remains hidden. -/
theorem jwHitProb_nested_two_piece {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n){E A B:Set (Spatial n)}(hE:MeasurableSet E)
    (hA:MeasurableSet A)(hB:MeasurableSet B)(hAB:Disjoint A B)
    (hAU:A⊆Uᶜ)
    (hSupp:harmonicMeasure D x (A∪B)ᶜ=0):
    jwHitProb U E x=
      jwHitProb D (E∩A) x+∫ y in B,jwHitProb U E y∂harmonicMeasure D x:=by
  let μ:=harmonicMeasure D x
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite hD x
  let f:=jwHitProb U E
  have hInt:Integrable f μ:=jwHitProb_integrable hU hE μ
  have hR:μ.restrict (A∪B)=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSupp)
  have hSplit:μ.restrict A+μ.restrict B=μ:=by
    rw [←Measure.restrict_union hAB hB,hR]
  have hAeq:(∫ y in A,f y∂μ)=(μ (E∩A)).toReal:=by
    calc
      _=∫y in A,E.indicator (fun _=>1) y∂μ:=
        setIntegral_congr_fun hA (fun y hy=>jwHitProb_exterior_indicator hU hE (hAU hy))
      _=(μ (E∩A)).toReal:=by
        rw [integral_indicator hE,Measure.restrict_restrict hE,integral_const,MeasureTheory.measureReal_def,
          Measure.restrict_apply_univ]
        simp [MeasureTheory.measureReal_def]
  have h:=harmonicMeasure_nested_integral hD hDc hU hDU x hE
  change jwHitProb U E x=∫ y,f y∂μ at h
  calc
    _=∫y,f y∂μ:=h
    _=∫y,f y∂(μ.restrict A+μ.restrict B):=by rw [hSplit]
    _=(∫y in A,f y∂μ)+(∫y in B,f y∂μ):=
      integral_add_measure hInt.integrableOn hInt.integrableOn
    _=_:=by rw [hAeq];rfl

/-- Bounds for the actual return law: the absorbed mass on A is
exactly the complementary portion when the local exit is a
probability; a subprobability inequality suffices here. -/
theorem jwHitProb_return_mass_le {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n){A B:Set (Spatial n)}
    (hA:MeasurableSet A)(hB:MeasurableSet B)(hAB:Disjoint A B):
    ((harmonicMeasure D x).restrict B univ).toReal≤
      1-jwHitProb D A x:=by
  let μ:=harmonicMeasure D x
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite hD x
  have hABmass:μ A+μ B≤1:=by
    rw [←measure_union hAB hB]
    exact harmonicMeasure_apply_le_one hD x (A∪B)
  have hR:=ENNReal.toReal_mono ENNReal.one_ne_top hABmass
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),ENNReal.toReal_one] at hR
  simpa only [Measure.restrict_apply_univ,jwHitProb,ENNReal.toReal_one] using
    (by linarith : (μ B).toReal≤1-(μ A).toReal)

#print axioms jwHitProb_integrable
#print axioms jwHitProb_exterior_indicator
#print axioms jwHitProb_nested_two_piece
#print axioms jwHitProb_return_mass_le
end Caloric.Actual
