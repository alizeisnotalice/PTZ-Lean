import R248.ActualIntervalDerivatives
import R245.ActualBoundedCore

/-! The genuine product cube probability density and true separable
Gaussian heat density, including exact diagonal logarithmic curvature. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def unitCube (d:ℕ):Set (R245.HeatSpace d):={y|∀ j,y j∈intervalI}

theorem unitCube_measurable (d:ℕ):MeasurableSet (unitCube d):=by
  have H:unitCube d=⋂ j:Fin d,(fun y:R245.HeatSpace d=>y j)⁻¹' intervalI:=by ext y;simp [unitCube]
  rw [H]
  exact MeasurableSet.iInter fun i=>measurableSet_Icc.preimage (measurable_pi_apply i)

def uniformInterval (x:ℝ):ℝ:=intervalI.indicator (fun _=>(1/2:ℝ)) x

def cubeUniform {d:ℕ} (y:R245.HeatSpace d):ℝ:=∏ i:Fin d,uniformInterval (y i)

theorem uniformInterval_measurable:Measurable uniformInterval:=measurable_const.indicator measurableSet_Icc

theorem uniformInterval_nonneg (x:ℝ):0≤uniformInterval x:=by
  unfold uniformInterval
  by_cases hx:x∈intervalI <;> simp [hx]

theorem uniformInterval_le (x:ℝ):uniformInterval x≤1/2:=by
  unfold uniformInterval
  by_cases hx:x∈intervalI <;> simp [hx]

theorem cubeUniform_measurable (d:ℕ):Measurable (cubeUniform (d:=d)):=by
  unfold cubeUniform
  exact Finset.measurable_prod _ (fun i _=>uniformInterval_measurable.comp (measurable_pi_apply i))

theorem cubeUniform_nonneg {d:ℕ} (y:R245.HeatSpace d):0≤cubeUniform y:=
  Finset.prod_nonneg fun i _=>uniformInterval_nonneg (y i)

theorem cubeUniform_indicator {d:ℕ} (y:R245.HeatSpace d):
    cubeUniform y=(unitCube d).indicator (fun _=>(1/2:ℝ)^d) y:=by
  unfold cubeUniform uniformInterval
  by_cases hy:y∈unitCube d
  · rw [indicator_of_mem hy]
    simp_rw [show ∀ j:Fin d,(intervalI.indicator (fun _=>(1/2:ℝ))) (y j)=1/2 from fun i=>indicator_of_mem (hy i) _]
    simp
  · rw [indicator_of_notMem hy]
    have H:∃ i:Fin d,y i∉intervalI:=by simpa [unitCube] using hy
    obtain ⟨i,hi⟩:=H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

theorem uniformInterval_integrable:Integrable uniformInterval:=by
  have hi:IntegrableOn (fun _:ℝ=>(1/2:ℝ)) intervalI:=
    integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact enorm_ne_top)
  exact hi.integrable_indicator (show MeasurableSet intervalI from measurableSet_Icc)

theorem uniformInterval_mass:∫ x,uniformInterval x=1:=by
  unfold uniformInterval
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),integral_const,intervalI,Measure.real,Measure.restrict_apply_univ,volume_Icc]
  norm_num

theorem cubeUniform_mass (d:ℕ):∫ y:R245.HeatSpace d,cubeUniform y=1:=by
  unfold cubeUniform
  rw [integral_fintype_prod_volume_eq_prod]
  simp [uniformInterval_mass]

theorem cubeUniform_integrable (d:ℕ):Integrable (cubeUniform (d:=d)):=by
  unfold cubeUniform
  simpa [volume_pi] using (Integrable.fin_nat_prod (fun i:Fin d=>uniformInterval_integrable))

theorem cubeUniform_le_one {d:ℕ} (y:R245.HeatSpace d):cubeUniform y≤1:=by
  unfold cubeUniform
  have H:(∏ i:Fin d,uniformInterval (y i))≤∏ _ : Fin d,(1:ℝ):=
    Finset.prod_le_prod (fun i _=>uniformInterval_nonneg _) (fun i _=>(uniformInterval_le _).trans (by norm_num))
  simpa using H

def cubeDensity {d:ℕ} (t:ℝ) (x:R245.HeatSpace d):ℝ:=∏ i:Fin d,intervalDensity t (x i)
def cubeScore {d:ℕ} (t:ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=intervalScore t (x i)

theorem intervalDensity_heat_integral (t x:ℝ):
    intervalDensity t x=∫ y,R245.heat1 t x y*uniformInterval y:=by
  unfold uniformInterval
  have he:(fun y=>R245.heat1 t x y*intervalI.indicator (fun _=>(1/2:ℝ)) y)=
      intervalI.indicator (fun y=>R245.heat1 t x y*(1/2:ℝ)):=by
    funext y
    by_cases hy:y∈intervalI <;> simp [hy]
  rw [he,integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  simp_rw [oneHeat1_eq,mul_assoc,integral_const_mul,integral_mul_const]
  unfold intervalDensity postMoment intervalPref
  simp only [pow_zero,one_mul]
  ring

theorem cubeDensity_heatR {d:ℕ} (t:ℝ) (ht:0<t) (x:R245.HeatSpace d):
    R245.heatR t cubeUniform x=cubeDensity t x:=by
  rw [R245.heatR,if_neg ht.ne']
  unfold cubeDensity cubeUniform R245.heatKernel
  simp_rw [←Finset.prod_mul_distrib]
  have H:=integral_fintype_prod_volume_eq_prod (Fin d) (fun i:Fin d=>fun y:ℝ=>R245.heat1 t (x i) y*uniformInterval y)
  exact H.trans (Finset.prod_congr rfl fun i hi=>(intervalDensity_heat_integral t (x i)).symm)

theorem cubeDensity_pos {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d):0<cubeDensity t x:=
  Finset.prod_pos fun i _=>intervalDensity_pos ht (x i)

theorem intervalDensity_integrable {t:ℝ} (ht:0<t):Integrable (intervalDensity t):=by
  have hM:Measurable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2):=by
    apply Measurable.mul
    · unfold R245.heat1;fun_prop
    · exact uniformInterval_measurable.comp measurable_snd
  have hI:Integrable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2) (volume.prod volume):=by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y=>by
        have H:Integrable (fun x=>R245.heat1 t x y):=by
          exact (R245.heat1_integrable t y ht).congr (Eventually.of_forall fun x=>R245.heat1_symm t y x)
        change Integrable (fun x=>R245.heat1 t x y*uniformInterval y)
        exact H.mul_const _
    · have H:∀ y:ℝ,∫ x:ℝ,‖R245.heat1 t x y*uniformInterval y‖=uniformInterval y:=by
        intro y
        simp_rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),
          integral_mul_const,←R245.heat1_symm t y]
        rw [R245.heat1_mass t y ht,one_mul]
      simp_rw [H]
      exact uniformInterval_integrable
  have h:=hI.integral_prod_left
  exact h.congr (Eventually.of_forall fun x=>(intervalDensity_heat_integral t x).symm)

theorem intervalDensity_mass {t:ℝ} (ht:0<t):∫ x,intervalDensity t x=1:=by
  have hM:Measurable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2):=by
    apply Measurable.mul
    · unfold R245.heat1;fun_prop
    · exact uniformInterval_measurable.comp measurable_snd
  have hI:Integrable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2) (volume.prod volume):=by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y=>by
        have H:Integrable (fun x=>R245.heat1 t x y):=by exact (R245.heat1_integrable t y ht).congr (Eventually.of_forall fun x=>R245.heat1_symm t y x)
        change Integrable (fun x=>R245.heat1 t x y*uniformInterval y)
        exact H.mul_const _
    · have H:∀ y:ℝ,∫ x:ℝ,‖R245.heat1 t x y*uniformInterval y‖=uniformInterval y:=by
        intro y
        simp_rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),
          integral_mul_const,←R245.heat1_symm t y]
        rw [R245.heat1_mass t y ht,one_mul]
      simp_rw [H]
      exact uniformInterval_integrable
  simp_rw [intervalDensity_heat_integral t]
  rw [integral_integral_swap hI]
  simp_rw [integral_mul_const,←R245.heat1_symm t]
  simp_rw [R245.heat1_mass t _ ht,one_mul]
  exact uniformInterval_mass

theorem cubeDensity_mass {d:ℕ} {t:ℝ} (ht:0<t):∫ x:R245.HeatSpace d,cubeDensity t x=1:=by
  unfold cubeDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [intervalDensity_mass ht]

theorem cubeDensity_integrable {d:ℕ} {t:ℝ} (ht:0<t):Integrable (cubeDensity (d:=d) t):=by
  unfold cubeDensity
  simpa [volume_pi] using (Integrable.fin_nat_prod (fun i:Fin d=>intervalDensity_integrable ht))

theorem cubeDensity_log_formula {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d):
    Real.log (cubeDensity t x)=∑ i:Fin d,Real.log (intervalDensity t (x i)):=by
  unfold cubeDensity
  exact Real.log_prod _ _ fun i _=>(intervalDensity_pos ht (x i)).ne'

theorem cubeDensity_log_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (j:Fin d):
    HasDerivAt (fun h=>Real.log (cubeDensity t (R245.coordLine x j h))) (cubeScore t j x) 0:=by
  have he:(fun h=>Real.log (cubeDensity t (R245.coordLine x j h)))=
      fun h=>(∑ i∈Finset.univ.erase j,Real.log (intervalDensity t (x i)))+Real.log (intervalDensity t (x j+h)):=by
    funext h
    rw [cubeDensity_log_formula ht,←Finset.sum_erase_add _ _ (Finset.mem_univ j),R245.coordLine_same]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn:i≠j:=Finset.ne_of_mem_erase hi
    simp [R245.coordLine,hn]
  rw [he]
  have H:= (interval_logDensity_hasDerivAt ht (x j)).comp_of_eq (0:ℝ) (hasDerivAt_const 0 (x j) |>.add (hasDerivAt_id 0)) (by simp)
  simp only [Function.comp_def,id_eq,zero_add,mul_one] at H
  simpa [Function.comp_def,cubeScore,intervalScore] using H.const_add (∑ i∈Finset.univ.erase j,Real.log (intervalDensity t (x i)))

theorem cubeScore_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (i j:Fin d):
    HasDerivAt (fun h=>cubeScore t j (R245.coordLine x i h))
      (if i=j then -posteriorCurvature t (x j) else 0) 0:=by
  by_cases hj:i=j
  · subst j
    simp only [if_pos rfl,cubeScore,R245.coordLine_same]
    have H:=(intervalScore_hasDerivAt ht (x i)).comp_of_eq (0:ℝ) ((hasDerivAt_const 0 (x i)).add (hasDerivAt_id 0)) (by simp)
    simpa [Function.comp_def] using H
  · simp [cubeScore,R245.coordLine,Ne.symm hj,hj]
    exact hasDerivAt_const _ _

end
end R248.Actual
