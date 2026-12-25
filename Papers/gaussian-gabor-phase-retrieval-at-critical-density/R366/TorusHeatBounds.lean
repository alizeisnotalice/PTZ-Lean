import R366.HeatPointwise
import R366.TorusCoordinates
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology Interval ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance torusHeatBoundsMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance torusHeatBoundsHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusHeatBoundsProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def heat2(t:ℝ)(z:Torus2):ℂ := heat1 t (z 0)*heat1 t (z 1)

def heatFactor:ℝ := heatTailC^2/(4*Real.pi)

lemma heatFactor_nonneg:0≤heatFactor:=by unfold heatFactor;positivity

theorem heat2_bound {t:ℝ} (ht:0<t) (ht1:t≤1) (z:Torus2):
    ‖heat2 t z‖≤(heatFactor/t)*Real.exp (-(torusRad z)^2/(8*t)) := by
  have H0:=heat1_bound ht ht1 (centerRep_abs (z 0))
  have H1:=heat1_bound ht ht1 (centerRep_abs (z 1))
  rw [centerRep_coe] at H0 H1
  rw [heat2,norm_mul]
  calc
    _≤((heatTailC/Real.sqrt (4*Real.pi*t))*Real.exp (-(centerRep (z 0))^2/(8*t)))*
     ((heatTailC/Real.sqrt (4*Real.pi*t))*Real.exp (-(centerRep (z 1))^2/(8*t))) :=
       mul_le_mul H0 H1 (norm_nonneg _) (mul_nonneg (div_nonneg heatTail_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
    _= _:=by
      rw [torusRad_sq,heatFactor]
      have h:0<4*Real.pi*t:=by positivity
      have hSq:=Real.sq_sqrt h.le
      have hRT:Real.sqrt (4*Real.pi*t)≠0:=ne_of_gt (Real.sqrt_pos.2 h)
      rw [show -((centerRep (z 0))^2+(centerRep (z 1))^2)/(8*t)=
         -(centerRep (z 0))^2/(8*t) + -(centerRep (z 1))^2/(8*t) by ring,Real.exp_add]
      have hAlg:(heatTailC / Real.sqrt (4*Real.pi*t) * Real.exp (-(centerRep (z 0))^2/(8*t)))*
          (heatTailC / Real.sqrt (4*Real.pi*t) * Real.exp (-(centerRep (z 1))^2/(8*t))) =
          (heatTailC^2/(Real.sqrt (4*Real.pi*t))^2)*(Real.exp (-(centerRep (z 0))^2/(8*t))*Real.exp (-(centerRep (z 1))^2/(8*t))) := by ring
      rw [hAlg,hSq]
      ring

lemma heat1_continuous {t:ℝ} (ht:0<t):Continuous (heat1 t) := by
  let f(k:ℤ):C(UnitAddCircle,ℂ):=(Real.exp (-4*Real.pi^2*t*(k:ℝ)^2):ℂ) • fourier k
  have hS:Summable f := by
    apply Summable.of_norm
    apply (heatTerm_summable ht).congr
    intro k
    dsimp[f]
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    have H:‖fourier (T:=1) k‖=1:=fourier_norm _
    rw [H,mul_one]
  have hF:heat1 t=(∑' k:ℤ,f k):=by
    funext z
    rw [←ContinuousMap.tsum_apply hS]
    rfl
  rw [hF]
  exact ContinuousMap.continuous _

lemma heat2_continuous {t:ℝ} (ht:0<t):Continuous (heat2 t):=
  ((heat1_continuous ht).comp (continuous_apply 0)).mul ((heat1_continuous ht).comp (continuous_apply 1))

lemma heat1_real {t:ℝ} (ht:0<t) (u:UnitAddCircle):conj (heat1 t u)=heat1 t u:=by
  rw [←centerRep_coe u,heat1_coe_eq_gaussian ht]
  simp

lemma heat2_real {t:ℝ} (ht:0<t) (z:Torus2):conj (heat2 t z)=heat2 t z:=by
  simp [heat2,heat1_real ht]

/-- Gaussian elementary bound used to avoid unneeded exact moment formulas. -/
lemma exp_weight_bound {t r:ℝ} (ht:0<t) (hr:0≤r):
    r^2*Real.exp (-r^2/(4*t))≤(8*t)*Real.exp (-r^2/(8*t)) := by
  let u:=r^2/(8*t)
  have hu:0≤u:=by dsimp[u];positivity
  have hU:u≤Real.exp u:=by linarith [Real.add_one_le_exp u]
  have hExp:u*Real.exp (-u)≤1 := by
    have H:=mul_le_mul_of_nonneg_right hU (Real.exp_nonneg (-u))
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    exact H
  have he:r^2=8*t*u:=by dsimp[u];field_simp [ne_of_gt ht]
  calc
    _=(8*t)*(u*Real.exp (-u))*Real.exp (-u):=by
       rw [show -r^2/(4*t)= -u+ -u by dsimp[u];ring,Real.exp_add]
       rw [he];ring
    _≤8*t*Real.exp (-r^2/(8*t)):=by
       have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity:0≤8*t)) (Real.exp_nonneg (-u))
       simpa [u,neg_div] using H

lemma heat2_weight_square {t:ℝ} (ht:0<t) (ht1:t≤1) (z:Torus2):
    (torusRad z)^2*‖heat2 t z‖^2≤(8*heatFactor^2/t)*Real.exp (-(torusRad z)^2/(8*t)) := by
  have hK:=heat2_bound ht ht1 z
  have hR:=torusRad_nonneg z
  have hH:0≤(heatFactor/t)*Real.exp (-(torusRad z)^2/(8*t)):=mul_nonneg (div_nonneg heatFactor_nonneg ht.le) (Real.exp_nonneg _)
  have hSq:=pow_le_pow_left₀ (norm_nonneg (heat2 t z)) hK 2
  calc
    _≤(torusRad z)^2*((heatFactor/t)*Real.exp (-(torusRad z)^2/(8*t)))^2:=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _=(heatFactor/t)^2*((torusRad z)^2*Real.exp (-(torusRad z)^2/(4*t))):=by
      rw [mul_pow,←Real.exp_nat_mul]
      have he:((2:ℕ):ℝ)*(-(torusRad z)^2/(8*t))= -(torusRad z)^2/(4*t):=by push_cast;ring
      rw [he]
      ring
    _≤(heatFactor/t)^2*(8*t*Real.exp (-(torusRad z)^2/(8*t))):=
      mul_le_mul_of_nonneg_left (exp_weight_bound ht hR) (by positivity)
    _=_:=by field_simp [ne_of_gt ht];ring

lemma torus_gaussian_integral_bound {b:ℝ} (hb:0<b):
    (∫ z:Torus2, Real.exp (-b*(torusRad z)^2))≤Real.pi/b := by
  let g(u:UnitAddCircle):ℝ:=Real.exp (-b*(centerRep u)^2)
  have hg:Measurable g:=Real.continuous_exp.measurable.comp ((centerRep_measurable.pow_const 2).const_mul (-b))
  have hI:Integrable g:= by
    refine Integrable.mono' (integrable_const (1:ℝ)) hg.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun u=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg (centerRep u))]))
  have H: (∫ z:Torus2,Real.exp (-b*(torusRad z)^2))=(∫ u:UnitAddCircle,g u)^2 := by
    calc
      _=∫ z:Torus2,∏ i:Fin 2,g (z i):=by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        change Real.exp (-b*(torusRad z)^2)=∏ i:Fin 2,g (z i)
        rw [Fin.prod_univ_two,torusRad_sq]
        unfold g
        rw [←Real.exp_add]
        congr 1;ring
      _= _:=by rw [integral_fintype_prod_volume_eq_prod,Fin.prod_univ_two,pow_two]
  rw [H]
  have hG:=centerRep_integral (fun x=>Real.exp (-b*x^2))
  have hle:(∫ u:UnitAddCircle,g u)≤Real.sqrt (Real.pi/b):=by
    unfold g
    rw [hG,←integral_gaussian b]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb) (Filter.Eventually.of_forall fun _=>Real.exp_nonneg _)
  have h0:0≤∫ u:UnitAddCircle,g u:=integral_nonneg (fun _=>Real.exp_nonneg _)
  exact (pow_le_pow_left₀ h0 hle 2).trans_eq (Real.sq_sqrt (by positivity))

/-- Actual weighted squared heat norm bounded uniformly down to t=0. -/
theorem heat2_weight_integral_bound {t:ℝ} (ht:0<t) (ht1:t≤1):
    (∫ z:Torus2,(torusRad z)^2*‖heat2 t z‖^2)≤64*Real.pi*heatFactor^2:=by
  have hb:0<1/(8*t):=by positivity
  have hG:=torus_gaussian_integral_bound hb
  have hEq:(fun z:Torus2=>Real.exp (-(torusRad z)^2/(8*t)))=
      fun z:Torus2=>Real.exp (-(1/(8*t))*(torusRad z)^2):=by funext z;congr 1;ring
  calc
    _≤∫ z:Torus2,(8*heatFactor^2/t)*Real.exp (-(torusRad z)^2/(8*t)):=by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>by positivity))
        _ (Filter.Eventually.of_forall (heat2_weight_square ht ht1))
      have hM:Measurable (fun z:Torus2=>Real.exp (-(torusRad z)^2/(8*t))):=Real.continuous_exp.measurable.comp ((torusRad_measurable.pow_const 2).neg.div_const _)
      apply Integrable.const_mul
      exact Integrable.mono' (integrable_const (1:ℝ)) hM.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)];exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    _≤(8*heatFactor^2/t)*(Real.pi/(1/(8*t))):=by
      rw [integral_const_mul,hEq]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    _=_:=by field_simp [ne_of_gt ht];ring

/-- Actual weighted heat norm off any fixed neighborhood tends to zero. -/
theorem heat2_weight_tail_bound {t η:ℝ} (ht:0<t) (ht1:t≤1) (hη:0<η):
    (∫ z in {z:Torus2|η≤torusRad z},(torusRad z)^2*‖heat2 t z‖^2)
        ≤(128*Real.pi*heatFactor^2)*Real.exp (-η^2/(16*t)) := by
  let A: Set Torus2:={z|η≤torusRad z}
  have hA:MeasurableSet A:=measurableSet_le measurable_const torusRad_measurable
  have hP:∀ z∈A,(torusRad z)^2*‖heat2 t z‖^2≤
      ((8*heatFactor^2/t)*Real.exp (-η^2/(16*t)))*Real.exp (-(torusRad z)^2/(16*t)) := by
    intro z hz
    have hr:η≤torusRad z:=hz
    have hE:Real.exp (-(torusRad z)^2/(16*t))≤Real.exp (-η^2/(16*t)):=by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hη.le hr 2)) (by positivity)
    calc
      _≤(8*heatFactor^2/t)*Real.exp (-(torusRad z)^2/(8*t)):=heat2_weight_square ht ht1 z
      _=(8*heatFactor^2/t)*Real.exp (-(torusRad z)^2/(16*t))*Real.exp (-(torusRad z)^2/(16*t)):=by
        rw [mul_assoc,←Real.exp_add]
        congr 1;ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (Real.exp_nonneg _)
  have hM:Measurable (fun z:Torus2=>Real.exp (-(torusRad z)^2/(16*t))):=
    Real.continuous_exp.measurable.comp ((torusRad_measurable.pow_const 2).neg.div_const _)
  have hInt:Integrable (fun z:Torus2=>Real.exp (-(torusRad z)^2/(16*t))) := by
    exact Integrable.mono' (integrable_const (1:ℝ)) hM.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)];exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  have hG:=torus_gaussian_integral_bound (by positivity : 0<1/(16*t))
  have hEq:(fun z:Torus2=>Real.exp (-(torusRad z)^2/(16*t)))=
      (fun z:Torus2=>Real.exp (-(1/(16*t))*(torusRad z)^2)):=by funext z;congr 1;ring
  change (∫ z in A,(torusRad z)^2*‖heat2 t z‖^2)≤_
  calc
    _≤∫ z in A,((8*heatFactor^2/t)*Real.exp (-η^2/(16*t)))*Real.exp (-(torusRad z)^2/(16*t)):=by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>by positivity)
        (hInt.const_mul _).integrableOn
      exact (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall hP)
    _≤∫ z:Torus2,((8*heatFactor^2/t)*Real.exp (-η^2/(16*t)))*Real.exp (-(torusRad z)^2/(16*t)):=
      setIntegral_le_integral (hInt.const_mul _) (Filter.Eventually.of_forall (fun _=>by positivity))
    _≤((8*heatFactor^2/t)*Real.exp (-η^2/(16*t)))*(Real.pi/(1/(16*t))):=by
      rw [integral_const_mul,hEq]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    _=_:=by field_simp [ne_of_gt ht];ring

end
end R366
