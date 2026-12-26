import Directional.ActualSchwartzDensityReceiver
import Directional.SequenceInterpolation
import Directional.ProductProfile
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasureSpace V][BorelSpace V]
  [(volume:Measure V).IsAddHaarMeasure]

def multiAxisStrong : (n:ℕ)→(Fin n→V)→(V→ℝ≥0∞)→V→ℝ≥0∞
  | 0, _ => id
  | n+1, u =>lineMax {u 0} ∘ multiAxisStrong n (fun i=>u i.succ)

theorem multiAxisStrong_measurable (n:ℕ)(u:Fin n→V):PositiveMeasurable (multiAxisStrong n u):=by
  induction n with
  |zero=>exact fun hf=>hf
  |succ n ih=>
    intro f hf
    exact actual_lineMax_singleton_measurable (ih _ hf) (u 0)

theorem multiAxisStrong_monotone (n:ℕ)(u:Fin n→V):PositiveMonotone (multiAxisStrong n u):=by
  induction n with
  |zero=>exact fun h=>h
  |succ n ih=>exact fun h=>lineMax_monotone_data {u 0} (ih _ h)

theorem multiAxisStrong_multiplicative (n:ℕ)(u:Fin n→V):PositiveMultiplicative (multiAxisStrong n u):=by
  induction n with
  |zero=>intro f g hf hg a b ha hb hab x;exact le_rfl
  |succ n ih=>
    exact PositiveMultiplicative.compose (lineMax_multiplicative {u 0}) (ih _)
      (multiAxisStrong_measurable n _) (lineMax_monotone_data {u 0})

theorem multiAxisStrong_energy (n:ℕ)(u:Fin n→V){p:ℝ}(hp:1<p)(f:V→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,(multiAxisStrong n u f x)^p)≤(ENNReal.ofReal ((realStrongC p)^p))^n*(∫⁻ x,f x^p):=by
  induction n with
  |zero=>simp [multiAxisStrong]
  |succ n ih=>
    let g:=multiAxisStrong n (fun i:Fin n=>u i.succ) f
    have hg:Measurable g:=multiAxisStrong_measurable n _ hf
    have H:=kernelAxisStrong hp (u 0) hg
    have H0:=ih (fun i:Fin n=>u i.succ)
    change (∫⁻ x,lineMax {u 0} g x^p)≤_
    exact H.trans ((mul_le_mul_left' H0 _).trans_eq (by rw [pow_succ];ac_rfl))

theorem productAxisAverage_le_multiAxisStrong (n:ℕ)(u:Fin n→V)(r:Fin n→PosRadius)
    (f:V→ℝ≥0∞)(hf:Measurable f)(x:V):
    productAxisAverage u r f x ≤ multiAxisStrong n u f x:=by
  induction n generalizing x with
  |zero=>unfold productAxisAverage multiAxisStrong;simp
  |succ n ih=>
    rw [productAxisAverage_succ u r f hf]
    refine (dyadicProbability_axisConv_le_max (r 0) (u 0) _ x).trans ?_
    have h:=ih (fun i:Fin n=>u i.succ) (fun i:Fin n=>r i.succ)
    exact lineMax_monotone_data {u 0} h x

def coordinateStrong (d:ℕ):(EVec d→ℝ≥0∞)→EVec d→ℝ≥0∞:=
  multiAxisStrong d (fun i=> -EuclideanSpace.single i (1:ℝ))

theorem coordinateStrong_measurable (d:ℕ):PositiveMeasurable (coordinateStrong d):=multiAxisStrong_measurable d _
theorem coordinateStrong_monotone (d:ℕ):PositiveMonotone (coordinateStrong d):=multiAxisStrong_monotone d _
theorem coordinateStrong_multiplicative (d:ℕ):PositiveMultiplicative (coordinateStrong d):=multiAxisStrong_multiplicative d _

def coordinateEnergyC (d:ℕ)(p:ℝ):ℝ≥0∞:=(ENNReal.ofReal ((realStrongC p)^p))^d

theorem coordinateStrong_energy (d:ℕ){p:ℝ}(hp:1<p)(f:EVec d→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,coordinateStrong d f x^p)≤coordinateEnergyC d p*(∫⁻ x,f x^p):=
  multiAxisStrong_energy d _ hp f hf

theorem productAxisAverage_le_coordinateStrong (d:ℕ)(r:Fin d→PosRadius)(f:EVec d→ℝ≥0∞)(hf:Measurable f)(x:EVec d):
    productAxisAverage (fun i=> -EuclideanSpace.single i (1:ℝ)) r f x ≤ coordinateStrong d f x:=
  productAxisAverage_le_multiAxisStrong d _ r f hf x

/-- The same norm constant works on the entire measurable representative
class as well as all measurable functions; every axis stage is actual. -/
theorem multiAxisStrong_ae (n:ℕ)(u:Fin n→V){f g:V→ℝ≥0∞}(hfg:f=ᵐ[volume]g):
    multiAxisStrong n u f=ᵐ[volume]multiAxisStrong n u g:=by
  induction n with
  |zero=>exact hfg
  |succ n ih=>exact actual_single_axis_ae_invariant volume _ (ih _)

theorem coordinateStrong_strongEnergy (d:ℕ){p:ℝ}(hp:1<p):
    StrongEnergy (coordinateStrong d) volume p ((realStrongC p)^d):=by
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:coordinateStrong d f=ᵐ[volume]coordinateStrong d g:=multiAxisStrong_ae _ _ hf.ae_eq_mk
  refine ⟨(coordinateStrong_measurable d hg).aemeasurable.congr hfg.symm,?_⟩
  have hE1:(∫⁻ x,coordinateStrong d f x^p)=(∫⁻ x,coordinateStrong d g x^p):=lintegral_congr_ae (hfg.fun_comp (fun x=>x^p))
  have hE2:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun x=>x^p))
  rw [hE1,hE2]
  have hC:ENNReal.ofReal (((realStrongC p)^d)^p)=coordinateEnergyC d p:=by
    unfold coordinateEnergyC
    rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (realStrongC_nonneg p hp) _)]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (realStrongC_nonneg p hp),
      ←Real.rpow_mul (realStrongC_nonneg p hp),mul_comm (d:ℝ)]
  rw [hC]
  exact coordinateStrong_energy d hp g hg
end
end Directional
