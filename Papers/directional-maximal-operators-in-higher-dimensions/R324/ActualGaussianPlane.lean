import R324.ActualCircularShift
import Mathlib.Probability.Distributions.Gaussian.Real
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2200000

def gaussianCoords (p:ℝ×ℝ):Plane:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![p.1,p.2]
lemma gaussianCoords_measurable:Measurable gaussianCoords:=by
  unfold gaussianCoords
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable.comp
  exact measurable_pi_lambda _ (fun i=>by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd)
lemma gaussianCoords_inner (p:ℝ×ℝ)(ξ:Plane):⟪gaussianCoords p,ξ⟫=p.1*ξ 0+p.2*ξ 1:=by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [gaussianCoords]
  ring
lemma gaussianCoords_add (p q:ℝ×ℝ):gaussianCoords (p+q)=gaussianCoords p+gaussianCoords q:=by
  unfold gaussianCoords
  ext i
  fin_cases i <;> rfl
lemma gaussianCoords_neg (p:ℝ×ℝ):gaussianCoords (-p)=-gaussianCoords p:=by
  unfold gaussianCoords
  ext i
  fin_cases i <;> rfl

def planeGaussian (v:ℝ≥0):Measure Plane:=
  Measure.map gaussianCoords ((gaussianReal 0 v).prod (gaussianReal 0 v))
instance planeGaussian_probability (v:ℝ≥0):IsProbabilityMeasure (planeGaussian v):=
  isProbabilityMeasure_map gaussianCoords_measurable.aemeasurable

lemma gaussianReal_fourier_phase (v:ℝ≥0)(w:ℝ):
    (∫x,cexp (↑(-2*π*x*w)*I) ∂gaussianReal 0 v)=((Real.exp (-2*π^2*(v:ℝ)*w^2)):ℂ):=by
  have h:=complexMGF_id_gaussianReal (μ:=0) (v:=v) ((-2:ℂ)*(π:ℂ)*(w:ℂ)*I)
  unfold complexMGF at h
  have hE:∀x:ℝ,cexp (↑(-2*π*x*w)*I)=cexp ((-2:ℂ)*(π:ℂ)*(w:ℂ)*I*(x:ℂ)):=by
    intro x
    congr 1
    push_cast
    ring
  simp_rw [hE]
  simp only [id_eq] at h ⊢
  rw [h,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [mul_pow,mul_pow,mul_pow,Complex.I_sq]
  ring

def gaussianMultiplier (v:ℝ≥0)(ξ:Plane):ℂ:=shiftMultiplier (planeGaussian v) (fun _=>1) id ξ

theorem actual_gaussianMultiplier (v:ℝ≥0)(ξ:Plane):
    gaussianMultiplier v ξ=((Real.exp (-2*π^2*(v:ℝ)*‖ξ‖^2)):ℂ):=by
  unfold gaussianMultiplier shiftMultiplier planeGaussian
  simp only [one_mul,id_eq]
  have hM:Measurable (fun z:Plane=>cexp (↑(-2*π*⟪z,ξ⟫)*I)):=by
    have hI:Measurable (fun z:Plane=>⟪z,ξ⟫):=continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)
    exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hI)).mul_const I)
  rw [integral_map gaussianCoords_measurable.aemeasurable hM.aestronglyMeasurable]
  simp_rw [gaussianCoords_inner]
  have hP:∀p:ℝ×ℝ,cexp (↑(-2*π*(p.1*ξ 0+p.2*ξ 1))*I)=
      cexp (↑(-2*π*p.1*ξ 0)*I)*cexp (↑(-2*π*p.2*ξ 1)*I):=by
    intro p
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hP]
  have hI (w:ℝ):Integrable (fun x:ℝ=>cexp (↑(-2*π*x*w)*I)) (gaussianReal 0 v):=by
    apply (integrable_const (1:ℝ)).mono' (show Continuous (fun x:ℝ=>cexp (↑(-2*π*x*w)*I)) by fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [Complex.norm_exp];simp
  rw [integral_prod _ ((hI (ξ 0)).mul_prod (hI (ξ 1)))]
  simp_rw [integral_const_mul,integral_mul_const,gaussianReal_fourier_phase,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ),Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  ring

lemma planeGaussian_symmetric (v:ℝ≥0):Measure.map (fun x:Plane=>-x) (planeGaussian v)=planeGaussian v:=by
  unfold planeGaussian
  rw [Measure.map_map (by fun_prop) gaussianCoords_measurable]
  have he:((fun x:Plane=>-x)∘gaussianCoords)=gaussianCoords∘(fun p:ℝ×ℝ=>(-p.1,-p.2)):=by
    funext p
    exact (gaussianCoords_neg p).symm
  rw [he,←Measure.map_map gaussianCoords_measurable (measurable_fst.neg.prodMk measurable_snd.neg)]
  change Measure.map gaussianCoords (Measure.map (Prod.map (fun a:ℝ=>-a) (fun b:ℝ=>-b)) ((gaussianReal 0 v).prod (gaussianReal 0 v)))=_
  rw [←Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  simp [gaussianReal_map_neg]
end
end R324
