import R339.CSWZFiniteLaws
import Mathlib.Probability.Distributions.Gaussian.Basic
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def rankOneMap (x:E):ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight x
def rankOneGaussian (x:E)(v:ℝ≥0):Measure E:=(gaussianReal 0 v).map (rankOneMap x)

instance rankOneGaussian_gaussian (x:E)(v:ℝ≥0):IsGaussian (rankOneGaussian x v):=by
  unfold rankOneGaussian
  infer_instance

lemma rankOneGaussian_projection (x:E)(v:ℝ≥0)(L:E→L[ℝ]ℝ):
    (rankOneGaussian x v).map L=gaussianReal 0 (((L x)^2).toNNReal*v):=by
  unfold rankOneGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal 0 v).map (L.comp (rankOneMap x))=_
  rw [gaussianReal_map_continuousLinearMap]
  simp [rankOneMap]

def gaussianSum (l:List I)(v:I→ℝ≥0)(X:I→E):Measure E:=
  sumLaw (l.map (fun i=>rankOneGaussian (X i) (v i)))

instance gaussianSum_gaussian (l:List I)(v:I→ℝ≥0)(X:I→E):
    IsGaussian (gaussianSum l v X):=by
  induction l with
  |nil=>simp only [gaussianSum,List.map_nil,sumLaw];infer_instance
  |cons i l ih=>
    change IsGaussian (rankOneGaussian (X i) (v i)∗gaussianSum l v X)
    infer_instance

lemma gaussianSum_projection (l:List I)(v:I→ℝ≥0)(X:I→E)(L:E→L[ℝ]ℝ):
    (gaussianSum l v X).map L=gaussianReal 0 ((l.map fun i=>((L (X i))^2).toNNReal*v i).sum):=by
  induction l with
  |nil=>simp [gaussianSum,sumLaw,Measure.map_dirac (by fun_prop:Measurable L),gaussianReal_zero_var]
  |cons i l ih=>
    simp only [List.map_cons,List.sum_cons]
    change (rankOneGaussian (X i) (v i)∗gaussianSum l v X).map L=_
    rw [Measure.map_conv_continuousLinearMap L,rankOneGaussian_projection,ih,gaussianReal_conv_gaussianReal,zero_add]

def gaussianFinite (S:Finset I)(w:I→ℝ)(X:I→E):Measure E:=
  gaussianSum S.toList (fun i=>(w i).toNNReal) X
instance gaussianFinite_gaussian (S:Finset I)(w:I→ℝ)(X:I→E):IsGaussian (gaussianFinite S w X):=by
  unfold gaussianFinite;infer_instance

lemma gaussianFinite_projection (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (gaussianFinite S w X).map L=gaussianReal 0 (∑i∈S,w i*(L (X i))^2).toNNReal:=by
  unfold gaussianFinite
  rw [gaussianSum_projection,Finset.sum_map_toList]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _))]
  simp only [NNReal.coe_sum,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]
  exact Finset.sum_congr rfl fun i hi=>by rw [Real.coe_toNNReal _ (hw i hi),mul_comm]

lemma gaussianFinite_mean (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,L x ∂gaussianFinite S w X)=0:=by
  calc
    _=∫x:ℝ,x ∂(gaussianFinite S w X).map L:=(integral_map (by fun_prop) (by fun_prop)).symm
    _=_:=by rw [gaussianFinite_projection S w X hw L,integral_id_gaussianReal]

lemma gaussian_real_center_second (v:ℝ≥0): (∫x:ℝ,x^2 ∂gaussianReal 0 v)=(v:ℝ):=by
  have H:=variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at H
  simpa using H

lemma gaussianFinite_second (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,(L x)^2 ∂gaussianFinite S w X)=∑i∈S,w i*(L (X i))^2:=by
  calc
    _=∫x:ℝ,x^2 ∂(gaussianFinite S w X).map L:=(integral_map (f:=fun x:ℝ=>x^2) (by fun_prop) (by fun_prop)).symm
    _=_:=by rw [gaussianFinite_projection S w X hw L,gaussian_real_center_second,Real.coe_toNNReal _ (Finset.sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _))]

/-- The actual centered finite law and the covariance-matched
Gaussian sum have exactly matching every real linear first and
second moment. The Gaussian has a genuine convolution law, not a
formal placeholder for a central limit theorem. -/
theorem finite_gaussian_dual_matching [MeasurableSingletonClass E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    let Y:=fun i=>X i-finiteMean S w X
    let μ:=finiteLaw S w Y
    let ν:=gaussianFinite S w Y
    (∀L:E→L[ℝ]ℝ,(∫x,L x ∂μ)=∫x,L x ∂ν)∧
    (∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν):=by
  dsimp only
  constructor
  · intro L
    rw [finiteLaw_centered_mean S w X hw hS,gaussianFinite_mean _ _ _ hw]
  · intro L
    rw [finiteLaw_centered_second S w X hw,gaussianFinite_second _ _ _ hw]

end
end R339.CSWZ
