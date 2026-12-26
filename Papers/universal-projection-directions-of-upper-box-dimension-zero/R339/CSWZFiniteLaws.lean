import R339.CSWZLindebergSum
import R339.CSWZFiniteCovariance
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [MeasurableSpace E]

def finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E):Measure E:=
  ∑i∈S,ENNReal.ofReal (w i) • Measure.dirac (X i)

lemma finiteLaw_probability (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):IsProbabilityMeasure (finiteLaw S w X):=by
  constructor
  unfold finiteLaw
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg hw,hS,ENNReal.ofReal_one]
  
variable [NormedAddCommGroup E] [MeasurableSingletonClass E]
lemma finiteLaw_integrable (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→ℝ):
    Integrable f (finiteLaw S w X):=by
  unfold finiteLaw
  exact integrable_finset_sum_measure.mpr fun i hi=>
    (integrable_dirac (f:=f) (a:=X i) (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(f:E→ℝ):
    (∫x,f x ∂finiteLaw S w X)=∑i∈S,w i*f (X i):=by
  unfold finiteLaw
  rw [integral_finset_sum_measure (fun i hi=>(integrable_dirac (f:=f) (a:=X i) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i hi),smul_eq_mul]

variable [NormedSpace ℝ E]
lemma finiteLaw_centered_mean (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1)(L:E→L[ℝ]ℝ):
    (∫x,L x ∂finiteLaw S w (fun i=>X i-finiteMean S w X))=0:=by
  rw [integral_finiteLaw S w _ hw]
  simp_rw [map_sub,mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hS,one_mul]
  unfold finiteMean
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  ring

lemma finiteLaw_centered_second (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,(L x)^2 ∂finiteLaw S w (fun i=>X i-finiteMean S w X))=
      ∑i∈S,w i*(L (X i-finiteMean S w X))^2:=
  integral_finiteLaw S w _ hw _

end
end R339.CSWZ
