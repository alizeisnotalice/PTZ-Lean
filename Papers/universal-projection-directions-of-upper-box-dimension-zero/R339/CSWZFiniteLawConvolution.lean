import R339.CSWZCovarianceRank
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {I J K E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma lintegral_finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→ℝ≥0∞):
    (∫⁻x,f x ∂finiteLaw S w X)=∑i∈S,ENNReal.ofReal (w i)*f (X i):=by
  unfold finiteLaw
  rw [lintegral_finset_sum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

lemma finiteLaw_apply_real (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)
    (s:Set E)(hs:MeasurableSet s):
    (finiteLaw S w X).real s=∑i∈S.filter (fun i=>X i∈s),w i:=by
  unfold finiteLaw Measure.real
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ hs,Set.indicator,Pi.one_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter,←ENNReal.ofReal_sum_of_nonneg (fun i hi=>hw i (Finset.mem_filter.mp hi).1),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi=>hw i (Finset.mem_filter.mp hi).1)]

/-- Genuine coalescence of coincident atoms under a finite
pushforward: no injectivity assumption on the original atom map. -/
lemma finiteLaw_coalesce (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i):
    finiteLaw S w X=finiteLaw (S.image X) (pushWeight S w X) id:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_finiteLaw,lintegral_finiteLaw]
  unfold pushWeight
  calc
    _=∑x∈S.image X,∑i∈S.filter (fun i=>X i=x),ENNReal.ofReal (w i)*f (X i):=
      (Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem X hi) _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>hw i (Finset.mem_filter.mp hi).1),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2];rfl

lemma finiteLaw_convolution_prod (S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→E)(Y:J→E)
    (hw:∀i∈S,0≤w i)(hv:∀j∈T,0≤v j)(hS:∑i∈S,w i=1)(hT:∑j∈T,v j=1):
    finiteLaw S w X∗finiteLaw T v Y=
      finiteLaw (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2):=by
  haveI:=finiteLaw_probability S w X hw hS
  haveI:=finiteLaw_probability T v Y hv hT
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,lintegral_finiteLaw,lintegral_finiteLaw,Finset.sum_product]
  simp_rw [lintegral_finiteLaw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_mul (hw i hi),mul_assoc]

/-- Finite probability distribution on actual points, where
coincident atoms have already been coalesced. -/
structure FinProbability (E:Type*) where
  points:Finset E
  weights:E→ℝ
  nonneg:∀x∈points,0≤weights x
  mass:∑x∈points,weights x=1

def FinProbability.law (P:FinProbability E):Measure E:=finiteLaw P.points P.weights id
instance FinProbability.probability (P:FinProbability E):IsProbabilityMeasure P.law:=
  finiteLaw_probability _ _ _ P.nonneg P.mass

def FinProbability.ofAtoms (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):FinProbability E where
  points:=S.image X
  weights:=pushWeight S w X
  nonneg:=fun x _=>pushWeight_nonneg S w X hw x
  mass:=by rw [pushWeight_sum,hS]

lemma FinProbability.ofAtoms_law (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    (FinProbability.ofAtoms S w X hw hS).law=finiteLaw S w X:=
  (finiteLaw_coalesce S w X hw).symm

def FinProbability.conv (P Q:FinProbability E):FinProbability E:=
  FinProbability.ofAtoms (P.points×ˢQ.points) (fun p=>P.weights p.1*Q.weights p.2)
    (fun p=>p.1+p.2)
    (fun p hp=>mul_nonneg (P.nonneg _ (Finset.mem_product.mp hp).1) (Q.nonneg _ (Finset.mem_product.mp hp).2))
    (by rw [Finset.sum_product];simp_rw [←Finset.mul_sum,Q.mass,mul_one];exact P.mass)

lemma FinProbability.conv_law (P Q:FinProbability E):(P.conv Q).law=P.law∗Q.law:=by
  unfold FinProbability.conv
  rw [FinProbability.ofAtoms_law]
  exact (finiteLaw_convolution_prod P.points Q.points P.weights Q.weights id id P.nonneg Q.nonneg P.mass Q.mass).symm

def FinProbability.zero:FinProbability E where
  points:={0}
  weights:=fun _=>1
  nonneg:=fun x hx=>zero_le_one
  mass:=by simp

lemma FinProbability.zero_law:(FinProbability.zero (E:=E)).law=Measure.dirac 0:=by
  unfold FinProbability.zero FinProbability.law
  simp [finiteLaw]

variable [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
def FiniteArrayItem.finite (A:FiniteArrayItem I E):FinProbability E:=
  FinProbability.ofAtoms A.support A.weights A.centered A.weights_nonneg A.mass_one
lemma FiniteArrayItem.finite_law (A:FiniteArrayItem I E):A.finite.law=A.law:=
  FinProbability.ofAtoms_law _ _ _ _ _

def arrayFinite : List (FiniteArrayItem I E)→FinProbability E
  | []=>FinProbability.zero
  | A::L=>A.finite.conv (arrayFinite L)
lemma arrayFinite_law (l:List (FiniteArrayItem I E)):(arrayFinite l).law=arrayLaw l:=by
  induction l with
  |nil=>exact FinProbability.zero_law
  |cons A l ih=>
    change (A.finite.conv (arrayFinite l)).law=A.law∗arrayLaw l
    rw [FinProbability.conv_law,A.finite_law,ih]

end
end R339.CSWZ
