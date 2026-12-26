import R339.CSWZLocalEntropyGain
import R339.CSWZFiniteMixture
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E I J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma finiteLaw_map (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→E)(hf:Measurable f):
    (finiteLaw S w X).map f=finiteLaw S w (f∘X):=by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf,lintegral_finiteLaw,lintegral_finiteLaw]
  rfl

def FinProbability.map (P:FinProbability E)(f:E→E):FinProbability E:=
  FinProbability.ofAtoms P.points P.weights f P.nonneg P.mass

lemma FinProbability.map_law (P:FinProbability E)(f:E→E)(hf:Measurable f):
    (P.map f).law=P.law.map f:=by
  unfold FinProbability.map
  rw [FinProbability.ofAtoms_law]
  unfold FinProbability.law
  rw [finiteLaw_map _ _ _ _ hf]
  rfl

lemma FinProbability.map_entropy (P:FinProbability E)(f:E→E)(g:E→J):
    partitionEntropy (P.map f).points (P.map f).weights g=partitionEntropy P.points P.weights (g∘f):=by
  exact partitionEntropy_compose P.points P.weights f g

def FinProbability.convolveList : List (FinProbability E)→FinProbability E
  | []=>FinProbability.zero
  | P::L=>P.conv (FinProbability.convolveList L)
lemma FinProbability.convolveList_law (l:List (FinProbability E)):
    (FinProbability.convolveList l).law=sumLaw (l.map FinProbability.law):=by
  induction l with
  |nil=>exact FinProbability.zero_law
  |cons P L ih=>
    change (P.conv (FinProbability.convolveList L)).law=P.law∗sumLaw (L.map FinProbability.law)
    rw [FinProbability.conv_law,ih]

lemma measure_conv_affine (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν](t:ℝ)(c e:E):
    (μ.map (fun x=>t•x-c))∗(ν.map (fun y=>t•y-e))=(μ∗ν).map (fun z=>t•z-(c+e)):=by
  unfold Measure.conv
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [Function.comp_def,smul_add]
  abel

/-- Local probability laws with a genuine pairwise support
diameter bound (not an assumption about the mean). -/
structure LocalProbability (E:Type*) [NormedAddCommGroup E] where
  prob:FinProbability E
  diam:ℝ
  diam_nonneg:0≤diam
  bound:∀x∈prob.points,∀y∈prob.points,‖x-y‖≤diam

def LocalProbability.mean (P:LocalProbability E):E:=finiteMean P.prob.points P.prob.weights id
lemma LocalProbability.centered_bound (P:LocalProbability E)(x:E)(hx:x∈P.prob.points):
    ‖x-P.mean‖≤P.diam:=by
  have he:x-P.mean=∑y∈P.prob.points,P.prob.weights y • (x-y):=by
    unfold LocalProbability.mean finiteMean
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_smul,P.prob.mass,one_smul]
    rfl
  rw [he]
  calc
    _≤∑y∈P.prob.points,‖P.prob.weights y • (x-y)‖:=norm_sum_le _ _
    _≤∑y∈P.prob.points,P.prob.weights y*P.diam:=by
      apply Finset.sum_le_sum
      intro y hy
      rw [norm_smul,Real.norm_of_nonneg (P.prob.nonneg y hy)]
      exact mul_le_mul_of_nonneg_left (P.bound x hx y hy) (P.prob.nonneg y hy)
    _=_:=by rw [←Finset.sum_mul,P.prob.mass,one_mul]

lemma LocalProbability.scaled_mean (P:LocalProbability E)(t:ℝ):
    finiteMean P.prob.points P.prob.weights (fun x=>t•x)=t•P.mean:=by
  unfold LocalProbability.mean finiteMean
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact smul_comm _ _ _

def localScaledItem (P:LocalProbability E)(t:ℝ)(ht:0≤t):FiniteArrayItem E E where
  support:=P.prob.points
  weights:=P.prob.weights
  values:=fun x=>t•x
  radius:=t*P.diam
  radius_nonneg:=mul_nonneg ht P.diam_nonneg
  weights_nonneg:=P.prob.nonneg
  mass_one:=P.prob.mass
  centered_bound:=by
    intro x hx
    rw [P.scaled_mean,←smul_sub,norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (P.centered_bound x hx) ht

lemma localScaledItem_law (P:LocalProbability E)(t:ℝ)(ht:0≤t):
    (localScaledItem P t ht).law=P.prob.law.map (fun x=>t•x-t•P.mean):=by
  unfold FiniteArrayItem.law FinProbability.law
  rw [finiteLaw_map _ _ _ _ (by fun_prop)]
  congr 1
  funext x
  unfold FiniteArrayItem.centered
  change t•x-finiteMean P.prob.points P.prob.weights (fun y=>t•y)=t•x-t•P.mean
  rw [P.scaled_mean]

def localArrayShift (l:List (LocalProbability E))(t:ℝ):E:= (l.map fun P=>t•P.mean).sum

lemma localScaledArray_law (l:List (LocalProbability E))(t:ℝ)(ht:0≤t):
    arrayLaw (l.map fun P=>localScaledItem P t ht)=
    (FinProbability.convolveList (l.map LocalProbability.prob)).law.map (fun x=>t•x-localArrayShift l t):=by
  induction l with
  |nil=>
    simp [arrayLaw,sumLaw,FinProbability.convolveList,FinProbability.zero_law,localArrayShift,Measure.map_dirac (by fun_prop : Measurable (fun x:E=>t•x))]
  |cons P L ih=>
    change (localScaledItem P t ht).law∗arrayLaw (L.map fun P=>localScaledItem P t ht)=
      (P.prob.conv (FinProbability.convolveList (L.map LocalProbability.prob))).law.map (fun x=>t•x-(t•P.mean+localArrayShift L t))
    rw [FinProbability.conv_law,localScaledItem_law,ih]
    exact measure_conv_affine _ _ t _ _

lemma affine_gridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(t:ℝ)(ht:0<t)(c:E){h:ℝ}(hh:0<h)(x:E):
    orthGridCode b (fun i=>t*a i-basisCoord b i c) h (t•x-c)=orthGridCode b a (h/t) x:=by
  funext i
  unfold orthGridCode
  simp only [map_sub,map_smul,smul_eq_mul]
  congr 1
  field_simp
  ring

/-- Exact scaling and translation transfer for the actual
finite-array entropy, including its nonzero mean shift. -/
theorem localScaledArray_entropy {d:ℕ}(l:List (LocalProbability E))(t:ℝ)(ht:0<t)
    (b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h):
    orthGridEntropy (arrayFinite (l.map fun P=>localScaledItem P t ht.le)) b
      (fun i=>t*a i-basisCoord b i (localArrayShift l t)) h=
    orthGridEntropy (FinProbability.convolveList (l.map LocalProbability.prob)) b a (h/t):=by
  let P:=FinProbability.convolveList (l.map LocalProbability.prob)
  let F:=fun x:E=>t•x-localArrayShift l t
  let g:=orthGridCode b (fun i=>t*a i-basisCoord b i (localArrayShift l t)) h
  have hLaw:(arrayFinite (l.map fun Q=>localScaledItem Q t ht.le)).law=(P.map F).law:=by
    rw [arrayFinite_law,FinProbability.map_law P F (by fun_prop)]
    exact localScaledArray_law l t ht.le
  unfold orthGridEntropy
  rw [FinProbability.entropy_law_congr _ _ hLaw g,FinProbability.map_entropy P F g]
  have he:g∘F=orthGridCode b a (h/t):=funext (affine_gridCode b a t ht (localArrayShift l t) hh)
  rw [he]

end
end R339.CSWZ
