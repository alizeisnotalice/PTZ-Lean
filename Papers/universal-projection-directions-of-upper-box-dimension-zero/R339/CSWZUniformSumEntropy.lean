import R339.CSWZUniformConditioning
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 4000000
variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def repeatedProb (P:FinProbability E)(k:ℕ):FinProbability E:=
  FinProbability.convolveList (List.replicate k P)

lemma repeatedProb_law_congr (P Q:FinProbability E)(h:P.law=Q.law)(k:ℕ):
    (repeatedProb P k).law=(repeatedProb Q k).law:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change (P.conv (repeatedProb P k)).law=(Q.conv (repeatedProb Q k)).law
    rw [FinProbability.conv_law,FinProbability.conv_law,h,ih]

lemma repeatedProb_points (P:FinProbability E)(k:ℕ):
    (repeatedProb P k).points=k • P.points:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change (P.conv (repeatedProb P k)).points=_
    rw [show (P.conv (repeatedProb P k)).points=P.points+(repeatedProb P k).points from rfl,ih,succ_nsmul,add_comm]

theorem uniform_repeated_conditional_gain (S:Finset E)(hS:S.Nonempty)(f:E→I)(k:ℕ)
    {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(M:ℕ)(hM:0<M)(c:ℝ)
    (hLocal:∀l∈choices (S.image f) k,
      c≤orthGridEntropy (choiceConv (uniformSlice S f) l) b a (h/M)-
        orthGridEntropy (choiceConv (uniformSlice S f) l) b a h):
    c≤orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (h/M)-
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a h:=by
  let T:=S.image f
  let p:=uniformSliceWeight S f
  let P:=uniformSlice S f
  let Q:=FinProbability.mixture T p P (uniformSliceWeight_nonneg S f) (uniformSliceWeight_mass S hS f)
  let R:=FinProbability.mixture (choices T k) (choiceWeight p) (choiceConv P)
    (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f)) (choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k)
  have hLaw:(repeatedProb (uniformProb S hS) k).law=R.law:=by
    calc
      _=(repeatedProb Q k).law:=repeatedProb_law_congr _ _ (uniformProb_mixture_law S hS f) k
      _=R.law:=FinProbability.repeated_mixture_law T p P _ _ k
  have hComp:codeGridParent M∘orthGridCode b a (h/M)=orthGridCode b a h:=funext fun x=>(orthGrid_parent_code b a hh M hM x).symm
  have H:=FinProbability.mixture_entropy_increment (choices T k) (choiceWeight p) (choiceConv P)
    (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f)) (choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k)
    (orthGridCode b a (h/M)) (codeGridParent M)
  rw [hComp] at H
  change (∑l∈choices T k,choiceWeight p l*(orthGridEntropy (choiceConv P l) b a (h/M)-
    orthGridEntropy (choiceConv P l) b a h))≤orthGridEntropy R b a (h/M)-orthGridEntropy R b a h at H
  have hL:c≤∑l∈choices T k,choiceWeight p l*(orthGridEntropy (choiceConv P l) b a (h/M)-orthGridEntropy (choiceConv P l) b a h):=by
    calc
      _=∑l∈choices T k,choiceWeight p l*c:=by rw [←Finset.sum_mul,choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k,one_mul]
      _≤_:=Finset.sum_le_sum fun l hl=>mul_le_mul_of_nonneg_left (hLocal l hl) (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f) l hl)
  have hF:orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (h/M)=orthGridEntropy R b a (h/M):=
    FinProbability.entropy_law_congr _ _ hLaw _
  have hC:orthGridEntropy (repeatedProb (uniformProb S hS) k) b a h=orthGridEntropy R b a h:=
    FinProbability.entropy_law_congr _ _ hLaw _
  rw [hF,hC]
  exact hL.trans H

end
end R339.CSWZ
