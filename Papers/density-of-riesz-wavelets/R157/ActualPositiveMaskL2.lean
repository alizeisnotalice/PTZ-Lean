import R157.ActualVectorMultiplier
import R157.PositiveMaskNilpotence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Ring.GeomSum
namespace R157
open Set Filter MeasureTheory Function Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {α E:Type*}[MeasurableSpace α]
variable [NormedAddCommGroup E][NormedSpace ℂ E]
variable {μ:Measure α}[SigmaFinite μ]

def maskMeasure (μ:Measure α):Measure (ℤ×α):=Measure.count.prod μ
lemma intShift_count_preserving (j:ℤ):MeasurePreserving (fun n:ℤ=>n-j) Measure.count Measure.count:=by
  have hMe:Measurable (fun n:ℤ=>n-j):=measurable_of_countable _
  refine ⟨hMe,Measure.ext_of_singleton (fun n=>?_ )⟩
  rw [Measure.map_apply hMe (measurableSet_singleton _)]
  have he:(fun k:ℤ=>k-j) ⁻¹' ({n}:Set ℤ)={n+j}:=by ext k;simp;omega
  rw [he,Measure.count_singleton,Measure.count_singleton]

def maskShift (τ:α→α)(j:ℕ)(z:ℤ×α):ℤ×α:=(z.1-(j:ℤ),(τ^[j]) z.2)
lemma maskShift_preserving (τ:α→α)(hτ:MeasurePreserving τ μ μ)(j:ℕ):
    MeasurePreserving (maskShift τ j) (maskMeasure μ) (maskMeasure μ):=
  (intShift_count_preserving j).prod (hτ.iterate j)

def maskPull (τ:α→α)(hτ:MeasurePreserving τ μ μ)(j:ℕ):
    Lp E 2 (maskMeasure μ)→ₗᵢ[ℂ]Lp E 2 (maskMeasure μ):=
  Lp.compMeasurePreservingₗᵢ ℂ (maskShift τ j) (maskShift_preserving τ hτ j)
lemma maskPull_ae (τ:α→α)(hτ:MeasurePreserving τ μ μ)(j:ℕ)(f:Lp E 2 (maskMeasure μ)):
    maskPull τ hτ j f=ᵐ[maskMeasure μ] fun z=>f (maskShift τ j z):=
  Lp.coeFn_compMeasurePreserving f _

structure ActualMaskData (μ:Measure α) where
  τ:α→α
  hτ:MeasurePreserving τ μ μ
  l:ℕ
  b:ℕ→α→E→L[ℂ]E
  hMe:∀j,AEStronglyMeasurable (b j) μ
  C:ℕ→ℝ
  hC:∀j,0≤C j
  hBound:∀j,∀ᵐx∂μ,‖b j x‖≤C j

variable (P:ActualMaskData (E:=E) μ)
def maskLift (j:ℕ)(z:ℤ×α):E→L[ℂ]E:=P.b j z.2
lemma maskLift_meas (j:ℕ):AEStronglyMeasurable (maskLift P j) (maskMeasure μ):=
  (P.hMe j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
lemma maskLift_bound (j:ℕ):∀ᵐz∂maskMeasure μ,‖maskLift P j z‖≤P.C j:=
  Measure.quasiMeasurePreserving_snd.ae (P.hBound j)
def actualPositiveTerm (j:ℕ):Lp E 2 (maskMeasure μ)→L[ℂ]Lp E 2 (maskMeasure μ):=
  (vectorMaskOp (maskLift P j) (maskLift_meas P j) (P.hC j) (maskLift_bound P j)).comp
    (maskPull P.τ P.hτ j).toContinuousLinearMap
lemma actualPositiveTerm_ae (j:ℕ)(f:Lp E 2 (maskMeasure μ)):
    actualPositiveTerm P j f=ᵐ[maskMeasure μ] fun z=>P.b j z.2 (f (maskShift P.τ j z)):=
  (vectorMaskOp_ae (maskLift P j) (maskLift_meas P j) (P.hC j) (maskLift_bound P j) (maskPull P.τ P.hτ j f)).trans
    ((maskPull_ae P.τ P.hτ j f).mono <| fun z hz=>by change P.b j z.2 (maskPull P.τ P.hτ j f z)=_;rw [hz])

def actualPositiveMaskOp :Lp E 2 (maskMeasure μ)→L[ℂ]Lp E 2 (maskMeasure μ):=
  ∑j∈Finset.Icc 1 P.l,actualPositiveTerm P j
def maskEnd (j:ℕ)(x:α):AddMonoid.End E:=(P.b j x).toLinearMap.toAddMonoidHom
lemma actualPositiveMaskOp_ae (f:Lp E 2 (maskMeasure μ)):
    actualPositiveMaskOp P f=ᵐ[maskMeasure μ] positiveMaskAct P.τ P.l (maskEnd P) f:=by
  unfold actualPositiveMaskOp
  rw [ContinuousLinearMap.sum_apply]
  have H:=Lp.coeFn_finsetSum (Finset.Icc 1 P.l) (fun j=>actualPositiveTerm P j f)
  have hEach:∀ᵐz∂maskMeasure μ,∀j∈Finset.Icc 1 P.l,
      actualPositiveTerm P j f z=P.b j z.2 (f (maskShift P.τ j z)):=
    (Filter.eventually_all_finset _).2 (fun j hj=>actualPositiveTerm_ae P j f)
  refine H.trans ?_
  filter_upwards [hEach] with z hz
  rw [positiveMaskAct]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j hj=>hz j hj)

lemma positiveMaskAct_ae_congr (f g:ℤ×α→E)(h:f=ᵐ[maskMeasure μ] g):
    positiveMaskAct P.τ P.l (maskEnd P) f=ᵐ[maskMeasure μ]
      positiveMaskAct P.τ P.l (maskEnd P) g:=by
  have H:∀ᵐz∂maskMeasure μ,∀j∈Finset.Icc 1 P.l,f (maskShift P.τ j z)=g (maskShift P.τ j z):=
    (Filter.eventually_all_finset _).2 (fun j hj=>
      (maskShift_preserving P.τ P.hτ j).quasiMeasurePreserving.ae_eq_comp h)
  filter_upwards [H] with z hz
  unfold positiveMaskAct
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (P.b j z.2) (hz j hj)

lemma actualPositiveMaskOp_iterate_ae (n:ℕ)(f:Lp E 2 (maskMeasure μ)):
    ((actualPositiveMaskOp P)^[n]) f=ᵐ[maskMeasure μ] ((positiveMaskAct P.τ P.l (maskEnd P))^[n]) f:=by
  induction n with
  |zero=>exact EventuallyEq.rfl
  |succ n ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (actualPositiveMaskOp_ae P (((actualPositiveMaskOp P)^[n]) f)).trans
      (positiveMaskAct_ae_congr P _ _ ih)

/-- Actual bounded L² operator nilpotence follows from the pointwise
orbit-block theorem and the genuine measure-preserving shifts. -/
theorem actualPositiveMaskOp_nilpotent (q:ℕ)(hl:0<P.l)(S:Set α)
    (hErase:∀j,1≤j→j≤P.l→∀x∈S,P.b j x=0)
    (hBlock:∀x,∃s:ℕ,P.l≤s∧s<P.l+q∧∀ i : ℕ, s - P.l + 1 ≤ i → i ≤ s → (P.τ^[i]) x∈S):
    ∀f:Lp E 2 (maskMeasure μ),((actualPositiveMaskOp P)^[P.l+q+1]) f=0:=by
  intro f
  apply Lp.ext
  have H:=actualPositiveMaskOp_iterate_ae P (P.l+q+1) f
  rw [actual_positiveMask_nilpotence P.τ P.l q hl (maskEnd P) S
    (fun j hj1 hj2 x hx=>by unfold maskEnd;rw [hErase j hj1 hj2 x hx];rfl) hBlock] at H
  exact H.trans (Lp.coeFn_zero E 2 (maskMeasure μ)).symm
/-- Actual finite geometric-series inverse of the positive-mask
receiver. There is no assumed invertibility or abstract index. -/
def actualPositiveMaskInverse (q:ℕ):Lp E 2 (maskMeasure μ)→L[ℂ]Lp E 2 (maskMeasure μ):=
  ∑k∈Finset.range (P.l+q+1),(-actualPositiveMaskOp P)^k
theorem actualPositiveMask_invertible (q:ℕ)(hl:0<P.l)(S:Set α)
    (hErase:∀j,1≤j→j≤P.l→∀x∈S,P.b j x=0)
    (hBlock:∀x,∃s:ℕ,P.l≤s∧s<P.l+q∧∀ i : ℕ, s - P.l + 1 ≤ i → i ≤ s → (P.τ^[i]) x∈S):
    IsUnit (1+actualPositiveMaskOp P):=by
  let R:=actualPositiveMaskOp P
  let N:=P.l+q+1
  have hN:R^N=0:=by
    apply ContinuousLinearMap.ext
    intro f
    rw [pow_apply_eq_iterate]
    change ((actualPositiveMaskOp P)^[P.l+q+1]) f=0
    exact actualPositiveMaskOp_nilpotent P q hl S hErase hBlock f
  have hNeg:(-R)^N=0:=by rw [neg_pow R N,hN,mul_zero]
  let I:=actualPositiveMaskInverse P q
  have hI:I=∑k∈Finset.range N,(-R)^k:=rfl
  have hLeft:I*(1+R)=1:=by
    rw [hI,show 1+R=1-(-R) by simp,geom_sum_mul_neg,hNeg,sub_zero]
  have hRight:(1+R)*I=1:=by
    have H:=mul_neg_geom_sum (-R) N
    rw [hNeg,sub_zero,show 1-(-R)=1+R by simp,←hI] at H
    exact H
  exact ⟨⟨1+R,I,hRight,hLeft⟩,rfl⟩

end
end R157
