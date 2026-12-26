import R157.ActualFrequencyChart
import R157.ActualFrequencyCuts
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace R157
open Set Filter MeasureTheory Finset UnitAddTorus
open scoped ENNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

instance torusVol_prob (d:ℕ):IsProbabilityMeasure (torusVol d):=by
  unfold torusVol
  infer_instance
instance torusVol_haar (d:ℕ):Measure.IsAddHaarMeasure (torusVol d):=by
  unfold torusVol
  infer_instance

/-- Actual additive torus endomorphism of the integer matrix, using
the precise same normalized Haar measure as the wavelet chart. -/
def torusMatrix (M:Matrix (Fin d) (Fin d) ℤ):Torus d→+Torus d where
  toFun u i:=∑j:Fin d,M i j • u j
  map_zero':=by funext i;simp
  map_add' u v:=by
    funext i
    simp only [Pi.add_apply,zsmul_add,Finset.sum_add_distrib]
lemma torusMatrix_apply (M:Matrix (Fin d) (Fin d) ℤ)(u:Torus d)(i:Fin d):
    torusMatrix M u i=∑j:Fin d,M i j • u j:=rfl
lemma torusMatrix_continuous (M:Matrix (Fin d) (Fin d) ℤ):Continuous (torusMatrix M):=by
  apply continuous_pi
  intro i
  change Continuous (fun u:Torus d=>∑j:Fin d,M i j • u j)
  exact continuous_finsetSum _ (fun j hj=>(continuous_zsmul (M i j)).comp (continuous_apply j))

def IntegerCompatible (B:Aut d)(M:Matrix (Fin d) (Fin d) ℤ):Prop:=
  ∀x:X d,∀i:Fin d,B x i=∑j:Fin d,(M i j:ℝ)*x j

lemma torusReduction_surjective (d:ℕ):Function.Surjective (@torusReduction d):=by
  intro u
  let e:=UnitAddTorus.measurableEquivPiIoc (fun _:Fin d=>0)
  let x:X d:=WithLp.toLp 2 (e u).1
  refine ⟨x,?_⟩
  change e.symm (e u)=u
  exact e.symm_apply_apply u

lemma torusMatrix_lift (B:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hB:IntegerCompatible B M)(x:X d):
    torusMatrix M (torusReduction x)=torusReduction (B x):=by
  funext i
  rw [torusMatrix_apply]
  change (∑j:Fin d,M i j • (x j:UnitAddCircle))=(B x i:UnitAddCircle)
  rw [hB x i]
  simp only [←zsmul_eq_mul,AddCircle.coe_zsmul]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) _ _).symm

theorem torusMatrix_surjective (B:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hB:IntegerCompatible B M):
    Function.Surjective (torusMatrix M):=by
  intro u
  obtain ⟨x,hx⟩:=torusReduction_surjective d u
  refine ⟨torusReduction (B⁻¹ x),?_⟩
  rw [torusMatrix_lift B M hB,←aut_mul_apply,mul_inv_cancel]
  exact hx

theorem torusMatrix_preserving (B:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hB:IntegerCompatible B M):
    MeasurePreserving (torusMatrix M) (torusVol d) (torusVol d):=by
  have hCont:=torusMatrix_continuous M
  refine ⟨hCont.measurable,?_⟩
  letI : Measure.IsAddHaarMeasure ((torusVol d).map (torusMatrix M)):=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure (torusVol d) (torusMatrix M) hCont (torusMatrix_surjective B M hB)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The transpose matrix on frequency is exactly the abstract
Hilbert adjoint of the actual integer expansive automorphism. -/
lemma integerCompatible_adjoint (A:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hA:IntegerCompatible A M):
    IntegerCompatible (adjointAut A) M.transpose:=by
  intro x i
  have he:=actual_adjoint_pairing A (EuclideanSpace.single i (1:ℝ)) x
  rw [EuclideanSpace.inner_single_left] at he
  simp only [map_one,one_mul] at he
  rw [←he,EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j hj
  change x j * star (A (EuclideanSpace.single i (1:ℝ)) j) = (M.transpose i j:ℝ)*x j
  rw [hA _ j]
  simp only [Matrix.transpose_apply,star_trivial,PiLp.single_apply,Finset.sum_mul]
  -- the only nonzero coordinate of the standard basis vector is i
  simp [Finset.sum_ite_eq',mul_comm]

def integerFreq (M:Matrix (Fin d) (Fin d) ℤ)(k:ZVec d):ZVec d:=fun i=>∑j:Fin d,M i j*k j
lemma integerFreq_lattice (A:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hA:IntegerCompatible A M)(k:ZVec d):
    latticeVec (integerFreq M k)=A (latticeVec k):=by
  apply WithLp.ofLp_injective
  funext i
  rw [latticeVec_apply,hA]
  simp [integerFreq,latticeVec_apply,Int.cast_sum,Int.cast_mul]

/-- Exact character propagation under the frequency torus action. -/
lemma torusMatrix_character (A:Aut d)(M:Matrix (Fin d) (Fin d) ℤ)(hA:IntegerCompatible A M)
    (k:ZVec d)(u:Torus d):
    mFourier k (torusMatrix M.transpose u)=mFourier (integerFreq M k) u:=by
  obtain ⟨x,rfl⟩:=torusReduction_surjective d u
  rw [torusMatrix_lift (adjointAut A) M.transpose (integerCompatible_adjoint A M hA)]
  have H:∀k:ZVec d,∀x:X d,
      mFourier k (torusReduction x)=Complex.exp ((↑(2*Real.pi*inner ℝ (latticeVec k) x):ℂ)*Complex.I):=by
    intro k x
    have h:=latticeChar_exp (-k) x
    unfold latticeChar at h
    rw [neg_neg] at h
    rw [h,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [latticeVec_apply,star_trivial]
    congr 1
    push_cast
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
    simp_rw [mul_comm (↑(k _) : ℂ) (↑(x _) : ℂ)]
    ring
  rw [H,H,integerFreq_lattice A M hA,actual_adjoint_pairing]
lemma integerFreq_iterate_lattice (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(n:ℕ)(k:ZVec (d+1)):
    latticeVec ((integerFreq M)^[n] k)=(A^n) (latticeVec k):=by
  induction n with
  |zero=>simp [Function.iterate_zero];rfl
  |succ n ih=>
    rw [Function.iterate_succ_apply',integerFreq_lattice A M hA,ih,pow_succ',aut_mul_apply]
end
end R157
