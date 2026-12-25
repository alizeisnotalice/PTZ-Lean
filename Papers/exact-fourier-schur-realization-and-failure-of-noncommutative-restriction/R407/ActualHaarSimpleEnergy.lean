import R407.ActualAmbientSchur
import R407.ActualFinitePhysicalSchur
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000

lemma finiteSchatten_two_frobenius {I:Type*}[Fintype I](A:Matrix I I ℂ):
    (finiteSchatten 2 A)^2=∑ i:I,∑ j:I,‖A i j‖^2 :=by
  have he:=finiteSchatten_pow_trace (p:=2) A (by norm_num)
  rw [show (2:ℝ)/2=1 by norm_num] at he
  simp_rw [Real.rpow_one] at he
  have hC:cfc (fun t:ℝ=>t) (star A*A)=star A*A:=cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self A)
  rw [hC] at he
  have he':(finiteSchatten 2 A)^2=Complex.re (Matrix.trace (star A*A)):=by
    simpa only [Real.rpow_two] using he
  calc
    _=∑ i:I,∑ j:I,‖A j i‖^2:=by
      rw [he',Matrix.trace,Complex.re_sum]
      simp only [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change (star (A j i)*A j i).re=‖A j i‖^2
      rw [show star (A j i)*A j i=(Complex.normSq (A j i):ℂ) from Complex.normSq_eq_conj_mul_self.symm,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    _=_:=Finset.sum_comm

variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma coreMatrix_frobenius (a:Γ×Γ→₀ℂ):
    ∑'t:Γ,∑'s:Γ,‖a (t,s)‖ₑ^2=ENNReal.ofReal ((finitelySupportedSchattenPNorm 2 a)^2) :=by
  let F:=matrixCoreLabels a
  have hrow (t:Γ)(ht:t∉F):(∑'s:Γ,‖a (t,s)‖ₑ^2)=0:=by
    have hz (s:Γ):a (t,s)=0:=by
      by_contra hn
      exact ht (matrixCoreLabels_mem a t s hn).1
    simp_rw [hz,enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
  rw [tsum_eq_sum hrow]
  have hcol (t:Γ):∑'s:Γ,‖a (t,s)‖ₑ^2=∑ s∈F,‖a (t,s)‖ₑ^2:=by
    apply tsum_eq_sum
    intro s hs
    have hz:a (t,s)=0:=by
      by_contra hn
      exact hs (matrixCoreLabels_mem a t s hn).2
    simp [hz]
  simp_rw [hcol]
  unfold finitelySupportedSchattenPNorm
  rw [finiteSchatten_two_frobenius,ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_attach,ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j hj
  change ‖a (i.val,j.val)‖ₑ^2=ENNReal.ofReal (‖a (i.val,j.val)‖^2)
  rw [←ofReal_norm,←Real.rpow_natCast,←ENNReal.rpow_natCast,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]

/-- For the physical Fourier coefficient recovery, extend the sparse
matrix entries literally by zero outside the actual measurable transversal. -/
def coreRawField (q:CoreSimpleFn (Γ:=Γ) D)(x:RealMat d)(t s:Γ):ℂ:=
  if hx:x∈D then q ⟨x,hx⟩ (t,s) else 0
lemma coreRawField_inside (q:CoreSimpleFn (Γ:=Γ) D)(x:D)(t s:Γ):coreRawField D q x.val t s=q x (t,s):=by
  unfold coreRawField
  rw [dif_pos x.property]
include hD in
lemma coreRawField_measurable (q:CoreSimpleFn (Γ:=Γ) D)(t s:Γ):Measurable (fun x=>coreRawField D q x t s):=by
  unfold coreRawField
  exact Measurable.dite (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using
    (q.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable) measurable_const hD

/-- Actual Haar coefficient square energy equals the genuine trace-square
on the full finite sparse matrix field core. -/
theorem coreRawField_energy (q:FiniteCoreSimple (Γ:=Γ) D):
    ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖coreRawField D q.val x t s‖ₑ^2 ∂volume=
    actualTraceMoment D hD 2 (coreSimpleOp D hD q.val):=by
  rw [coreSimpleOp_moment_eq D hD q.val q.property (by norm_num:0<(2:ℝ))]
  rw [←lintegral_subtype_comap (μ:=volume) hD]
  apply lintegral_congr
  intro x
  simp_rw [coreRawField_inside]
  rw [Real.rpow_two]
  exact coreMatrix_frobenius (q.val x)

end
end R407
