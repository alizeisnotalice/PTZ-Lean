import R157.RealReferenceChart
import R157.PhysicalPositiveTruncation
namespace R157
open Set Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate InnerProductSpace BigOperators lp
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}{A:Aut (d+1)}
lemma real_reference_conj_repr (R:ReferenceMultiwavelet A m)(hR:∀β,realLp (R.psi β))
    (f:FreqL2 (d+1))(v:MultiIndex (d+1) m):
    R.basis.repr (conjugationLp f) v=conj (R.basis.repr f v):=by
  have hAtom:realLp (R.basis v):=by rw [R.atom];exact actualSpatialAffine_real A _ _ (hR _)
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [(realLp_iff_ae (R.basis v)).mp hAtom,conjugationLp_ae f] with x h1 h2
  rw [h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_conj,h1]
lemma conjugationLp_involutive (f:FreqL2 (d+1)):conjugationLp (conjugationLp f)=f:=by
  apply Lp.ext
  filter_upwards [conjugationLp_ae (conjugationLp f),conjugationLp_ae f] with x h1 h2
  rw [h1,h2,Complex.conj_conj]
lemma conjugationLp_norm (f:FreqL2 (d+1)):‖conjugationLp f‖=‖f‖:=by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (conjugationLp_ae f)]
  congr 1
  exact eLpNorm_conj f 2 volume

def realProjectionLp (f:FreqL2 (d+1)):FreqL2 (d+1):=(1/2:ℝ)•(f+conjugationLp f)
lemma realProjectionLp_real (f:FreqL2 (d+1)):realLp (realProjectionLp f):=by
  unfold realLp realProjectionLp
  rw [map_smul,map_add,conjugationLp_involutive]
  exact congrArg (fun v:FreqL2 (d+1)=>(1/2:ℝ)•v) (add_comm (conjugationLp f) f)
lemma realProjectionLp_finite (R:ReferenceMultiwavelet A m)(hR:∀β,realLp (R.psi β))
    (l:ℕ)(f:FreqL2 (d+1))(hf:FinitePositiveDetail R l f):
    FinitePositiveDetail R l (realProjectionLp f):=by
  intro v hv
  unfold realProjectionLp
  rw [show ((1/2:ℝ)•(f+conjugationLp f))=((1/2:ℂ)•(f+conjugationLp f)) by
    have H:=(IsScalarTower.algebraMap_smul (A:=ℂ) (1/2:ℝ) (f+conjugationLp f)).symm
    change (1/2:ℝ)•(f+conjugationLp f)=((1/2:ℝ):ℂ)•(f+conjugationLp f) at H
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using H,map_smul,map_add,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_add,Pi.add_apply,
    real_reference_conj_repr R hR,hf v hv]
  simp
lemma realProjectionLp_error (f g:FreqL2 (d+1))(hf:realLp f):
    ‖realProjectionLp g-f‖ ≤ ‖g-f‖:=by
  have hF:conjugationLp f=f:=hf
  have he:realProjectionLp g-f=(1/2:ℝ)•((g-f)+conjugationLp (g-f)):=by
    unfold realProjectionLp
    rw [map_sub,hF]
    module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num:0 ≤ (1/2:ℝ))]
  have H:=norm_add_le (g-f) (conjugationLp (g-f))
  rw [conjugationLp_norm] at H
  linarith
theorem real_positiveTuple_finite_approx (R:ReferenceMultiwavelet A m)
    (hR:∀β,realLp (R.psi β))(f:Fin m→FreqL2 (d+1))(hf:∀β,PositiveDetail R (f β))
    (hF:∀β,realLp (f β)){ε:ℝ}(hε:0<ε):
    ∃l:ℕ,∃g:Fin m→FreqL2 (d+1),(∀β,FinitePositiveDetail R l (g β)) ∧ 
      (∀β,realLp (g β)) ∧ ∀β,‖g β-f β‖<ε:=by
  obtain ⟨l,g,hD,hE⟩:=positiveTuple_finite_approx R f hf hε
  exact ⟨l,(fun β=>realProjectionLp (g β)),(fun β=>realProjectionLp_finite R hR l _ (hD β)),
    (fun β=>realProjectionLp_real _),(fun β=>(realProjectionLp_error (f β) (g β) (hF β)).trans_lt (hE β))⟩
end
end R157
