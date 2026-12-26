import R157.ActualIntegerTorus
import Mathlib.Dynamics.Ergodic.Ergodic
namespace R157
open Set Filter MeasureTheory Function Finset UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

abbrev TorusL2 (d:ℕ):=Lp ℂ 2 (torusVol d)
def torusBasis (d:ℕ):HilbertBasis (ZVec d) ℂ (TorusL2 d):=mFourierBasis (d:=Fin d)
lemma torusBasis_ae (k:ZVec d):torusBasis d k=ᵐ[torusVol d] mFourier k:=by
  change mFourierBasis k=ᵐ[torusVol d] mFourier k
  rw [coe_mFourierBasis]
  exact coeFn_mFourierLp 2 k
variable (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
def torusComp :TorusL2 (d+1)→ₗᵢ[ℂ]TorusL2 (d+1):=
  Lp.compMeasurePreservingₗᵢ ℂ (torusMatrix M.transpose)
    (torusMatrix_preserving (adjointAut A) M.transpose (integerCompatible_adjoint A M hA))
lemma torusComp_ae (f:TorusL2 (d+1)):
    torusComp A M hA f=ᵐ[torusVol (d+1)] fun u=>f (torusMatrix M.transpose u):=
  Lp.coeFn_compMeasurePreserving f _
lemma torusComp_basis (k:ZVec (d+1)):
    torusComp A M hA (torusBasis (d+1) k)=torusBasis (d+1) (integerFreq M k):=by
  apply Lp.ext
  have h:=torusComp_ae A M hA (torusBasis (d+1) k)
  have h1: (fun u=>torusBasis (d+1) k (torusMatrix M.transpose u))=ᵐ[torusVol (d+1)]
      fun u=>mFourier k (torusMatrix M.transpose u):=
    (torusMatrix_preserving (adjointAut A) M.transpose (integerCompatible_adjoint A M hA)).quasiMeasurePreserving.ae_eq_comp (torusBasis_ae k)
  refine h.trans (h1.trans ?_)
  have h2:(fun u=>mFourier k (torusMatrix M.transpose u))=ᵐ[torusVol (d+1)] mFourier (integerFreq M k):=
    Eventually.of_forall (torusMatrix_character A M hA k)
  exact h2.trans (torusBasis_ae (integerFreq M k)).symm

lemma torusComp_iterate_basis (n:ℕ)(k:ZVec (d+1)):
    ((torusComp A M hA)^[n]) (torusBasis (d+1) k)=
      torusBasis (d+1) ((integerFreq M)^[n] k):=by
  induction n with
  |zero=>rfl
  |succ n ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,torusComp_basis]

include hA in
/-- Expansivity excludes every nonzero lattice point from sufficiently
deep integer-frequency images, without any unproved ergodicity axiom. -/
theorem integerFreq_eventually_not_range (hexp:Expansive A){k:ZVec (d+1)}(hk:k≠0):
    ∃n:ℕ,k∉Set.range ((integerFreq M)^[n]):=by
  obtain ⟨p,hp,hCon⟩:=expansive_contracting_power A hexp
  let D:DilationData d:=⟨A,p,hp,hCon⟩
  have hPos:0<D.C*‖latticeVec k‖:=mul_pos (zero_lt_one.trans_le D.C_ge_one)
    (norm_pos_iff.mpr (fun he=>hk (latticeVec_injective (he.trans latticeVec_zero.symm))))
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (inv_pos.mpr hPos) D.c_lt_one
  have hShrink:‖((A⁻¹)^n) (latticeVec k)‖<1:=by
    refine (inversePow_norm_le A hp hCon n (latticeVec k)).trans_lt ?_
    change D.c^n*D.C*‖latticeVec k‖<1
    rw [mul_assoc]
    rw [←one_div] at hn
    exact (lt_div_iff₀ hPos).1 hn
  refine ⟨n,?_⟩
  rintro ⟨v,hv⟩
  have hV:‖latticeVec v‖<1:=by
    rw [←hv,integerFreq_iterate_lattice A M hA] at hShrink
    rw [←aut_mul_apply,inv_pow,inv_mul_cancel] at hShrink
    exact hShrink
  have hv0:v=0:=by by_contra H;exact (not_lt_of_ge (latticeVec_norm_ge_one H)) hV
  have he:latticeVec k=0:=by
    rw [←hv,integerFreq_iterate_lattice A M hA,hv0,latticeVec_zero,map_zero]
  exact hk (latticeVec_injective (he.trans latticeVec_zero.symm))

/-- Actual Hilbert Fourier coefficient proof: every invariant L² function
is a multiple of the genuine zero-frequency Fourier basis vector. -/
theorem actual_torus_invariant_constant (hexp:Expansive A)(f:TorusL2 (d+1))
    (hf:torusComp A M hA f=f):∃c:ℂ,f=c•torusBasis (d+1) 0:=by
  let b:=torusBasis (d+1)
  have hFix:∀n:ℕ,((torusComp A M hA)^[n]) f=f:=by
    intro n
    induction n with
    |zero=>rfl
    |succ n ih=>rw [Function.iterate_succ_apply',ih,hf]
  have hCoeff:∀k:ZVec (d+1),k≠0→b.repr f k=0:=by
    intro k hk
    obtain ⟨n,hn⟩:=integerFreq_eventually_not_range A M hA hexp hk
    let S:TorusL2 (d+1)→L[ℂ]TorusL2 (d+1):=((torusComp A M hA).toContinuousLinearMap)^n
    have hS:∀g:TorusL2 (d+1),S g=((torusComp A M hA)^[n]) g:=by
      intro g
      clear hn
      induction n with
      |zero=>rfl
      |succ n ih=>
        change (((torusComp A M hA).toContinuousLinearMap)^(n+1)) g=_
        rw [pow_succ',ContinuousLinearMap.mul_apply,Function.iterate_succ_apply']
        rw [ih]
        rfl
    have hH:HasSum (fun v=>b.repr f v • S (b v)) (S f):=by
      simpa only [map_smul] using (b.hasSum_repr f).mapL S
    have hI:HasSum (fun v=>b.repr f v * inner ℂ (b k) (S (b v))) (inner ℂ (b k) (S f)):=by
      simpa only [innerSL_apply_apply,inner_smul_right,smul_eq_mul] using hH.mapL (innerSL ℂ (b k))
    have hZero:∀v:ZVec (d+1),inner ℂ (b k) (S (b v))=0:=by
      intro v
      rw [hS,torusComp_iterate_basis A M hA,orthonormal_iff_ite.mp b.orthonormal]
      exact if_neg (fun h=>hn ⟨v,h.symm⟩)
    simp only [hZero,mul_zero] at hI
    rw [hS,hFix] at hI
    rw [HilbertBasis.repr_apply_apply]
    exact hI.unique hasSum_zero
  refine ⟨b.repr f 0,b.repr.injective ?_⟩
  classical
  apply lp.ext
  funext k
  change b.repr f k=b.repr ((b.repr f 0)•b 0) k
  rw [map_smul,HilbertBasis.repr_self]
  by_cases hk:k=0
  · subst k
    simp [lp.single_apply]
  · simp [hCoeff k hk,lp.single_apply,hk]
include hA in
/-- Full genuine ergodicity of the expanding integer torus endomorphism,
including null-measurable invariant sets, not a formal placeholder. -/
theorem actual_integer_torus_ergodic (hexp:Expansive A):
    Ergodic (torusMatrix M.transpose) (torusVol (d+1)):=by
  let μ:=torusVol (d+1)
  have hτ:=torusMatrix_preserving (adjointAut A) M.transpose (integerCompatible_adjoint A M hA)
  refine ⟨hτ,⟨?_⟩⟩
  intro s hs hInv
  let f:Torus (d+1)→ℂ:=s.indicator (fun _=>1)
  have hF:MemLp f 2 μ:=memLp_indicator_const 2 hs (1:ℂ) (Or.inr (measure_ne_top _ _))
  let F:TorusL2 (d+1):=hF.toLp f
  have hEq:torusComp A M hA F=F:=by
    apply Lp.ext
    have hC:=torusComp_ae A M hA F
    have h1:=hτ.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    filter_upwards [hInv,hC,h1,hF.coeFn_toLp] with u hI hC h1 hF'
    rw [hC]
    change F (torusMatrix M.transpose u)=f (torusMatrix M.transpose u) at h1
    change F u=f u at hF'
    rw [h1,hF']
    change s.indicator (fun _=>(1:ℂ)) (torusMatrix M.transpose u)=s.indicator (fun _=>1) u
    change (torusMatrix M.transpose u∈s)↔(u∈s) at hI
    by_cases hu:u∈s
    · rw [Set.indicator_of_mem (hI.mpr hu),Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (fun H=>hu (hI.mp H)),Set.indicator_of_notMem hu]
  obtain ⟨c,hConst⟩:=actual_torus_invariant_constant A M hA hexp F hEq
  have hZ:torusBasis (d+1) 0=ᵐ[μ] fun _=>(1:ℂ):=by
    filter_upwards [torusBasis_ae (0:ZVec (d+1))] with u hu
    rw [hu,mFourier_zero]
    rfl
  have hFE:f=ᵐ[μ] fun _=>c:=by
    have H:=hF.coeFn_toLp.symm
    change f=ᵐ[μ] F at H
    rw [hConst] at H
    exact H.trans ((Lp.coeFn_smul c _).trans (hZ.mono fun u hu=>by
      change c*torusBasis (d+1) 0 u=c
      rw [hu,mul_one]))
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hc:c=0
  · right
    filter_upwards [hFE] with u hu
    intro hS
    change f u=c at hu
    rw [show f u=(1:ℂ) by exact Set.indicator_of_mem hS _,hc] at hu
    exact one_ne_zero hu
  · left
    filter_upwards [hFE] with u hu
    by_contra! H
    exact hc (by simpa [f,Set.indicator_of_notMem H] using hu.symm)

end
end R157
