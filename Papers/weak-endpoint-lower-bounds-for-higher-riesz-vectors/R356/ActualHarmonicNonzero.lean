import R356.ActualHarmonicSupport
import Mathlib.Analysis.Complex.RealDeriv
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def complexPlaneMap {d:ℕ} (i j:Fin d):Space d→L[ℝ]ℂ:=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) i)+
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) j)

lemma complexPlaneMap_apply {d:ℕ} (i j:Fin d) (x:Space d):
    complexPlaneMap i j x=(x i:ℂ)+Complex.I*(x j:ℂ):=by rfl

def realPlanePower {d:ℕ} (i j:Fin d) (k:ℕ) (x:Space d):ℝ:=
  ((complexPlaneMap i j x)^k).re

lemma planePower_derivative {d:ℕ} (i j l:Fin d) (k:ℕ) (x:Space d) (c:ℂ):
    spherePartial (fun y=> (c*(complexPlaneMap i j y)^(k+1)).re) l x=
      (c*(k+1:ℕ)*(complexPlaneMap i j x)^k*complexPlaneMap i j (sphereAxis l)).re:=by
  let L:=complexPlaneMap i j
  have hp:HasDerivAt (fun z:ℂ=>c*z^(k+1)) (c*(k+1:ℕ)*(L x)^k) (L x):=by
    convert (hasDerivAt_pow (k+1) (L x)).const_mul c using 1
    push_cast
    ring
  have hF:=((hp.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt)
  have hR:=Complex.reCLM.hasFDerivAt.comp x hF
  unfold spherePartial
  have H:fderiv ℝ (fun y=> (c*(L y)^(k+1)).re) x= _:=hR.fderiv
  change (fderiv ℝ (fun y=> (c*(L y)^(k+1)).re) x) (sphereAxis l)=_
  rw [H]
  simp [L,ContinuousLinearMap.comp_apply] <;> ring

lemma realPlanePower_hom {d:ℕ} (i j:Fin d) (k:ℕ):SphereHom k (realPlanePower i j k):=by
  refine ⟨Complex.reCLM.contDiff.comp ((complexPlaneMap i j).contDiff.pow k),?_⟩
  intro r hr x
  unfold realPlanePower
  rw [map_smul,smul_pow]
  rw [Complex.real_smul];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem realPlanePower_harmonic {d:ℕ} {i j:Fin d} (hij:i≠j) (k:ℕ):
    SphereHarmonic k (realPlanePower i j k):=by
  refine ⟨realPlanePower_hom i j k,?_⟩
  rcases k with _|_|k
  · exact (sphereHom_degree_zero_harmonic (realPlanePower_hom i j 0)).2
  · exact (sphereHom_degree_one_harmonic (realPlanePower_hom i j 1)).2
  intro x
  let L:=complexPlaneMap i j
  unfold sphereLaplacian
  have hD (l:Fin d):spherePartial (realPlanePower i j (k+2)) l=fun y=>
      (((k+2:ℕ):ℂ)*L (sphereAxis l)*(L y)^(k+1)).re:=by
    funext y
    change spherePartial (fun y=> (L y^(k+2)).re) l y=_
    have h:=planePower_derivative i j l (k+1) y 1
    simp only [one_mul] at h
    rw [show (fun y:Space d=> (L y^(k+2)).re)=(fun y=> (1*(L y)^(k+2)).re) by funext y;rw [one_mul]]
    rw [planePower_derivative]
    apply congrArg Complex.re
    push_cast
    ring
  simp_rw [hD]
  have h (l:Fin d):spherePartial (fun y=> (((k+2:ℕ):ℂ)*L (sphereAxis l)*(L y)^(k+1)).re) l x=
      ((((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2).re:=by
    rw [planePower_derivative i j l k x (((k+2:ℕ):ℂ)*L (sphereAxis l))]
    apply congrArg Complex.re
    ring
  simp_rw [h]
  have hS:∑ l:Fin d,(L (sphereAxis l))^2=0:=by
    classical
    have he (l:Fin d):(L (sphereAxis l))^2=(if i=l then 1 else if j=l then -1 else 0):=by
      dsimp [L]
      rw [complexPlaneMap_apply,sphereAxis_apply,sphereAxis_apply]
      by_cases hi:i=l
      · subst l;simp [hij,Ne.symm hij]
      · by_cases hj:j=l
        · subst l;simp [hi,hij,Complex.I_sq]
        · simp [hi,hj]
    simp_rw [he]
    rw [show (fun l:Fin d=>if i=l then (1:ℂ) else if j=l then -1 else 0)=
      (fun l=>(if i=l then 1 else 0)-(if j=l then 1 else 0)) by
      funext l;by_cases h:i=l <;> by_cases h':j=l <;> simp_all]
    simp [sum_sub_distrib]
  change (∑ l:Fin d,Complex.reCLM ((((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2))=0
  rw [←map_sum]
  change (∑ l:Fin d,(((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2).re=0
  rw [←mul_sum,hS,mul_zero,Complex.zero_re]

lemma realPlanePower_axis {d:ℕ} {i j:Fin d} (hij:i≠j) (k:ℕ):
    realPlanePower i j k (sphereAxis i)=1:=by
  unfold realPlanePower
  simp [complexPlaneMap_apply,sphereAxis_apply,hij,Ne.symm hij]

end
end R356.Actual
