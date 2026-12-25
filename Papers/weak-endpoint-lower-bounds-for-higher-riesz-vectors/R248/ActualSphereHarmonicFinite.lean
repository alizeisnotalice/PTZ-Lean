import R248.ActualSphereHarmonicEnergy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereHomSubspace (d l:ℕ):Submodule ℝ (Space d→ℝ) where
  carrier:={f|SphereHom l f}
  zero_mem':=sphereHom_zero l
  add_mem':=by intro f g hf hg;exact sphereHom_add hf hg
  smul_mem':=by intro c f hf;exact sphereHom_const_mul hf c

def sphereHomPartialLinear (d l:ℕ):sphereHomSubspace d (l+1)→ₗ[ℝ](Fin d→sphereHomSubspace d l) where
  toFun f i:=⟨spherePartial f.1 i,sphereHom_partial f.2 i⟩
  map_add' :=by
    intro f g
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_add (f.2.smooth.differentiable (by simp) x)
      (g.2.smooth.differentiable (by simp) x) i
  map_smul' :=by
    intro c f
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_const_mul (f.2.smooth.differentiable (by simp) x) c i

lemma sphereHomPartialLinear_injective (d l:ℕ):Function.Injective (sphereHomPartialLinear d l) :=by
  intro f g hfg
  apply Subtype.ext
  funext x
  have hgrad:sphereGradient f.1 x=sphereGradient g.1 x:=by
    apply PiLp.ext
    intro i
    exact congrArg (fun p:Fin d→sphereHomSubspace d l=>(p i).1 x) hfg
  have hf:=sphereHom_Euler f.2 x
  have hg:=sphereHom_Euler g.2 x
  rw [hgrad,hg] at hf
  exact (mul_left_cancel₀ (by positivity : ((l+1:ℕ):ℝ)≠0)) hf.symm

def sphereHomEvalZero (d:ℕ):sphereHomSubspace d 0→ₗ[ℝ]ℝ where
  toFun f:=f.1 0
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

lemma sphereHomEvalZero_injective (d:ℕ):Function.Injective (sphereHomEvalZero d) :=by
  intro f g h
  apply Subtype.ext
  funext x
  rw [sphereHom_degree_zero_const f.2 x,sphereHom_degree_zero_const g.2 x]
  exact h

/-- Genuine finite dimensionality of all smooth homogeneous functions of
degree l: the derivative map into d spaces of degree l−1 is injective by the
actual Euler identity. This avoids assuming finite-dimensional spherical
harmonic spaces or polynomial identification. -/
theorem sphereHom_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHomSubspace d l) :=by
  induction l with
  | zero=>exact FiniteDimensional.of_injective (sphereHomEvalZero d) (sphereHomEvalZero_injective d)
  | succ l ih=>
    letI:=ih
    exact FiniteDimensional.of_injective (sphereHomPartialLinear d l) (sphereHomPartialLinear_injective d l)

def sphereHarmonicSubspace (d l:ℕ):Submodule ℝ (sphereHomSubspace d l) where
  carrier:={f|∀ x,sphereLaplacian f.1 x=0}
  zero_mem':=sphereLaplacian_const 0
  add_mem':=by
    intro f g hf hg x
    change sphereLaplacian (fun y=>f.1 y+g.1 y) x=0
    rw [sphereLaplacian_add (f.2.smooth.of_le (by simp)) (g.2.smooth.of_le (by simp)),hf x,hg x,zero_add]
  smul_mem':=by
    intro c f hf x
    change sphereLaplacian (fun y=>c*f.1 y) x=0
    rw [sphereLaplacian_const_mul (f.2.smooth.of_le (by simp)) c,hf x,mul_zero]

lemma sphereHarmonicSubspace_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHarmonicSubspace d l) :=by
  letI:=sphereHom_finiteDimensional d l
  infer_instance

lemma sphereHarmonicSubspace_harmonic {d l:ℕ} (f:sphereHarmonicSubspace d l):SphereHarmonic l f.1.1 :=
  ⟨f.1.2,f.2⟩

#print axioms sphereHom_finiteDimensional
#print axioms sphereHarmonicSubspace_finiteDimensional
end
end R248.Actual
