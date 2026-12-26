import R248.ActualSphereHilbertBasis
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- A literal recursive homogeneous polynomial representation: at degree
zero the function is constant, and at degree k+1 it is a finite sum of
coordinate functions multiplied by degree k polynomials. This is exactly
the usual homogeneous polynomial class, without a dimension premise. -/
def HomPolynomial (d:ℕ):ℕ→(Space d→ℝ)→Prop
  | 0, f => ∃ c : ℝ, f = fun _ => c
  | k+1, f =>∃ g:Fin d→Space d→ℝ,(∀ i,HomPolynomial d k (g i))∧
    ∀ x,f x=∑ i,x i*g i x

theorem sphereHom_iff_polynomial {d k:ℕ} {f:Space d→ℝ}:
    SphereHom k f↔HomPolynomial d k f:=by
  induction k generalizing f with
  | zero=>
    constructor
    · intro h
      exact ⟨f 0,funext (sphereHom_degree_zero_const h)⟩
    · rintro ⟨c,rfl⟩;exact sphereHom_const c
  | succ k ih=>
    constructor
    · intro hf
      let g:=fun i x=>((k+1:ℕ):ℝ)⁻¹*spherePartial f i x
      have hG:∀ i,SphereHom k (g i):=fun i=>sphereHom_const_mul (sphereHom_partial hf i) _
      refine ⟨g,fun i=>ih.mp (hG i),?_⟩
      intro x
      have H:=sphereHom_Euler hf x
      rw [real_inner_comm,PiLp.inner_apply] at H
      simp [sphereGradient_apply] at H
      have hK:(((k+1:ℕ):ℝ))≠0:=by positivity
      have H':∑ i,x i*spherePartial f i x=((k+1:ℕ):ℝ)*f x:=by simpa [mul_comm, Nat.cast_add] using H
      calc
        _=((k+1:ℕ):ℝ)⁻¹*(((k+1:ℕ):ℝ)*f x):=by rw [←mul_assoc,inv_mul_cancel₀ hK,one_mul]
        _=_:=by rw [←H',mul_sum];apply sum_congr rfl;intro i _;unfold g;ring
    · rintro ⟨g,hg,he⟩
      have hG:∀ i,SphereHom (k+1) (fun x=>x i*g i x):=fun i=>by
        simpa [Nat.add_comm] using sphereHom_mul (sphereHom_coord i) (ih.mpr (hg i))
      refine ⟨?_,?_⟩
      · rw [show f=fun x=>∑ i,x i*g i x from funext he]
        exact ContDiff.sum (fun i _=>(hG i).smooth)
      · intro r hr x
        rw [he,he,mul_sum]
        exact sum_congr rfl (fun i _=>(hG i).scale r hr x)

lemma harmonic_class_exact {d k:ℕ} (f:Space d→ℝ):
    SphereHarmonic k f↔HomPolynomial d k f ∧ ∀ x,sphereLaplacian f x=0:=by
  unfold SphereHarmonic
  rw [sphereHom_iff_polynomial]

end
end R356.Actual
