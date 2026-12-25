import R248.ActualSpherePolynomial
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Finite actual sums of radial powers times homogeneous harmonic functions. -/
inductive SphereRadialSum (d n:ℕ): (Space d→ℝ)→Prop
  | zero : SphereRadialSum d n (fun _=>0)
  | add {f g} : SphereRadialSum d n f → SphereRadialSum d n g →
      SphereRadialSum d n (fun x=>f x+g x)
  | term {l k:ℕ} {f:Space d→ℝ} : l+2*k=n → SphereHarmonic l f →
      SphereRadialSum d n (fun x=>(‖x‖^2)^k*f x)

lemma SphereRadialSum.hom {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):SphereHom n f := by
  induction hf with
  | zero=>exact sphereHom_zero n
  | add _ _ h1 h2=>exact sphereHom_add h1 h2
  | @term l k f he hh=>
    have H:=sphereHom_mul (sphereRadialNat_hom (d:=d) k) hh.1
    rw [Nat.add_comm,he] at H
    exact H

lemma sphereHarmonic_const_mul {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f) (c:ℝ):
    SphereHarmonic l (fun x=>c*f x) := by
  refine ⟨sphereHom_const_mul hf.1 c,?_⟩
  intro x
  rw [sphereLaplacian_const_mul (hf.1.smooth.of_le (by simp)),hf.2 x,mul_zero]

lemma sphereRadialSum_harmonic {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    SphereRadialSum d l f := by
  have h:=SphereRadialSum.term (d:=d) (n:=l) (k:=0) (by simp) hf
  simpa using h

lemma sphereRadialSum_lift {d n:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    ∃ g:Space d→ℝ,SphereRadialSum d (n+2) g ∧ ∀ x,sphereLaplacian g x=f x := by
  induction hf with
  | zero=>exact ⟨fun _=>0,SphereRadialSum.zero,sphereLaplacian_const 0⟩
  | add _ _ h1 h2=>
    obtain ⟨u,hu,hue⟩:=h1
    obtain ⟨v,hv,hve⟩:=h2
    refine ⟨fun x=>u x+v x,SphereRadialSum.add hu hv,?_⟩
    intro x
    rw [sphereLaplacian_add (hu.hom.smooth.of_le (by simp)) (hv.hom.smooth.of_le (by simp)),hue x,hve x]
  | @term l k f he hh=>
    let c:ℝ:=2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ))
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hc:0<c:=by unfold c;positivity
    let F:Space d→ℝ:=fun x=>c⁻¹*f x
    have hF:SphereHarmonic l F:=sphereHarmonic_const_mul hh _
    refine ⟨fun x=>(‖x‖^2)^(k+1)*F x,SphereRadialSum.term (by omega) hF,?_⟩
    intro x
    rw [sphereHarmonic_radial_laplacian hF]
    change c*((‖x‖^2)^k*(c⁻¹*f x))=(‖x‖^2)^k*f x
    field_simp [hc.ne']

/-- Genuine harmonic decomposition for every actual analytic homogeneous
function. This is proved by Laplacian induction, rather than postulating a
spherical harmonic basis or its existence. -/
theorem sphereHom_radial_decomp {d:ℕ} (hd:0<d) (n:ℕ) {f:Space d→ℝ} (hf:SphereHom n f):
    SphereRadialSum d n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n IH=>
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_zero_harmonic hf)
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_one_harmonic hf)
    · have hL:SphereHom n (sphereLaplacian f):=sphereHom_Laplacian hf
      have hs:SphereRadialSum d n (sphereLaplacian f):=IH n (by omega) hL
      obtain ⟨g,hg,hge⟩:=sphereRadialSum_lift hd hs
      have hdiff:SphereHarmonic (n+2) (fun x=>f x-g x) := by
        refine ⟨sphereHom_sub hf hg.hom,?_⟩
        intro x
        rw [sphereLaplacian_sub (hf.smooth.of_le (by simp)) (hg.hom.smooth.of_le (by simp)),hge x,sub_self]
      have h:=SphereRadialSum.add (sphereRadialSum_harmonic hdiff) hg
      have he:(fun x=>f x-g x+g x)=f:=by funext x;ring
      rwa [he] at h

/-- The restriction of a finite radial-harmonic sum is a finite sum of genuine
harmonic restrictions of various degrees. This inductive representation
retains the whole polynomial, without picking an orthonormal basis. -/
inductive SphereHarmSum (d:ℕ): (UnitSphere d→ℝ)→Prop
  | zero : SphereHarmSum d (fun _=>0)
  | add {f g} : SphereHarmSum d f → SphereHarmSum d g → SphereHarmSum d (fun u=>f u+g u)
  | term (l:ℕ) {f:Space d→ℝ}:SphereHarmonic l f → SphereHarmSum d (fun u=>f u.1)

lemma SphereRadialSum.restrict {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | @term l k f he hh=>
    simpa only [sphere_unit_norm,one_pow,one_mul] using (SphereHarmSum.term l hh)

#print axioms sphereHom_radial_decomp
end
end R248.Actual
