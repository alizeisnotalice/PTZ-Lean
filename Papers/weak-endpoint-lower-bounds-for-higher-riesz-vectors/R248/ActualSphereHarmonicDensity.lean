import R248.ActualSphereHarmonicDecomp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section

/-- Actual finite sum of globally smooth homogeneous functions. -/
inductive SphereHomSum (d:ℕ):(Space d→ℝ)→Prop
  | zero : SphereHomSum d (fun _=>0)
  | add {f g}:SphereHomSum d f→SphereHomSum d g→SphereHomSum d (fun x=>f x+g x)
  | term (n:ℕ) {f}:SphereHom n f → SphereHomSum d f

lemma SphereHomSum.smooth {d:ℕ} {f:Space d→ℝ} (hf:SphereHomSum d f):
    ContDiff ℝ ⊤ f := by
  induction hf with
  | zero=>exact contDiff_const
  | add _ _ h1 h2=>exact h1.add h2
  | term _ h=>exact h.smooth
lemma SphereHomSum.term_mul {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hg with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add g h hg hh h1 h2=>
    simpa only [mul_add] using SphereHomSum.add h1 h2
  | term m hg=>exact SphereHomSum.term (n+m) (sphereHom_mul hf hg)
lemma SphereHomSum.mul {d:ℕ} {f g:Space d→ℝ} (hf:SphereHomSum d f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hf with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add f h hf hh h1 h2=>simpa only [add_mul] using SphereHomSum.add h1 h2
  | term n hf=>exact SphereHomSum.term_mul hf hg
lemma SphereHomSum.restrict {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHomSum d f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | term n h=>exact (sphereHom_radial_decomp hd n h).restrict

def sphereHomAlgebra (d:ℕ):Subalgebra ℝ C(UnitSphere d,ℝ) where
  carrier:={g | ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,g u=f u.1}
  mul_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x*g x,hf.mul hg,by intro u;simp [he,hgE]⟩
  add_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x+g x,SphereHomSum.add hf hg,by intro u;simp [he,hgE]⟩
  algebraMap_mem':=by
    intro c
    exact ⟨fun _=>c,SphereHomSum.term 0 (sphereHom_const c),by simp⟩

lemma sphereHomAlgebra_separates (d:ℕ):(sphereHomAlgebra d).SeparatesPoints := by
  intro u v huv
  have h : ∃ i:Fin d,u.1 i≠v.1 i:=by
    by_contra! h
    apply huv
    apply Subtype.ext
    exact PiLp.ext h
  obtain ⟨i,hi⟩:=h
  let F:C(UnitSphere d,ℝ):=⟨fun x=>x.1 i,(sphere_coord_proj_contDiff (n:=1) i).continuous.comp continuous_subtype_val⟩
  have hF:F∈sphereHomAlgebra d:=by
    change ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,F u=f u.1
    exact ⟨fun x=>x i,SphereHomSum.term 1 (sphereHom_coord i),by simp [F]⟩
  exact ⟨F,⟨F,hF,rfl⟩,hi⟩

/-- On the genuine compact sphere every continuous scalar function can be
uniformly approximated by finite sums of actual harmonic restrictions. -/
theorem sphereHarmSum_uniform_dense {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ}
    (hf:Continuous f) {ε:ℝ} (hε:0<ε):
    ∃ g:UnitSphere d→ℝ,SphereHarmSum d g ∧ ∀ u,|g u-f u|<ε := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨g,hnear⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (sphereHomAlgebra d) (sphereHomAlgebra_separates d) f hf ε hε
  have hg:=g.property
  change ∃ F:Space d→ℝ,SphereHomSum d F ∧ ∀ u:UnitSphere d,(g: C(UnitSphere d,ℝ)) u=F u.1 at hg
  obtain ⟨F,hF,he⟩:=hg
  refine ⟨fun u=>F u.1,hF.restrict hd,?_⟩
  intro u
  change |F u.1-f u|<ε
  rw [←he u]
  have h:=hnear u
  simpa [Real.norm_eq_abs,abs_sub_comm] using h

#print axioms sphereHarmSum_uniform_dense
end
end R248.Actual
