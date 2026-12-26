import R248.ActualSpherePoisson
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Genuine homogeneous smooth functions on the Euclidean vector space.
Only differentiability and actual scaling law are required; no spectral data
are fields of this predicate. In particular homogeneous polynomials qualify. -/
structure SphereHom {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop where
  smooth : ContDiff ℝ ⊤ f
  scale : ∀ r:ℝ,0<r→∀ x:Space d,f (r • x)=r^n*f x

def SphereHarmonic {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop :=
  SphereHom n f ∧ ∀ x,sphereLaplacian f x=0

lemma sphereHom_zero {d:ℕ} (n:ℕ):SphereHom n (fun _:Space d=>0) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_add {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x+g x) :=
  ⟨hf.smooth.add hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_sub {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x-g x) :=
  ⟨hf.smooth.sub hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_mul {d m n:ℕ} {f g:Space d→ℝ} (hf:SphereHom m f) (hg:SphereHom n g):
    SphereHom (m+n) (fun x=>f x*g x) :=
  ⟨hf.smooth.mul hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr,pow_add];ring⟩
lemma sphereHom_const_mul {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (c:ℝ):
    SphereHom n (fun x=>c*f x) :=
  ⟨contDiff_const.mul hf.smooth,by intro r hr x;simp only [hf.scale r hr];ring⟩
lemma sphereHom_const {d:ℕ} (c:ℝ):SphereHom 0 (fun _:Space d=>c) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_coord {d:ℕ} (i:Fin d):SphereHom 1 (fun x:Space d=>x i) :=
  ⟨sphere_coord_proj_contDiff i,by simp⟩

lemma sphereHom_partial {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+1) f) (i:Fin d):
    SphereHom n (spherePartial f i) := by
  refine ⟨spherePartial_contDiff hf.smooth i,?_⟩
  intro r hr x
  have hDiff (y:Space d):DifferentiableAt ℝ f y:=hf.smooth.differentiable (by simp) y
  have he:(fun y:Space d=>f (r • y))=(fun y:Space d=>r^(n+1)*f y):=funext (hf.scale r hr)
  have hL:=((hDiff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).fderiv
  have hR:=((hDiff x).hasFDerivAt.const_mul (r^(n+1))).fderiv
  change fderiv ℝ (fun y:Space d=>f (r • y)) x = _ at hL
  rw [he,hR] at hL
  have h:=congrArg (fun L:Space d→L[ℝ]ℝ=>L (sphereAxis i)) hL
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul] at h
  unfold spherePartial
  have heq : r*(fderiv ℝ f (r • x)) (sphereAxis i)=
      r*(r^n*(fderiv ℝ f x) (sphereAxis i)) := by
    rw [←h,pow_succ]
    ring
  exact mul_left_cancel₀ hr.ne' heq

lemma sphereHom_degree_zero_const {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f) (x:Space d):
    f x=f 0 := by
  have h:Tendsto (fun n:ℕ=>fluxEps n • x) atTop (𝓝 (0:Space d)):=by
    simpa using fluxEps_tendsto.smul (tendsto_const_nhds : Tendsto (fun _:ℕ=>x) atTop (𝓝 x))
  have ht:=hf.smooth.continuous.continuousAt.tendsto.comp h
  have he:∀ n,f (fluxEps n • x)=f x:=by intro n;rw [hf.scale _ (fluxEps_pos n),pow_zero,one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr (fun n=>he n))

lemma sphereHom_Laplacian {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+2) f):
    SphereHom n (sphereLaplacian f) := by
  refine ⟨sphereLaplacian_contDiff hf.smooth,?_⟩
  intro r hr x
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sphereHom_partial (sphereHom_partial (n:=n+1) hf i) i).scale r hr x

lemma sphereLaplacian_const {d:ℕ} (c:ℝ) (x:Space d):sphereLaplacian (fun _=>c) x=0 := by
  unfold sphereLaplacian spherePartial
  simp

lemma sphereHom_degree_zero_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f):
    SphereHarmonic 0 f := by
  refine ⟨hf,?_⟩
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf)
  intro x
  rw [he,sphereLaplacian_const]

lemma sphereHom_degree_one_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 1 f):
    SphereHarmonic 1 f := by
  refine ⟨hf,?_⟩
  intro x
  unfold sphereLaplacian
  apply Finset.sum_eq_zero
  intro i hi
  have hpi:=sphereHom_degree_zero_const (sphereHom_partial (n:=0) hf i)
  have he:spherePartial f i=(fun _=>spherePartial f i 0):=funext hpi
  rw [he]
  unfold spherePartial
  simp

lemma sphereHom_Euler {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (x:Space d):
    ⟪sphereGradient f x,x⟫_ℝ=(n:ℝ)*f x := by
  have hDiff:DifferentiableAt ℝ f x:=hf.smooth.differentiable (by simp) x
  have hx:((1:ℝ) • x)=x:=one_smul ℝ x
  have he:(fun t:ℝ=>f (t • x))=ᶠ[𝓝 1] (fun t:ℝ=>t^n*f x):=by
    filter_upwards [Ioi_mem_nhds (a:=0) (b:=1) zero_lt_one] with t ht
    exact hf.scale t ht x
  have hL:HasDerivAt (fun t:ℝ=>f (t • x)) ((fderiv ℝ f x) x) 1 := by
    have h:=((hasDerivAt_id (1:ℝ)).smul_const x)
    simp at h
    have hh : HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) := by rw [hx];exact hDiff.hasFDerivAt
    exact hh.comp_hasDerivAt (1:ℝ) (by simpa only [one_mul] using h)
  have hR : HasDerivAt (fun t:ℝ=>t^n*f x) ((n:ℝ)*f x) 1 := by
    simpa using ((hasDerivAt_pow n (1:ℝ)).mul_const (f x))
  rw [←sphere_fderiv_inner]
  exact hL.unique (hR.congr_of_eventuallyEq he)

#print axioms sphereHom_partial
#print axioms sphereHom_Euler
end
end R248.Actual
