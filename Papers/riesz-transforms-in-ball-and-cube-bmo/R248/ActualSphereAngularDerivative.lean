import R248.ActualSphereRotation
import R248.ActualSphereAngularCoefficient
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

def sphereAngularDz {d:ℕ} (ω ρ:ℝ) (i j:Fin d) (z:ℝ):ℝ :=
  ∫ u:UnitSphere d,(-ω)*Real.sin (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
    (u.1 j-z/Real.sqrt ((d:ℝ)-z^2)*u.1 i)*sphereAngularMeasureWeight ρ j u ∂sphereProb d

lemma sphereAngularSqrt_hasDeriv {D z:ℝ} (hz:0<D-z^2):
    HasDerivAt (fun x=>Real.sqrt (D-x^2)) (-z/Real.sqrt (D-z^2)) z :=by
  have h:=((hasDerivAt_const z D).sub (hasDerivAt_pow 2 z)).sqrt hz.ne'
  convert h using 1
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,zero_sub]
  field_simp [Real.sqrt_ne_zero'.mpr hz]
  ring

lemma sphereAngular_integrand_hasDeriv {d:ℕ} {z:ℝ} (hz:0<(d:ℝ)-z^2)
    (ω ρ:ℝ) (i j:Fin d) (u:UnitSphere d):
    HasDerivAt (fun x=>Real.cos (ω*(x*u.1 j+Real.sqrt ((d:ℝ)-x^2)*u.1 i))*
      sphereAngularMeasureWeight ρ j u)
      ((-ω)*Real.sin (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
      (u.1 j-z/Real.sqrt ((d:ℝ)-z^2)*u.1 i)*sphereAngularMeasureWeight ρ j u) z :=by
  have h:=(((((hasDerivAt_id z).mul_const (u.1 j)).add
    ((sphereAngularSqrt_hasDeriv hz).mul_const (u.1 i))).const_mul ω).cos).mul_const
      (sphereAngularMeasureWeight ρ j u)
  convert h using 1
  simp
  ring_nf
  simp

theorem sphereAngularFunction_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {z:ℝ} (hz:|z|<Real.sqrt (d:ℝ)) (ω:ℝ) (i j:Fin d):
    HasDerivAt (sphereAngularFunction d ω i j ρ) (sphereAngularDz ω ρ i j z) z :=by
  let S:=Real.sqrt (d:ℝ)
  let a:ℝ:=(z-S)/2
  let b:ℝ:=(z+S)/2
  have hz0:=abs_lt.mp hz
  have ha:a<z:=by unfold a S;linarith
  have hb:z<b:=by unfold b S;linarith
  have hpos:∀ r∈Icc a b,0<(d:ℝ)-r^2:=by
    intro r hr
    have h1:-S<r:=by have:=hr.1;unfold a S at *;linarith
    have h2:r<S:=by have:=hr.2;unfold b S at *;linarith
    have hS0:0≤S:=Real.sqrt_nonneg _
    have hsq:= (sq_lt_sq₀ (abs_nonneg r) hS0).mpr (abs_lt.mpr ⟨h1,h2⟩)
    rw [sq_abs,Real.sq_sqrt (by positivity)] at hsq
    linarith
  let K:Set (ℝ×UnitSphere d):=Icc a b ×ˢ univ
  let g (p:ℝ×UnitSphere d):ℝ:=ω*(p.1*p.2.1 j+Real.sqrt ((d:ℝ)-p.1^2)*p.2.1 i)
  have hG:Continuous g:=by
    unfold g
    exact continuous_const.mul ((continuous_fst.mul ((sphere_coord_cont j).comp continuous_snd)).add
      (((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul ((sphere_coord_cont i).comp continuous_snd)))
  have hw:Continuous (sphereAngularMeasureWeight ρ j):=sphereAngularMeasureWeight_cont hρ hρ1 j
  let F (r:ℝ) (u:UnitSphere d):ℝ:=Real.cos (g (r,u))*sphereAngularMeasureWeight ρ j u
  let H (r:ℝ) (u:UnitSphere d):ℝ:=(-ω)*Real.sin (g (r,u))*
    (u.1 j-r/Real.sqrt ((d:ℝ)-r^2)*u.1 i)*sphereAngularMeasureWeight ρ j u
  have hF:ContinuousOn (Function.uncurry F) K:=
    ((Real.continuous_cos.comp hG).mul (hw.comp continuous_snd)).continuousOn
  have hH:ContinuousOn (Function.uncurry H) K :=by
    have hi:Continuous (fun p:ℝ×UnitSphere d=>p.2.1 i):=(sphere_coord_cont i).comp continuous_snd
    have hj:Continuous (fun p:ℝ×UnitSphere d=>p.2.1 j):=(sphere_coord_cont j).comp continuous_snd
    have hs:Continuous (fun p:ℝ×UnitSphere d=>Real.sqrt ((d:ℝ)-p.1^2)):=(continuous_const.sub (continuous_fst.pow 2)).sqrt
    have hdiv:(ContinuousOn (fun p:ℝ×UnitSphere d=>p.1/Real.sqrt ((d:ℝ)-p.1^2)) K):=
      continuous_fst.continuousOn.div hs.continuousOn (fun p hp=>Real.sqrt_ne_zero'.mpr (hpos p.1 hp.1))
    exact ((continuous_const.mul (Real.continuous_sin.comp hG)).continuousOn.mul (hj.continuousOn.sub (hdiv.mul hi.continuousOn))).mul
      (hw.comp continuous_snd).continuousOn
  exact sphereParam_hasDeriv hd ha hb hF hH (fun r hr u=>sphereAngular_integrand_hasDeriv (hpos r hr) ω ρ i j u)

/-- Reflection of the true transverse coordinate annihilates the odd sine
part, yielding the coefficient that will remain after freezing the phase. -/
lemma sphereAngular_sin_reflect {d:ℕ} {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1) (ω z:ℝ) (i j:Fin d) (hij:i≠j):
    (∫ u:UnitSphere d,u.1 j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*u.1 i))*
      sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      sphereAngularB ω ρ i j*Real.sin (ω*z) :=by
  let W:=sphereAngularMeasureWeight ρ j
  let F (u:UnitSphere d):ℝ:=u.1 j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*u.1 i))*W u
  have h:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
    (sphereIsometry (reflectCoordinate i)).measurableEmbedding F
  have he:(fun u:UnitSphere d=>F (sphereIsometry (reflectCoordinate i) u))=
      fun u=>u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u :=by
    funext u
    change (reflectCoordinate i u.1) j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*(reflectCoordinate i u.1) i))*
      spherePotentialScalar d ρ ((reflectCoordinate i u.1) j)=_
    rw [reflectCoordinate_apply,reflectCoordinate_apply,if_neg (Ne.symm hij),if_pos rfl,mul_neg,←sub_eq_add_neg]
    rfl
  rw [he] at h
  have he2:(fun u:UnitSphere d=>F u+
      u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u)=
      fun u=>2*(u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*W u)*Real.sin (ω*z):=by
    funext u
    unfold F
    rw [mul_add,mul_sub,Real.sin_add,Real.sin_sub]
    ring
  have hW:=sphereAngularMeasureWeight_cont hρ0 hρ1 j
  have hd:0<d:=Fin.pos_iff_nonempty.mpr ⟨i⟩
  have hFc:Continuous F:=((sphere_coord_cont j).mul (Real.continuous_sin.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (sphere_coord_cont i)))))).mul hW
  have hGc:Continuous (fun u:UnitSphere d=>u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u):=
    ((sphere_coord_cont j).mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (sphere_coord_cont i)))))).mul hW
  have hI:=integral_add (sphereProb_integrable_cont hd hFc) (sphereProb_integrable_cont hd hGc)
  rw [he2,integral_mul_const,integral_const_mul,h] at hI
  change 2*sphereAngularB ω ρ i j*Real.sin (ω*z)=_ at hI
  unfold F at hI
  linarith

#print axioms sphereAngularFunction_hasDeriv
#print axioms sphereAngular_sin_reflect
end
end R248.Actual
