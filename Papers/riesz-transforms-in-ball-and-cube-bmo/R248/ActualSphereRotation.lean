import R248.ActualSphereAngularMass
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

/-- Actual orthonormal two-frame extension. No conditional-coordinate law is
assumed: the extension comes from finite-dimensional Euclidean geometry. -/
lemma sphere_frame_isometry {d:ℕ} {i j:Fin d} (hij:i≠j) {x y:Space d}
    (hx:‖x‖=1) (hy:‖y‖=1) (hxy:⟪x,y⟫_ℝ=0):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U (sphereAxis i)=x ∧ U (sphereAxis j)=y := by
  let w:Fin d→Space d:=fun k=>if k=i then x else y
  let s:Set (Fin d):={i,j}
  have hw:Orthonormal ℝ (s.restrict w) := by
    classical
    rw [orthonormal_iff_ite]
    intro a b
    have ha:a.1=i∨a.1=j:=by exact (Set.mem_insert_iff.mp a.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    have hb:b.1=i∨b.1=j:=by exact (Set.mem_insert_iff.mp b.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,ite_true,hab,ite_true,real_inner_self_eq_norm_sq,hx,one_pow]
    · have hab:a≠b:=by intro h;apply hij;rw [←ha,←hb,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,hxy]
    · have hab:a≠b:=by intro h;apply hij;rw [←hb,←ha,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,real_inner_comm x y,hxy]
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,if_neg (Ne.symm hij),hab,ite_true,real_inner_self_eq_norm_sq,hy,one_pow]
  obtain ⟨B,hB⟩:=hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank ℝ (Space d)=Fintype.card (Fin d))
  refine ⟨B.repr.symm,?_,?_⟩
  · unfold sphereAxis
    rw [B.repr_symm_single,hB i (by simp [s])]
    simp [w]
  · unfold sphereAxis
    rw [B.repr_symm_single,hB j (by simp [s])]
    simp [w,Ne.symm hij]

/-- A genuine orthogonal frame in the plane of a unit point and coordinate
axis, yielding the exact transverse coordinate map. -/
lemma sphere_axis_frame {d:ℕ} {i j:Fin d} (hij:i≠j) (v:UnitSphere d)
    (hv:|v.1 i|<1):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,
      U (sphereAxis j)=v.1 ∧
      ∀ u:Space d,(U u) i=v.1 i*u j+Real.sqrt (1-(v.1 i)^2)*u i := by
  let t:=v.1 i
  let a:=Real.sqrt (1-t^2)
  have ha0:0<1-t^2:=by
    have h:=abs_lt.mp hv
    dsimp [t] at *
    nlinarith
  have ha:0<a:=Real.sqrt_pos.mpr ha0
  have ha2:a^2=1-t^2:=Real.sq_sqrt ha0.le
  let w:Space d:=a⁻¹ • (sphereAxis i-t • v.1)
  have hvnorm:=sphere_unit_norm v
  have hvi:⟪v.1,sphereAxis i⟫_ℝ=t:=sphereAxis_inner _ _
  have hin:⟪v.1,v.1⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,hvnorm,one_pow]
  have hnorm:‖sphereAxis i-t • v.1‖=a:=by
    apply (sq_eq_sq₀ (norm_nonneg _) ha.le).mp
    rw [norm_sub_sq_real,sphereAxis_norm,norm_smul,Real.norm_eq_abs,hvnorm,mul_one,sq_abs,
      real_inner_smul_right,real_inner_comm v.1 (sphereAxis i),hvi,ha2]
    ring
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hnorm,inv_mul_cancel₀ ha.ne']
  have hwv:⟪w,v.1⟫_ℝ=0:=by
    unfold w
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_comm v.1 (sphereAxis i),hvi,hin]
    ring
  obtain ⟨U,hUi,hUj⟩:=sphere_frame_isometry hij hw hvnorm hwv
  refine ⟨U,hUj,?_⟩
  intro u
  have he:sphereAxis i=t • v.1+a • w:=by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  rw [←sphereAxis_inner (U u) i,he,inner_add_right,real_inner_smul_right,real_inner_smul_right,←hUj,←hUi,
    U.inner_map_map,U.inner_map_map,sphereAxis_inner,sphereAxis_inner,hUj]

def sphereAngularFunction (d:ℕ) (ω:ℝ) (i j:Fin d) (ρ z:ℝ):ℝ:=
  ∫ u:UnitSphere d,Real.cos (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
    spherePotentialScalar d ρ (u.1 j) ∂sphereProb d

/-- Actual zonal law in a fixed reference frame. The varying physical pole
is moved by a true orthogonal transformation, and its coordinate along the
original axis becomes the explicit two-coordinate expression. -/
theorem sphereAngularFunction_eq {d:ℕ} {i j:Fin d} (hij:i≠j) (v:UnitSphere d)
    (hv:|v.1 i|<1) (ω ρ:ℝ):
    spherePotentialOp ρ (fun u=>Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) v=
      sphereAngularFunction d ω i j ρ (Real.sqrt (d:ℝ)*v.1 i) := by
  obtain ⟨U,hUj,hUi⟩:=sphere_axis_frame hij v hv
  have h:=(sphereProb_invariant U).integral_comp (sphereIsometry U).measurableEmbedding
    (fun u:UnitSphere d=>Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ)
  unfold spherePotentialOp sphereAngularFunction
  rw [←h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  change Real.cos (ω*Real.sqrt (d:ℝ)*(U u.1) i)*spherePotentialScalar d ρ ⟪U u.1,v.1⟫_ℝ=_
  have hD:0≤(d:ℝ):=by positivity
  have hv2:0≤1-(v.1 i)^2:=by nlinarith [abs_lt.mp hv]
  have hs:Real.sqrt (d:ℝ)*Real.sqrt (1-(v.1 i)^2)=
      Real.sqrt ((d:ℝ)-(Real.sqrt (d:ℝ)*v.1 i)^2):=by
    rw [←Real.sqrt_mul hD, mul_pow,Real.sq_sqrt hD]
    congr 1
    ring
  rw [hUi,←hUj,U.inner_map_map,sphereAxis_inner,hUj]
  congr 1
  congr 1
  calc
    _=ω*(Real.sqrt (d:ℝ)*v.1 i*u.1 j+
      (Real.sqrt (d:ℝ)*Real.sqrt (1-(v.1 i)^2))*u.1 i):=by ring
    _=_:=by rw [hs]

#print axioms sphereAngularFunction_eq
end
end R248.Actual
