import R248.ActualSphereAngularError
import R248.ActualSpherePotentialCurve
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def sphereLatitude {d:ℕ} (i:Fin d) (w:Space d) (t:ℝ):Space d :=
  t • sphereAxis i+Real.sqrt (1-t^2) • w
def sphereLatitudeDr {d:ℕ} (i:Fin d) (w:Space d) (t:ℝ):Space d :=
  sphereAxis i-(t/Real.sqrt (1-t^2)) • w

lemma sphereLatitude_norm {d:ℕ} (i:Fin d) {w:Space d} (hw:‖w‖=1) (hwi:⟪w,sphereAxis i⟫_ℝ=0)
    {t:ℝ} (ht:|t|<1):‖sphereLatitude i w t‖=1 :=by
  have ht2:0<1-t^2:=by nlinarith [abs_lt.mp ht]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold sphereLatitude
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,sphereAxis_norm,hw,
    mul_one,mul_one,sq_abs,sq_abs,Real.sq_sqrt ht2.le,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm w (sphereAxis i),hwi,one_pow]
  ring
lemma sphereLatitude_coord {d:ℕ} (i:Fin d) {w:Space d} (hwi:⟪w,sphereAxis i⟫_ℝ=0)
    (t:ℝ):(sphereLatitude i w t) i=t :=by
  have hw0:w i=0:=by simpa only [sphereAxis_inner] using hwi
  unfold sphereLatitude
  change t*sphereAxis i i+Real.sqrt (1-t^2)*w i=t
  rw [sphereAxis_apply,if_pos rfl,hw0,mul_one,mul_zero,add_zero]
lemma sphereLatitude_hasDeriv {d:ℕ} (i:Fin d) (w:Space d) {t:ℝ} (ht:|t|<1):
    HasDerivAt (sphereLatitude i w) (sphereLatitudeDr i w t) t :=by
  have h:=((hasDerivAt_id t).smul_const (sphereAxis i)).add
    ((sphereAngularSqrt_hasDeriv (D:=1) (by nlinarith [abs_lt.mp ht])).smul_const w)
  unfold sphereLatitude sphereLatitudeDr
  convert h using 1
  simp [neg_div,neg_smul,sub_eq_add_neg]

lemma sphereLatitude_cont {d:ℕ} (i:Fin d) (w:Space d):Continuous (sphereLatitude i w) :=
  (continuous_id.smul continuous_const).add (((continuous_const.sub (continuous_id.pow 2)).sqrt).smul continuous_const)
lemma sphereLatitudeDr_contOn {d:ℕ} (i:Fin d) (w:Space d) :
    ContinuousOn (sphereLatitudeDr i w) (Ioo (-1:ℝ) 1) :=by
  unfold sphereLatitudeDr
  exact continuous_const.continuousOn.sub
    ((continuous_id.continuousOn.div ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
      (fun t ht=>Real.sqrt_ne_zero'.mpr (by dsimp only [id_eq];nlinarith [ht.1,ht.2]))).smul continuous_const.continuousOn)

lemma sphereLatitude_witness {d:ℕ} (v:UnitSphere d) (i:Fin d) (hv:|v.1 i|<1):
    ∃ w:Space d,‖w‖=1 ∧ ⟪w,sphereAxis i⟫_ℝ=0 ∧
      sphereLatitude i w (v.1 i)=v.1 ∧
      sphereLatitudeDr i w (v.1 i)=(1-(v.1 i)^2)⁻¹ • (sphereAxis i-v.1 i • v.1) :=by
  let t:=v.1 i
  let a:=Real.sqrt (1-t^2)
  have ha0:0<1-t^2:=by nlinarith [abs_lt.mp hv]
  have ha:0<a:=Real.sqrt_pos.mpr ha0
  have ha2:a^2=1-t^2:=Real.sq_sqrt ha0.le
  let w:Space d:=a⁻¹ • (v.1-t • sphereAxis i)
  have hin:⟪v.1,sphereAxis i⟫_ℝ=t:=sphereAxis_inner _ _
  have hnorm:‖v.1-t • sphereAxis i‖=a:=by
    apply (sq_eq_sq₀ (norm_nonneg _) ha.le).mp
    rw [norm_sub_sq_real,sphere_unit_norm,norm_smul,Real.norm_eq_abs,sphereAxis_norm,mul_one,sq_abs,
      real_inner_smul_right,hin,ha2]
    ring
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hnorm,inv_mul_cancel₀ ha.ne']
  have hwi:⟪w,sphereAxis i⟫_ℝ=0:=by
    unfold w
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,hin,real_inner_self_eq_norm_sq,sphereAxis_norm,one_pow]
    ring
  refine ⟨w,hw,hwi,?_,?_⟩
  · change t • sphereAxis i+a • w=v.1
    unfold w
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  · change sphereAxis i-(t/a) • w=(1-t^2)⁻¹ • (sphereAxis i-t • v.1)
    unfold w
    rw [smul_smul,←ha2]
    apply PiLp.ext
    intro k
    change sphereAxis i k-(t/a*a⁻¹)*(v.1 k-t*sphereAxis i k)=(a^2)⁻¹*(sphereAxis i k-t*v.1 k)
    field_simp [ha.ne']
    nlinarith [congrArg (fun q:ℝ=>q*sphereAxis i k) ha2]
    
/-- Exact genuine coordinate derivative decomposed into radial and angular
pieces. This is the physical bridge used for the exterior shell response. -/
theorem sphereAngular_chain {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) {i j:Fin d} (hij:i≠j) (v:UnitSphere d) (hv:|v.1 i|<1):
    (∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      ⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      v.1 i*(∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
        spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)+
      (Real.sqrt (d:ℝ)/ρ)*(1-(v.1 i)^2)*sphereAngularDz ω ρ i j (Real.sqrt (d:ℝ)*v.1 i) :=by
  let t:=v.1 i
  let S:=Real.sqrt (d:ℝ)
  let f (u:UnitSphere d):ℝ:=Real.cos (ω*S*u.1 i)
  let Z:=S*t
  have hf:Continuous f:=Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i))
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hS:0<S:=Real.sqrt_pos.mpr hdR
  have hZ:|Z|<S:=by unfold Z;rw [abs_mul,abs_of_pos hS];simpa using mul_lt_mul_of_pos_left hv hS
  have ht:0<1-t^2:=by nlinarith [abs_lt.mp hv]
  obtain ⟨w,hw,hwi,hLat,hDr⟩:=sphereLatitude_witness v i hv
  let a:ℝ:=(t-1)/2
  let b:ℝ:=(t+1)/2
  have hax:a<t:=by unfold a;linarith [(abs_lt.mp hv).1]
  have hbx:t<b:=by unfold b;linarith [(abs_lt.mp hv).2]
  have hsub:Icc a b⊆Ioo (-1:ℝ) 1:=by
    intro r hr
    have ht1:=abs_lt.mp hv
    exact ⟨by unfold a at hr;linarith [hr.1],by unfold b at hr;linarith [hr.2]⟩
  let X (r:ℝ):Space d:=ρ • sphereLatitude i w r
  let V (r:ℝ):Space d:=ρ • sphereLatitudeDr i w r
  have hX:ContinuousOn X (Icc a b):=(continuous_const.smul (sphereLatitude_cont i w)).continuousOn
  have hV:ContinuousOn V (Icc a b):=continuous_const.continuousOn.smul ((sphereLatitudeDr_contOn i w).mono hsub)
  have hN:∀ r∈Icc a b,‖X r‖<1:=by
    intro r hr
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphereLatitude_norm i hw hwi (abs_lt.mpr (hsub hr)),mul_one]
    exact hρ1
  have hD:∀ r∈Icc a b,HasDerivAt X (V r) r:=fun r hr=>
    (sphereLatitude_hasDeriv i w (abs_lt.mpr (hsub hr))).const_smul ρ
  have hL:=sphereBallPotential_curve_hasDeriv (by omega) hf hax hbx hX hV hN hD
  have he:(fun r=>sphereBallPotential f (X r))=ᶠ[𝓝 t]
      (fun r=>sphereAngularFunction d ω i j ρ (S*r)) :=by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hv).1 (abs_lt.mp hv).2] with r hr
    let u:UnitSphere d:=⟨sphereLatitude i w r,by simp [UnitSphere,sphereLatitude_norm i hw hwi (abs_lt.mpr hr)]⟩
    have hu:|u.1 i|<1:=by change |sphereLatitude i w r i|<1;rw [sphereLatitude_coord i hwi];exact abs_lt.mpr hr
    rw [show sphereBallPotential f (X r)=spherePotentialOp ρ f u from sphereBallPotential_pole ρ f u]
    have h:=sphereAngularFunction_eq hij u hu ω ρ
    change spherePotentialOp ρ f u=sphereAngularFunction d ω i j ρ (S*u.1 i) at h
    rw [h]
    congr 2
    exact sphereLatitude_coord i hwi r
  have hR:= (sphereAngularFunction_hasDeriv (by omega) hρ.le hρ1 hZ ω i j).comp t
    ((hasDerivAt_id t).const_mul S)
  have hR':HasDerivAt (fun r=>sphereAngularFunction d ω i j ρ (S*r))
    (sphereAngularDz ω ρ i j Z*S) t:=by convert hR using 1 <;> simp [Function.comp_def,Z] <;> ring
  have hEq:=hL.unique (hR'.congr_of_eventuallyEq he)
  have hXt:X t=ρ • v.1:=by unfold X t;rw [hLat]
  have hVt:V t=(ρ*(1-t^2)⁻¹) • (sphereAxis i-t • v.1):=by unfold V t;rw [hDr,smul_smul]
  rw [hXt,hVt,sphereBallDerivative_pole] at hEq
  have hInt : (∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      (S/ρ)*(1-t^2)*sphereAngularDz ω ρ i j Z :=by
    have heq:(ρ*(1-t^2)⁻¹)*(∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
        sphereAngularDz ω ρ i j Z*S :=by
      rw [←hEq]
      simp_rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by dsimp only;rw [real_inner_smul_left];ring)
    apply mul_left_cancel₀ (mul_ne_zero hρ.ne' (inv_ne_zero ht.ne'))
    rw [heq]
    field_simp [hρ.ne',ht.ne']
    ring
  have hrad:∀ u:UnitSphere d,⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ =
      spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ :=by
    intro u
    unfold sphereDerivativeKernel spherePotentialDr
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_comm u.1 v.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one]
    ring
  have hK:Continuous (fun u:UnitSphere d=>sphereDerivativeKernel ρ u v):=
    ((continuous_const.mul (sphereZonalPower_cont hρ.le hρ1 _ v)).smul
      (continuous_subtype_val.sub continuous_const))
  have hA:Integrable (fun u=>f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (hf.mul (continuous_const.inner hK))
  have hB:Integrable (fun u=>f u*⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (hf.mul (continuous_const.inner hK))
  have hsplit:(∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      (∫ u:UnitSphere d,f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)-
      t*(∫ u:UnitSphere d,f u*⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) :=by
    rw [←integral_const_mul,←integral_sub hA (hB.const_mul _)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    rw [inner_sub_left,real_inner_smul_left]
    ring
  rw [hsplit] at hInt
  simp_rw [hrad] at hInt
  change (∫ u:UnitSphere d,f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
    t*(∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)+(S/ρ)*(1-t^2)*sphereAngularDz ω ρ i j Z
  linarith

#print axioms sphereAngular_chain
end
end R248.Actual
