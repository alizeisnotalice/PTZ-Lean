import R356.ActualL2PVBridge
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace R356.Actual
open R248.Actual Polynomial MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace Polynomial
noncomputable section
set_option maxHeartbeats 2400000

/-- Restrict any genuine homogeneous polynomial to an affine real line. -/
theorem hom_line_polynomial {d k:ℕ} {f:Space d→ℝ} (hf:HomPolynomial d k f)
    (x v:Space d):
    ∃ p:ℝ[X],p.natDegree≤k ∧ ∀ t:ℝ,p.eval t=f (x+t • v):=by
  induction k generalizing f with
  | zero=>
    obtain ⟨c,rfl⟩:=hf
    exact ⟨Polynomial.C c,by simp,by simp⟩
  | succ k ih=>
    obtain ⟨g,hg,he⟩:=hf
    choose p hp hE using fun i=>ih (hg i)
    let q:Fin d→ℝ[X]:=fun i=>Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i)
    have hq (i:Fin d):(q i).natDegree≤1:=by
      unfold q
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    refine ⟨∑ i,q i*p i,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _=>by
      exact (Polynomial.natDegree_mul_le_of_le (hq i) (hp i)).trans (by omega)),?_⟩
    intro t
    rw [he,Polynomial.eval_finset_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,hE i]
    simp only [q,eval_add,eval_C,eval_mul,eval_X,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

def lineNode (k:ℕ) (i:Fin (k+1)):ℝ:=(i.1:ℝ)/(k+1:ℕ)

lemma lineNode_injective (k:ℕ):Function.Injective (lineNode k):=by
  intro a b h
  unfold lineNode at h
  apply Fin.ext
  have hK:(((k+1:ℕ):ℝ))≠0:=by positivity
  exact_mod_cast (div_left_inj' hK).mp h

lemma lineNode_unit (k:ℕ) (i:Fin (k+1)):|lineNode k i|≤1:=by
  unfold lineNode
  have h0:0≤(i.1:ℝ)/((k+1:ℕ):ℝ):=by positivity
  rw [abs_of_nonneg h0,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast i.2.le

def lineDerivConst (k:ℕ):ℝ:=1+∑ i:Fin (k+1),|(Lagrange.basis univ (lineNode k) i).derivative.eval 0|
lemma lineDerivConst_pos (k:ℕ):0<lineDerivConst k:=by unfold lineDerivConst;positivity

lemma line_derivative_bound {k:ℕ} {p:ℝ[X]} (hp:p.natDegree≤k) {A:ℝ} (hA:0≤A)
    (hB:∀ t,|t|≤1→|p.eval t|≤A):|p.derivative.eval 0|≤lineDerivConst k*A:=by
  have hP:p.degree < #(univ:Finset (Fin (k+1))):=by
    have hle:p.degree≤(k:WithBot ℕ):=p.degree_le_natDegree.trans (by exact_mod_cast hp)
    simpa only [card_univ,Fintype.card_fin] using hle.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  have hEq:=Lagrange.eq_interpolate (s:=univ) (v:=lineNode k) (lineNode_injective k).injOn hP
  have hDer:p.derivative.eval 0=∑ i:Fin (k+1),p.eval (lineNode k i)*(Lagrange.basis univ (lineNode k) i).derivative.eval 0:=by
    nth_rw 1 [hEq]
    simp [Lagrange.interpolate_apply,Polynomial.derivative_mul,Polynomial.eval_finset_sum]
  rw [hDer]
  calc
    _≤∑ i:Fin (k+1),|p.eval (lineNode k i)*(Lagrange.basis univ (lineNode k) i).derivative.eval 0|:=abs_sum_le_sum_abs _ _
    _≤∑ i:Fin (k+1), A*|(Lagrange.basis univ (lineNode k) i).derivative.eval 0|:=by
      apply sum_le_sum;intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_right (hB _ (lineNode_unit k i)) (abs_nonneg _)
    _≤_:=by rw [←mul_sum,lineDerivConst];nlinarith

lemma hom_bound_from_unit {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A) (x:Space d):|P x|≤A*‖x‖^k:=by
  by_cases hx:x=0
  · subst x
    simp [harmonic_zero_at_origin hk hP,zero_pow hk.ne']
  let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
  have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have hF:P x=‖x‖^k*P u.1:=by rw [←hP.scale _ (norm_pos_iff.mpr hx),he]
  rw [hF,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) _)

def polynomialGradConst (k:ℕ):ℝ:=lineDerivConst k*2^k
lemma polynomialGradConst_pos (k:ℕ):0<polynomialGradConst k:=mul_pos (lineDerivConst_pos k) (by positivity)

theorem harmonic_polynomial_directional_bound {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A)
    {x v:Space d} (hx:‖x‖≤1) (hv:‖v‖≤1):
    |fderiv ℝ P x v|≤polynomialGradConst k*A:=by
  obtain ⟨p,hp,hE⟩:=hom_line_polynomial (sphereHom_iff_polynomial.mp hP) x v
  have hLine (t:ℝ) (ht:|t|≤1):|p.eval t|≤2^k*A:=by
    rw [hE]
    have hN:‖x+t • v‖≤2:=(norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs];nlinarith [mul_le_mul ht hv (norm_nonneg v) zero_le_one])
    calc
      _≤A*‖x+t • v‖^k:=hom_bound_from_unit hk hP hA hB _
      _≤A*2^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN _) hA
      _=_:=by ring
  have hD:HasDerivAt (fun t:ℝ=>P (x+t • v)) (fderiv ℝ P x v) 0:=by
    have hh:=((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have H:HasFDerivAt P (fderiv ℝ P x) (x+(0:ℝ) • v):=by simp;exact (hP.smooth.differentiable (by simp) x).hasFDerivAt
    simpa using H.comp_hasDerivAt 0 hh
  have hEq:fderiv ℝ P x v=p.derivative.eval 0:=hD.unique ((p.hasDerivAt 0).congr_of_eventuallyEq (Eventually.of_forall (fun t=>(hE t).symm)))
  rw [hEq]
  exact (line_derivative_bound hp (by positivity) hLine).trans (by unfold polynomialGradConst;ring_nf;exact le_rfl)

theorem harmonic_gradient_bound {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A)
    {x:Space d} (hx:‖x‖≤1):
    ‖sphereGradient P x‖≤polynomialGradConst k*A:=by
  let g:=sphereGradient P x
  by_cases hz:g=0
  · change ‖g‖≤_;rw [hz,norm_zero];exact mul_nonneg (polynomialGradConst_pos k).le hA
  let v:=‖g‖⁻¹ • g
  have hv:‖v‖=1:=by unfold v;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h:=harmonic_polynomial_directional_bound hk hP hA hB hx hv.le
  have he:⟪sphereGradient P x,v⟫_ℝ=‖g‖:=by
    change ⟪g,‖g‖⁻¹ • g⟫_ℝ=‖g‖
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hz];ring
  rw [sphere_fderiv_inner,he,abs_of_nonneg (norm_nonneg _)] at h
  exact h

end
end R356.Actual
