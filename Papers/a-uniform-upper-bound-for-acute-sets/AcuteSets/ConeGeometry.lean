import AcuteSets.WeightedCancellation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace AcuteSets
open Set Real
open scoped InnerProductSpace
variable {n : ℕ}

/-- The literal angular cone of the manuscript, in its normalized
projection form. It is equivalent to an actual Euclidean angle bound. -/
def ConeMember (a w : Point (n+1)) (θ : ℝ) : Prop := ‖w‖*Real.cos θ≤⟪a,w⟫_ℝ

theorem cone_of_angle {a w : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ : θ≤Real.pi) (hangle : InnerProductGeometry.angle a w≤θ) : ConeMember a w θ := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg a w) hθ hangle
  have hh := mul_le_mul_of_nonneg_left hc (norm_nonneg w)
  have he := InnerProductGeometry.cos_angle_mul_norm_mul_norm a w
  rw [ha,one_mul] at he
  change ‖w‖*Real.cos θ≤⟪a,w⟫_ℝ
  calc
    _ ≤ ‖w‖*Real.cos (InnerProductGeometry.angle a w) := hh
    _ = _ := by rw [mul_comm,he]

/-- A vector in an actual cone of aperture θ<π/2 has positive projection,
with the exact tangent slope bound after division by its projected length. -/
theorem cone_projected_decomposition {a w : Point (n+1)} (ha : ‖a‖=1) (hw : w≠0)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ<Real.pi/2) (hcone : ConeMember a w θ) :
    let l := ⟪a,w⟫_ℝ
    let v := l⁻¹ • w-a
    0<l ∧ w=l • (a+v) ∧ ‖v‖≤Real.tan θ := by
  let l := ⟪a,w⟫_ℝ
  let v := l⁻¹ • w-a
  have hcos : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ1⟩
  have hsin : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hr : 0<‖w‖ := norm_pos_iff.mpr hw
  have hcone' : ‖w‖*Real.cos θ≤l := hcone
  have hl : 0<l := (mul_pos hr hcos).trans_le hcone'
  have hv : w=l • (a+v) := by
    dsimp [v]
    rw [show a+(l⁻¹ • w-a)=l⁻¹ • w by abel,smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  have hvs : ‖v‖^2=(‖w‖/l)^2-1 := by
    change ‖l⁻¹ • w-a‖^2=(‖w‖/l)^2-1
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),
      real_inner_smul_left,real_inner_comm a w,ha]
    change (l⁻¹*‖w‖)^2-2*(l⁻¹*l)+1^2=(‖w‖/l)^2-1
    rw [inv_mul_cancel₀ hl.ne']
    ring
  have hratio : ‖w‖/l≤1/Real.cos θ := (div_le_div_iff₀ hl hcos).mpr (by simpa using hcone')
  have hsq := (sq_le_sq₀ (div_nonneg hr.le hl.le) (div_nonneg zero_le_one hcos.le)).mpr hratio
  have htrig : (1/Real.cos θ)^2-1=(Real.tan θ)^2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have htan : 0≤Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin hcos.le
  exact ⟨hl,hv,(sq_le_sq₀ (norm_nonneg _) htan).mp (by rw [hvs,←htrig];linarith)⟩

/-- Unit normalized directions in the same cone satisfy the exact
cos(2θ) lower bound for their mutual scalar product. -/
theorem unit_cone_pair_dot {a x y : Point (n+1)} (ha : ‖a‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/4) (hcx : Real.cos θ≤⟪a,x⟫_ℝ) (hcy : Real.cos θ≤⟪a,y⟫_ℝ) :
    Real.cos (2*θ)≤⟪x,y⟫_ℝ := by
  let u := ⟪a,x⟫_ℝ
  let v := ⟪a,y⟫_ℝ
  let X := x-u • a
  let Y := y-v • a
  have hcos : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hsin : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hu : 0≤u := hcos.le.trans hcx
  have hv : 0≤v := hcos.le.trans hcy
  have hX : ‖X‖^2=1-u^2 := by
    change ‖x-u • a‖^2=1-u^2
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,real_inner_smul_right,real_inner_comm a x,hx,ha]
    change 1^2-2*(u*u)+(u*1)^2=1-u^2
    ring
  have hY : ‖Y‖^2=1-v^2 := by
    change ‖y-v • a‖^2=1-v^2
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hv,real_inner_smul_right,real_inner_comm a y,hy,ha]
    change 1^2-2*(v*v)+(v*1)^2=1-v^2
    ring
  have hX' : ‖X‖≤Real.sin θ := (sq_le_sq₀ (norm_nonneg _) hsin).mp (by rw [hX]; nlinarith [Real.sin_sq_add_cos_sq θ,(sq_le_sq₀ hcos.le hu).mpr hcx])
  have hY' : ‖Y‖≤Real.sin θ := (sq_le_sq₀ (norm_nonneg _) hsin).mp (by rw [hY]; nlinarith [Real.sin_sq_add_cos_sq θ,(sq_le_sq₀ hcos.le hv).mpr hcy])
  have hdot : ⟪X,Y⟫_ℝ=⟪x,y⟫_ℝ-u*v := by
    change ⟪x-u • a,y-v • a⟫_ℝ=⟪x,y⟫_ℝ-u*v
    simp only [inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,ha]
    rw [real_inner_comm a x]
    change ⟪x,y⟫_ℝ-u*v-(v*u-v*(u*1^2))=⟪x,y⟫_ℝ-u*v
    ring
  have hneg : -((Real.sin θ)^2)≤⟪X,Y⟫_ℝ := by
    have h := abs_real_inner_le_norm X Y
    have hprod := mul_le_mul hX' hY' (norm_nonneg Y) hsin
    linarith [neg_abs_le (⟪X,Y⟫_ℝ),abs_real_inner_le_norm X Y,hprod]
  have huv : Real.cos θ*Real.cos θ≤u*v := mul_le_mul hcx hcy hcos.le hu
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq θ,hdot,huv,hneg]

/-- Geometric opposite-sign projection inequality, in ordinary Euclidean
space. Uses the exact two-direction Gram quadratic form; parallel unit
vectors require no separate division by a vanishing Gram determinant. -/
theorem opposite_projection_sq {x y b : Point (n+1)} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hz : 0≤⟪x,y⟫_ℝ) (ha : 0≤⟪b,x⟫_ℝ) (hb : ⟪b,y⟫_ℝ≤0) :
    ⟪b,x⟫_ℝ^2+⟪b,y⟫_ℝ^2≤‖b‖^2*(1-⟪x,y⟫_ℝ^2) := by
  let z := ⟪x,y⟫_ℝ
  let A := ⟪b,x⟫_ℝ
  let B := -⟪b,y⟫_ℝ
  let Q := A^2+B^2+2*z*A*B
  let u := (A+z*B) • x-(B+z*A) • y
  have hz1 : z≤1 := by dsimp [z]; have h := real_inner_le_norm x y; rwa [hx,hy,one_mul] at h
  have hA : 0≤A := ha
  have hB : 0≤B := neg_nonneg.mpr hb
  have hB' : ⟪b,y⟫_ℝ=-B := by simp [B]
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hQlower : A^2+B^2≤Q := by dsimp [Q]; exact le_add_of_nonneg_right (by positivity)
  have hu1 : ⟪b,u⟫_ℝ=Q := by
    change ⟪b,(A+z*B) • x-(B+z*A) • y⟫_ℝ=Q
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    rw [hB']
    change (A+z*B)*A-(B+z*A)*(-B)=Q
    dsimp [Q]; ring
  have hu2 : ‖u‖^2=(1-z^2)*Q := by
    change ‖(A+z*B) • x-(B+z*A) • y‖^2=_
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hx,hy,mul_one,mul_one,sq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right]
    change (A+z*B)^2-2*((A+z*B)*((B+z*A)*z))+(B+z*A)^2=(1-z^2)*Q
    dsimp [Q]
    ring
  have hbnd := real_inner_le_norm b u
  rw [hu1] at hbnd
  have hsq := (sq_le_sq₀ hQ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hbnd
  rw [mul_pow,hu2] at hsq
  have hz2 : 0≤1-z^2 := sub_nonneg.mpr (by simpa using (sq_le_sq₀ hz zero_le_one).mpr hz1)
  have hQQ : Q≤‖b‖^2*(1-z^2) := by
    rcases eq_or_lt_of_le hQ with he|he
    · rw [←he]; exact mul_nonneg (sq_nonneg _) hz2
    · apply (mul_le_mul_right he).mp
      nlinarith [hsq]
  change A^2+⟪b,y⟫_ℝ^2≤‖b‖^2*(1-z^2)
  rw [hB',neg_sq]
  exact hQlower.trans hQQ

end AcuteSets
