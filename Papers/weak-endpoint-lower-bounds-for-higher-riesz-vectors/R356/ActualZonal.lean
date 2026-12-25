import R356.ActualPolynomialGradient
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1900000

lemma harmonic_unit_lipschitz {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A) {x y:Space d} (hx:‖x‖≤1) (hy:‖y‖≤1):
    |P y-P x|≤polynomialGradConst k*A*‖y-x‖:=by
  have hGrad (z:Space d) (hz:z∈closedBall (0:Space d) 1):
      ‖fderiv ℝ P z‖≤polynomialGradConst k*A:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (polynomialGradConst_pos k).le hA)
    intro v
    rw [sphere_fderiv_inner,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (harmonic_gradient_bound hk hP hA hB (by simpa [mem_closedBall,dist_zero_right] using hz)) (norm_nonneg _))
  have h:=Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z _=>hP.smooth.differentiable (by simp) z) hGrad (convex_closedBall (0:Space d) 1)
    (by simpa [mem_closedBall,dist_zero_right] using hx) (by simpa [mem_closedBall,dist_zero_right] using hy)
  exact h

def zonalPoly {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d) (x:Space d):ℝ:=
  ⟪polyVector (harmY b) u.1,polyVector (harmY b) x⟫_ℝ

lemma zonalPoly_eq_sum {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d) (x:Space d):
    zonalPoly b u x=∑ i,harmY b i u.1*harmY b i x:=by
  unfold zonalPoly
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [polyVector_apply,real_inner_comm] ; ring

lemma zonalPoly_harmonic {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    SphereHarmonic k (zonalPoly b u):=by
  let c:= (Real.sqrt (Fintype.card ι:ℝ))⁻¹
  let g:=∑ i:ι,(harmY b i u.1*c) • b i
  have he:zonalPoly b u=fun x=>harmEval d k x g:=by
    funext x
    rw [zonalPoly_eq_sum]
    unfold g
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,harmY,c]
    apply sum_congr rfl;intro i _;ring
  rw [he]
  exact harmEval_harmonic g

lemma zonalPoly_self {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    zonalPoly b u u.1=1:=by
  rw [zonalPoly,real_inner_self_eq_norm_sq,actual_normalized_vector_norm hd b u,one_pow]

lemma zonalPoly_abs_le_one {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u v:UnitSphere d):
    |zonalPoly b u v.1|≤1:=by
  unfold zonalPoly
  calc
    _≤‖polyVector (harmY b) u.1‖*‖polyVector (harmY b) v.1‖:=abs_real_inner_le_norm _ _
    _=1:=by rw [actual_normalized_vector_norm hd b u,actual_normalized_vector_norm hd b v,one_mul]

def strongRadius (k:ℕ):ℝ:=max 3 (4*polynomialGradConst k)
lemma strongRadius_ge_three (k:ℕ):(3:ℝ)≤strongRadius k:=le_max_left _ _
lemma strongRadius_pos (k:ℕ):0<strongRadius k:=(by norm_num : (0:ℝ)<3).trans_le (strongRadius_ge_three k)

lemma direction_chord_bound {d:ℕ} {r:ℝ} (hr:1<r) (u:UnitSphere d) {y:Space d} (hy:‖y‖≤1):
    ∃ v:UnitSphere d, r • u.1-y=‖r • u.1-y‖ • v.1 ∧ ‖v.1-u.1‖≤2/r:=by
  let z:=r • u.1-y
  have hR:0<r:=zero_lt_one.trans hr
  have hzpos:0<‖z‖:=by
    have h:=norm_add_le z y
    have he:z+y=r • u.1:=by unfold z;abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_unit_norm,mul_one] at h
    linarith
  let v:UnitSphere d:=⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzpos),inv_mul_cancel₀ hzpos.ne'])⟩
  have hz:z=‖z‖ • v.1:=by
    conv_rhs=> dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hzpos.ne',one_smul]
  refine ⟨v,hz,?_⟩
  have hv:‖v.1‖=1:=sphere_unit_norm v
  have he:r • (v.1-u.1)=(r-‖z‖) • v.1-y:=by
    rw [smul_sub,sub_smul,←hz]
    unfold z
    abel
  have hDiff:|r-‖z‖|≤‖y‖:=by
    have H:=abs_norm_sub_norm_le (r • u.1) z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_unit_norm,mul_one] at H
    have he:r • u.1-z=y:=by unfold z;abel
    rwa [he] at H
  have hD:‖r • (v.1-u.1)‖≤2:=calc
    _=‖(r-‖z‖) • v.1-y‖:=by rw [he]
    _≤‖(r-‖z‖) • v.1‖+‖y‖:=norm_sub_le _ _
    _≤2:=by rw [norm_smul,Real.norm_eq_abs,hv,mul_one];linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR] at hD
  exact (le_div_iff₀ hR).mpr (by linarith)

theorem zonal_positive_ball {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    {r:ℝ} (hr:strongRadius k≤r) (u:UnitSphere d) {y:Space d} (hy:‖y‖≤1):
    ∃ v:UnitSphere d,r • u.1-y=‖r • u.1-y‖ • v.1 ∧ 1/2≤zonalPoly b u v.1:=by
  have hR:1<r:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hr)
  obtain ⟨v,he,hDist⟩:=direction_chord_bound hR u hy
  refine ⟨v,he,?_⟩
  have hL:=harmonic_unit_lipschitz hk (zonalPoly_harmonic b u).1 (by norm_num)
    (zonalPoly_abs_le_one hd b u) (by rw [sphere_unit_norm]) (by rw [sphere_unit_norm]) (x:=u.1) (y:=v.1)
  rw [zonalPoly_self hd b u,mul_one] at hL
  have hG:4*polynomialGradConst k≤r:=(le_max_right _ _).trans hr
  have hG2:polynomialGradConst k*(2/r)≤1/2:=by
    rw [←mul_div_assoc,div_le_iff₀ (zero_lt_one.trans hR)]
    linarith
  have H:|zonalPoly b u v.1-1|≤1/2:=hL.trans
    ((mul_le_mul_of_nonneg_left hDist (polynomialGradConst_pos k).le).trans hG2)
  have h:=abs_le.mp H
  linarith

end
end R356.Actual
