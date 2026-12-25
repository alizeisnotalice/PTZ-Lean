import R210.ActualBoundaryGeometry
import R210.ActualAffineKernels
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

def edgeCenter (N:ℕ) (α:ℝ) (j:ℤ):Plane:=apothem N • normal (normalAngle N α j)

def edgeMid (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=(edgeLeft N α j+edgeRight N α j)/2

lemma edgeMid_eq (N:ℕ) (α:ℝ) (j:ℤ):edgeMid N α j=apothem N*Real.cos (normalAngle N α j):=by
  unfold edgeMid edgeLeft edgeRight
  rw [vertex_previous]
  change (Real.cos (normalAngle N α j+Real.pi/(N:ℝ))+Real.cos (normalAngle N α j-Real.pi/(N:ℝ)))/2=_
  rw [Real.cos_add,Real.cos_sub]
  unfold apothem;ring

lemma edgeCenter_coord (N:ℕ) (α:ℝ) (j:ℤ):coord (normalAngle N α j) (edgeCenter N α j)=apothem N:=by
  unfold coord edgeCenter normal
  simp [PiLp.smul_apply,smul_eq_mul]
  calc _=apothem N*(Real.cos (normalAngle N α j)^2+Real.sin (normalAngle N α j)^2):=by ring
       _=_:=by rw [Real.cos_sq_add_sin_sq];ring

lemma edgeCenter_tac (N:ℕ) (α:ℝ) (j:ℤ):tac (normalAngle N α j) (edgeCenter N α j)=0:=by
  unfold tac edgeCenter normal
  simp [PiLp.smul_apply,smul_eq_mul]
  ring

lemma tac_sub (θ:ℝ) (x y:Plane):tac θ (x-y)=tac θ x-tac θ y:=by
  unfold tac;simp [PiLp.sub_apply];ring

lemma upperEdge_horizontal_close {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {δ:ℝ} (h1:1/(N:ℝ)≤δ) (h2:δ≤2/(N:ℝ)) {x:ℝ}
    (hx:x∈Icc (edgeLeft N α j) (edgeRight N α j)):
    |x-edgeCenter N α j 0|≤4*δ:=by
  have H:edgeCenter N α j 0=edgeMid N α j:=by rw [edgeMid_eq];simp [edgeCenter,normal,PiLp.smul_apply,smul_eq_mul]
  rw [H]
  have HW:edgeRight N α j-edgeLeft N α j≤8*δ:=(upperEdge_width hN hj h1 h2).2
  unfold edgeMid
  exact abs_le.mpr ⟨by linarith [hx.1,HW],by linarith [hx.2,HW]⟩

lemma edgeCenter_norm_sq (N:ℕ) (α:ℝ) (j:ℤ):‖edgeCenter N α j‖^2=apothem N^2:=by
  have H:=coord_tac_sq (normalAngle N α j) (edgeCenter N α j)
  rw [edgeCenter_coord,edgeCenter_tac] at H
  nlinarith

lemma edgeCenter_ypos {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0≤edgeCenter N α j 1:=by
  change 0≤apothem N*Real.sin (normalAngle N α j)
  exact mul_nonneg (apothem_pos (by omega)).le (upperEdge_sin_pos hN hj).le

lemma boundary_support_deficit {J:ℕ} {ξ:Plane} (h:boundaryFn J ξ≠0):
    |radialDeficit ξ|≤17*(coarseH J)^2:=by
  obtain ⟨hL,hU⟩:=boundaryProfile_support h
  have hA:= (lt_div_iff₀ (sq_pos_of_pos (coarseH_pos J))).mp hL
  have hB:= (div_lt_iff₀ (sq_pos_of_pos (coarseH_pos J))).mp hU
  exact abs_le.mpr ⟨by linarith [sq_nonneg (coarseH J)],hB.le⟩

lemma norm_plane_sq (x:Plane):‖x‖^2=(x 0)^2+(x 1)^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]

lemma edge_local_coordinates {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {J:ℕ} (hd:coarseH J≤1/1024) (h1:1/(N:ℝ)≤coarseH J) (h2:coarseH J≤2/(N:ℝ))
    {ξ:Plane} (hξ:ξ∈edgeArcCell N α J j):
    |tac (normalAngle N α j) (ξ-edgeCenter N α j)|≤168*coarseH J ∧
    |coord (normalAngle N α j) (ξ-edgeCenter N α j)|≤30000*(coarseH J)^2:=by
  let δ:=coarseH J
  let θ:=normalAngle N α j
  let c:=edgeCenter N α j
  let a:=apothem N
  have hδ:0<δ:=coarseH_pos J
  have hδsq:δ^2≤δ:=by nlinarith [mul_nonneg hδ.le (show 0≤1-δ by linarith)]
  have hA:=apothem_large hN
  have hA1:=apothem_le_one N
  have hpos:=apothem_pos (by omega:3≤N)
  have hcx:|c 0|≤1:=by
    change |a*Real.cos θ|≤1
    rw [abs_mul,abs_of_pos hpos]
    exact (mul_le_mul hA1 (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have Hξ:=boundary_support_geometry (show coarseH J≤1/128 by linarith) hξ.2.2 hξ.2.1
  have hx:=upperEdge_horizontal_close hN hj h1 h2 hξ.1
  have hcy:=edgeCenter_ypos hN hj
  have HR:=boundary_support_deficit hξ.2.2
  have HA:=apothem_deficit hN h1
  have Hdiff:|‖ξ‖^2-‖c‖^2|≤33*δ^2:=by
    rw [edgeCenter_norm_sq]
    rw [radialDeficit_norm] at HR
    calc
      _=|(1-apothem N^2)-(1-‖ξ‖^2)|:=by congr 1;ring
      _≤|1-apothem N^2|+|1-‖ξ‖^2|:=abs_sub _ _
      _≤_:=by rw [abs_of_nonneg HA.1];linarith [HA.2,HR]
  have Hxsq:|(ξ 0)^2-(c 0)^2|≤8*δ:=by
    rw [show (ξ 0)^2-(c 0)^2=(ξ 0-c 0)*(ξ 0+c 0) by ring,abs_mul]
    have Hsum:|ξ 0+c 0|≤2:=(abs_add_le _ _).trans (by linarith [Hξ.1,hcx])
    exact (mul_le_mul hx Hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Hysq:|(ξ 1)^2-(c 1)^2|≤41*δ:=by
    rw [norm_plane_sq,norm_plane_sq] at Hdiff
    calc
      _=|((ξ 0)^2+(ξ 1)^2-((c 0)^2+(c 1)^2))-((ξ 0)^2-(c 0)^2)|:=by congr 1;ring
      _≤_:=by exact abs_sub _ _
      _≤_:=by linarith [Hdiff,Hxsq,hδsq]
  have hy:|ξ 1-c 1|≤164*δ:=by
    rw [show (ξ 1)^2-(c 1)^2=(ξ 1-c 1)*(ξ 1+c 1) by ring,abs_mul,
      abs_of_nonneg (show 0≤ξ 1+c 1 by change 0≤c 1 at hcy;linarith [Hξ.2.1,hcy])] at Hysq
    have HH:|ξ 1-c 1| *(1/4:ℝ)≤41*δ:=(mul_le_mul_of_nonneg_left (by linarith [hξ.2.1,hcy]) (abs_nonneg _)).trans Hysq
    linarith
  have hT:|tac θ (ξ-c)|≤168*δ:=by
    unfold tac
    simp only [PiLp.sub_apply]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg]
    have H1:=mul_le_mul hx (abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩) (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul hy (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (abs_nonneg _) (by positivity)
    linarith
  have hC:|coord θ (ξ-c)|≤168*δ:=by
    unfold coord
    simp only [PiLp.sub_apply]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have H1:=mul_le_mul hx (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul hy (abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩) (abs_nonneg _) (by positivity)
    linarith
  have HC:coord θ c=a:=edgeCenter_coord N α j
  have HT:tac θ c=0:=edgeCenter_tac N α j
  rw [coord_sub,HC] at hC
  rw [tac_sub,HT,sub_zero] at hT
  have hDom:1≤coord θ ξ+a:=by
    have H:= (abs_le.mp hC).1
    change |coord θ ξ-a|≤168*δ at hC
    have hd':δ≤1/1024:=hd
    linarith [hA,H,hd']
  have Hsq:|coord θ ξ^2-a^2|≤30000*δ^2:=by
    have HE:=coord_tac_sq θ ξ
    have hTT:=pow_le_pow_left₀ (abs_nonneg _) hT 2
    rw [sq_abs] at hTT
    calc
      _=|(‖ξ‖^2-a^2)-(tac θ ξ)^2|:=by congr 1;linear_combination HE
      _≤|‖ξ‖^2-a^2|+|(tac θ ξ)^2|:=abs_sub _ _
      _≤_:=by rw [edgeCenter_norm_sq] at Hdiff;rw [abs_of_nonneg (sq_nonneg (tac θ ξ))];nlinarith
  have Hfinal:|coord θ ξ-a|≤30000*δ^2:=by
    rw [show coord θ ξ^2-a^2=(coord θ ξ-a)*(coord θ ξ+a) by ring,abs_mul,abs_of_nonneg (show 0≤coord θ ξ+a by linarith)] at Hsq
    exact (le_mul_of_one_le_right (abs_nonneg _) hDom).trans Hsq
  exact ⟨by rw [tac_sub,HT,sub_zero];exact hT,by rw [coord_sub,HC];exact Hfinal⟩

def edgeForward (δ θ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=
  LinearEquiv.ofBijective (shiftLinear δ⁻¹ (δ^2)⁻¹ θ) (by
    constructor
    · intro x y hh
      have H:=tac_shift δ⁻¹ (δ^2)⁻¹ θ x
      have H':=tac_shift δ⁻¹ (δ^2)⁻¹ θ y
      rw [hh, H',div_inv_eq_mul,div_inv_eq_mul] at H
      have G:=coord_shift δ⁻¹ (δ^2)⁻¹ θ x
      have G':=coord_shift δ⁻¹ (δ^2)⁻¹ θ y
      rw [hh,G',div_inv_eq_mul,div_inv_eq_mul] at G
      apply PiLp.ext
      intro i;fin_cases i
      · exact mul_right_cancel₀ hδ.ne' H.symm
      · exact mul_right_cancel₀ (sq_pos_of_pos hδ).ne' G.symm
    · intro x
      refine ⟨!₂[tac θ x/δ,coord θ x/δ^2],?_⟩
      rw [shiftLinear_apply]
      unfold shift
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,div_inv_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,tangent,normal,div_mul_cancel₀ _ hδ.ne',div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne',tac,coord]
      · linear_combination (x 0) * (Real.cos_sq_add_sin_sq θ)
      · linear_combination (x 1) * (Real.cos_sq_add_sin_sq θ))

def edgeNormalization (δ θ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=(edgeForward δ θ hδ).symm

lemma edgeForward_apply (δ θ:ℝ) (hδ:0<δ) (z:Plane):
    edgeForward δ θ hδ z=(δ*z 0)•tangent θ+(δ^2*z 1)•normal θ:=by
  change shiftLinear δ⁻¹ (δ^2)⁻¹ θ z=_
  rw [shiftLinear_apply]
  unfold shift
  simp [div_inv_eq_mul,mul_comm]

lemma edgeNormalization_apply (δ θ:ℝ) (hδ:0<δ) (x:Plane):
    edgeNormalization δ θ hδ x=!₂[tac θ x/δ,coord θ x/δ^2]:=by
  let z:=edgeNormalization δ θ hδ x
  have hz:edgeForward δ θ hδ z=x:=LinearEquiv.apply_symm_apply _ _
  change shiftLinear δ⁻¹ (δ^2)⁻¹ θ z=x at hz
  have H:=tac_shift δ⁻¹ (δ^2)⁻¹ θ z
  have H':=coord_shift δ⁻¹ (δ^2)⁻¹ θ z
  rw [hz,div_inv_eq_mul] at H H'
  apply PiLp.ext
  intro i
  fin_cases i
  · change z 0=tac θ x/δ
    rw [H,mul_div_cancel_right₀ _ hδ.ne']
  · change z 1=coord θ x/δ^2
    rw [H',mul_div_cancel_right₀ _ (sq_pos_of_pos hδ).ne']

lemma edgeNormalization_jacobian (δ θ:ℝ) (hδ:0<δ):
    jacobian (edgeNormalization δ θ hδ)=δ*δ^2:=by
  unfold jacobian edgeNormalization
  rw [det_equiv_symm,inv_inv]
  change |LinearMap.det (shiftLinear δ⁻¹ (δ^2)⁻¹ θ)|=_
  rw [shiftLinear_det (inv_pos.mpr hδ) (inv_pos.mpr (sq_pos_of_pos hδ)),abs_neg,_root_.mul_inv_rev,inv_inv,inv_inv,abs_of_pos (by positivity)]
  ring

lemma edgeNormalization_adjoint (δ θ:ℝ) (hδ:0<δ) (x:Plane):
    LinearMap.adjoint (edgeNormalization δ θ hδ).symm.toLinearMap x=!₂[δ*tac θ x,δ^2*coord θ x]:=by
  let y:=LinearMap.adjoint (edgeNormalization δ θ hδ).symm.toLinearMap x
  let z:Plane:=!₂[δ*tac θ x,δ^2*coord θ x]
  have H:∀ v:Plane,inner ℝ v y=inner ℝ v z:=by
    intro v
    unfold y
    rw [LinearMap.adjoint_inner_right]
    change inner ℝ (edgeForward δ θ hδ v) x=_
    rw [edgeForward_apply]
    unfold z
    simp [PiLp.inner_apply,Fin.sum_univ_two,tangent,normal,tac,coord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have H' := H (y-z)
  have H'' : inner ℝ (y-z) (y-z)=0:=by rw [inner_sub_right,H',sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp H'')

end
end R210.Actual
