import R210.ActualPolygonEdges
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def polygonVertices (N:ℕ) (α:ℝ):Set Plane:=Set.range (fun i:Fin N=>vertex N α (i.val:ℤ))

lemma vertex_periodic {N:ℕ} (hN:0<N) (α:ℝ) (j:ℤ):
    vertex N α j=vertex N α (j%(N:ℤ)):=by
  unfold vertex
  rw [normalAngle_mod hN α j]
  have H:normalAngle N α (j%(N:ℤ))+(j/(N:ℤ):ℤ)*(2*Real.pi)+Real.pi/(N:ℝ)=
      normalAngle N α (j%(N:ℤ))+Real.pi/(N:ℝ)+(j/(N:ℤ):ℤ)*(2*Real.pi):=by ring
  rw [H]
  unfold normal
  simp [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

lemma vertex_mem_vertices {N:ℕ} (hN:0<N) (α:ℝ) (j:ℤ):vertex N α j∈polygonVertices N α:=by
  let k:=j%(N:ℤ)
  have hn:0<(N:ℤ):=by exact_mod_cast hN
  have hk0:0≤k:=Int.emod_nonneg _ hn.ne'
  have hk:k<(N:ℤ):=Int.emod_lt_of_pos _ hn
  let i:Fin N:=⟨k.toNat,by exact_mod_cast (Int.toNat_lt (by omega)).mpr hk⟩
  refine ⟨i,?_⟩
  have he:(i.val:ℤ)=k:=Int.toNat_of_nonneg hk0
  change vertex N α (i.val:ℤ)=vertex N α j
  rw [he]
  exact (vertex_periodic hN α j).symm

lemma tac_eq_coord_quarter (θ:ℝ) (ξ:Plane):tac θ ξ=coord (θ+Real.pi/2) ξ:=by
  unfold tac coord
  rw [Real.sin_add,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

lemma tac_normal (a b:ℝ):tac a (normal b)=Real.sin (b-a):=by
  unfold tac normal
  simp [Real.sin_sub]
  ring

lemma coord_smul_actual (θ c:ℝ) (x:Plane):coord θ (c•x)=c*coord θ x:=by
  unfold coord;simp [PiLp.smul_apply,smul_eq_mul];ring

lemma tac_smul_actual (θ c:ℝ) (x:Plane):tac θ (c•x)=c*tac θ x:=by
  unfold tac;simp [PiLp.smul_apply,smul_eq_mul];ring

lemma vertex_tac_current (N:ℕ) (α:ℝ) (j:ℤ):
    tac (normalAngle N α j) (vertex N α j)=Real.sin (Real.pi/(N:ℝ)):=by
  unfold vertex
  rw [tac_normal]
  congr 1;ring

lemma vertex_tac_previous (N:ℕ) (α:ℝ) (j:ℤ):
    tac (normalAngle N α j) (vertex N α (j-1))= -Real.sin (Real.pi/(N:ℝ)):=by
  rw [vertex_previous,tac_normal,show normalAngle N α j-Real.pi/(N:ℝ)-normalAngle N α j= -(Real.pi/(N:ℝ)) by ring,Real.sin_neg]

lemma coord_tac_ext {θ:ℝ} {x y:Plane} (hc:coord θ x=coord θ y) (ht:tac θ x=tac θ y):x=y:=by
  have HC:coord θ (x-y)=0:=by unfold coord;unfold coord at hc;simp [PiLp.sub_apply];linarith
  have HT:tac θ (x-y)=0:=by unfold tac;unfold tac at ht;simp [PiLp.sub_apply];linarith
  have H:=coord_tac_sq θ (x-y)
  rw [HC,HT] at H
  have h:‖x-y‖=0:=by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h)

/-- Every nonzero ray meets the segment between the two actual adjacent
vertices nearest its direction. In particular no convex-hull equality
is presupposed. -/
theorem ray_vertex_segment {N:ℕ} (hN:3≤N) (α:ℝ) (x:Plane) (hx:x≠0):
    ∃ q:ℝ,0<q∧q•x∈convexHull ℝ (polygonVertices N α) ∧
      (x∈polygon N α→1≤q):=by
  let β:=Real.pi/(N:ℝ)
  let a:=apothem N
  let t:=(frequencyComplex x).arg
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0<N) α t
  let θ:=normalAngle N α j
  have hp:0<β:=by unfold β;positivity
  have hp':β<Real.pi/2:=by
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
    unfold β
    rw [div_lt_iff₀ hn]
    nlinarith [show (3:ℝ)≤N by exact_mod_cast hN,Real.pi_pos]
  have hnear:|θ-t|≤β:=by rwa [abs_sub_comm]
  have hcos:a≤Real.cos (θ-t):=by
    unfold a apothem
    have H:=Real.strictAntiOn_cos.antitoneOn (show |θ-t|∈Icc 0 Real.pi from ⟨abs_nonneg _,hnear.trans (by linarith [Real.pi_pos])⟩) (show β∈Icc 0 Real.pi from ⟨hp.le,by linarith [Real.pi_pos]⟩) hnear
    rwa [Real.cos_abs] at H
  have hsin:|Real.sin (θ-t)|≤Real.sin β:=by
    have H:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos,abs_nonneg (θ-t)]) hp'.le hnear
    have he:Real.sin |θ-t|=|Real.sin (θ-t)|:=by
      rcases le_total (θ-t) 0 with h|h
      · rw [abs_of_nonpos h,Real.sin_neg]
        have Hs:0≤Real.sin (-(θ-t)):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [←abs_of_nonpos h];linarith [hnear,hp',Real.pi_pos])
        rw [Real.sin_neg] at Hs
        rw [abs_of_nonpos (by linarith)]
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by rw [abs_of_nonneg h] at hnear;linarith [hnear,hp',Real.pi_pos]))]
    rwa [he] at H
  have hA:0<a:=apothem_pos hN
  have hC:0<coord θ x:=by
    rw [coord_cos,frequencyComplex_norm]
    exact mul_pos (norm_pos_iff.mpr hx) (hA.trans_le hcos)
  let q:=a/coord θ x
  have hq:0<q:=div_pos hA hC
  let w:=q•x
  have hWc:coord θ w=a:=by unfold w q;rw [coord_smul_actual,div_mul_cancel₀ _ hC.ne']
  have hWt:|tac θ w|≤Real.sin β:=by
    have H:tac θ x= -(‖x‖*Real.sin (θ-t)):=by
      rw [tac_eq_coord_quarter,coord_cos,frequencyComplex_norm,show θ+Real.pi/2-t=(θ-t)+Real.pi/2 by ring,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two]
      ring
    unfold w
    rw [tac_smul_actual,H,abs_mul,abs_of_pos hq,abs_neg,abs_mul,abs_of_nonneg (norm_nonneg _)]
    have HC:coord θ x=‖x‖*Real.cos (θ-t):=by rw [coord_cos,frequencyComplex_norm]
    unfold q
    rw [HC]
    have hNorm:0<‖x‖:=norm_pos_iff.mpr hx
    have hCos:0<Real.cos (θ-t):=hA.trans_le hcos
    have hQ:a/(‖x‖*Real.cos (θ-t))* (‖x‖*|Real.sin (θ-t)|)=
        (a/Real.cos (θ-t))*|Real.sin (θ-t)|:=by field_simp [hNorm.ne',hCos.ne'];ring
    rw [hQ]
    have hRatio:a/Real.cos (θ-t)≤1:=(div_le_one hCos).mpr hcos
    exact (mul_le_mul hRatio hsin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hs:0<Real.sin β:=Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  let u:=(tac θ w+Real.sin β)/(2*Real.sin β)
  have hu:0≤u:=div_nonneg (by linarith [(abs_le.mp hWt).1]) (by positivity)
  have hu1:u≤1:=(div_le_one (by positivity:0<2*Real.sin β)).mpr (by linarith [(abs_le.mp hWt).2])
  have HV:w=(1-u)•vertex N α (j-1)+u•vertex N α j:=by
    apply coord_tac_ext (θ:=θ)
    · rw [hWc]
      have H:=vertex_coord_previous N α j
      have H':=vertex_coord_current N α j
      unfold θ at *
      unfold coord at H H' ⊢
      simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination -(1-u)*H-u*H'
    · have H:=vertex_tac_previous N α j
      have H':=vertex_tac_current N α j
      have huE:u*(2*Real.sin β)=tac θ w+Real.sin β:=by unfold u;field_simp [hs.ne']
      unfold θ at *
      unfold tac at H H' huE ⊢
      simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination -huE-(1-u)*H-u*H'
  refine ⟨q,hq,?_,?_⟩
  · rw [show q•x=w from rfl,HV]
    exact (convex_convexHull ℝ (polygonVertices N α)) (subset_convexHull ℝ (polygonVertices N α) (vertex_mem_vertices (by omega) α (j-1)))
      (subset_convexHull ℝ (polygonVertices N α) (vertex_mem_vertices (by omega) α j)) (by linarith) hu (by ring)
  · intro h
    exact (le_div_iff₀ hC).mpr (by change 1*coord θ x≤a;rw [one_mul];exact h j)

/-- The halfspace representation used by the multiplier is exactly the
convex hull of N equally spaced points on the actual unit circle. -/
theorem polygon_eq_convexHull {N:ℕ} (hN:3≤N) (α:ℝ):
    polygon N α=convexHull ℝ (polygonVertices N α):=by
  have H0: (0:Plane)∈convexHull ℝ (polygonVertices N α):=by
    let x:Plane:=!₂[1,0]
    have hx:x≠0:=by intro H;have H':=congrArg (fun y:Plane=>y 0) H;simp [x] at H'
    obtain ⟨q,hq,hqm,_⟩:=ray_vertex_segment hN α x hx
    obtain ⟨r,hr,hrm,_⟩:=ray_vertex_segment hN α (-x) (neg_ne_zero.mpr hx)
    let u:=r/(q+r)
    let v:=q/(q+r)
    have hu:0≤u:=div_nonneg hr.le (by positivity)
    have hv:0≤v:=div_nonneg hq.le (by positivity)
    have huv:u+v=1:=by unfold u v;field_simp;ring
    have H:u•(q•x)+v•(r•(-x))=0:=by
      rw [smul_smul,smul_smul,smul_neg,←sub_eq_add_neg,←sub_smul]
      have he:u*q-v*r=0:=by unfold u v;ring
      rw [he,zero_smul]
    rw [←H]
    exact (convex_convexHull ℝ _) hqm hrm hu hv huv
  apply subset_antisymm
  · intro x hx
    by_cases h:x=0
    · rwa [h]
    obtain ⟨q,hq,hqm,hq1⟩:=ray_vertex_segment hN α x h
    have Hq:=hq1 hx
    have hu:0≤q⁻¹:=inv_nonneg.mpr hq.le
    have hu1:q⁻¹≤1:=inv_le_one_of_one_le₀ Hq
    have H:x=(1-q⁻¹)•(0:Plane)+q⁻¹•(q•x):=by
      rw [smul_zero,zero_add,smul_smul,inv_mul_cancel₀ hq.ne',one_smul]
    rw [H]
    exact (convex_convexHull ℝ _) H0 hqm (by linarith) hu (by ring)
  · apply convexHull_min
    · rintro x ⟨i,rfl⟩
      exact vertex_mem_polygon hN α _
    · exact polygon_convex N α

end
end R210.Actual
