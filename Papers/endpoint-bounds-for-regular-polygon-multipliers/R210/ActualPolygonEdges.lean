import R210.ActualPolygonGeometry
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def vertex (N:ℕ) (α:ℝ) (j:ℤ):Plane:=normal (normalAngle N α j+Real.pi/(N:ℝ))

lemma coord_normal (a b:ℝ):coord a (normal b)=Real.cos (b-a):=by
  unfold coord normal
  simp [Real.cos_sub]

lemma vertex_mem_polygon {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ):vertex N α j∈polygon N α:=by
  intro k
  unfold vertex
  rw [coord_normal]
  let d:=j-k
  let r:=d%(N:ℤ)
  let q:=d/(N:ℤ)
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hnI:0<(N:ℤ):=by exact_mod_cast (by omega:0<N)
  have hr0:0≤r:=Int.emod_nonneg _ hnI.ne'
  have hrN:r<(N:ℤ):=Int.emod_lt_of_pos _ hnI
  have hdR:(d:ℝ)=(r:ℝ)+(N:ℝ)*(q:ℝ):=by
    exact_mod_cast (Int.emod_add_ediv d (N:ℤ)).symm
  have E:normalAngle N α j+Real.pi/(N:ℝ)-normalAngle N α k=
      (2*(r:ℝ)+1)*Real.pi/(N:ℝ)+(q:ℝ)*(2*Real.pi):=by
    unfold normalAngle angleStep
    have HD:(d:ℝ)=(j:ℝ)-(k:ℝ):=by exact_mod_cast rfl
    field_simp [hn.ne']
    linear_combination 2*Real.pi*(hdR-HD)
  rw [E,Real.cos_add_int_mul_two_pi]
  let v:ℝ:=(2*(r:ℝ)+1)*Real.pi/(N:ℝ)
  let a:=Real.pi/(N:ℝ)
  have hR0:0≤(r:ℝ):=by exact_mod_cast hr0
  have hRN:(r:ℝ)+1≤N:=by exact_mod_cast (by omega:r+1≤(N:ℤ))
  have ha:0<a:=div_pos Real.pi_pos hn
  have hv:a≤v:=by
    unfold a v
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith [mul_nonneg hR0 Real.pi_pos.le]
  have hv':v≤2*Real.pi-a:=by
    unfold a v
    apply (div_le_iff₀ hn).mpr
    have H:(2*Real.pi-Real.pi/(N:ℝ))*(N:ℝ)=(2*(N:ℝ)-1)*Real.pi:=by field_simp;ring
    rw [H];nlinarith [mul_nonneg (show 0≤(N:ℝ)-(r:ℝ)-1 by linarith) Real.pi_pos.le]
  have haπ:a≤Real.pi:=by unfold a;apply (div_le_iff₀ hn).mpr;nlinarith [show (1:ℝ)≤N by exact_mod_cast (by omega:1≤N)]
  change Real.cos v≤Real.cos a
  rcases le_total v Real.pi with h|h
  · exact Real.strictAntiOn_cos.antitoneOn ⟨ha.le,haπ⟩ ⟨ha.le.trans hv,h⟩ hv
  · have H:a≤2*Real.pi-v:=by linarith
    have H':2*Real.pi-v≤Real.pi:=by linarith
    have HC:=Real.strictAntiOn_cos.antitoneOn ⟨ha.le,haπ⟩ ⟨ha.le.trans H,H'⟩ H
    rwa [show 2*Real.pi-v=-v+2*Real.pi by ring,Real.cos_add_two_pi,Real.cos_neg] at HC

lemma vertex_previous (N:ℕ) (α:ℝ) (j:ℤ):
    vertex N α (j-1)=normal (normalAngle N α j-Real.pi/(N:ℝ)):=by
  unfold vertex normalAngle angleStep
  congr 1
  push_cast
  ring

lemma vertex_coord_current (N:ℕ) (α:ℝ) (j:ℤ):
    coord (normalAngle N α j) (vertex N α j)=apothem N:=by
  unfold vertex apothem
  rw [coord_normal]
  congr 1;ring

lemma vertex_coord_previous (N:ℕ) (α:ℝ) (j:ℤ):
    coord (normalAngle N α j) (vertex N α (j-1))=apothem N:=by
  rw [vertex_previous,coord_normal]
  unfold apothem
  rw [show normalAngle N α j-Real.pi/(N:ℝ)-normalAngle N α j= -(Real.pi/(N:ℝ)) by ring,Real.cos_neg]

def edgeLeft (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=vertex N α j 0
def edgeRight (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=vertex N α (j-1) 0

lemma edge_length (N:ℕ) (α:ℝ) (j:ℤ):
    edgeRight N α j-edgeLeft N α j=2*Real.sin (normalAngle N α j)*Real.sin (Real.pi/(N:ℝ)):=by
  unfold edgeRight edgeLeft
  rw [vertex_previous]
  unfold vertex normal
  simp [Real.cos_add,Real.cos_sub]
  ring

lemma edge_length_pos {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ) (h:0<Real.sin (normalAngle N α j)):
    edgeLeft N α j<edgeRight N α j:=by
  have ha:0<Real.pi/(N:ℝ):=by positivity
  have ha':Real.pi/(N:ℝ)<Real.pi:=by
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
    rw [div_lt_iff₀ hn]
    nlinarith [show (1:ℝ)<N by exact_mod_cast (by omega:1<N),Real.pi_pos]
  have H:=Real.sin_pos_of_pos_of_lt_pi ha ha'
  have E:=edge_length N α j
  nlinarith [mul_pos h H]

/-- Actual vertical section of the regular polygon between two neighboring
vertices on its upper boundary. The proof uses the actual convex hull
segment between the two vertices and a point in the inscribed disk. -/
theorem actual_edge_membership {N:ℕ} (hN:3≤N) (α:ℝ) (j:ℤ)
    (hθ:0<Real.sin (normalAngle N α j)) (ξ:Plane)
    (hx:ξ 0∈Icc (edgeLeft N α j) (edgeRight N α j))
    (hxA:|ξ 0|≤apothem N) (hy:0≤ξ 1):
    ξ∈polygon N α↔coord (normalAngle N α j) ξ≤apothem N:=by
  constructor
  · exact fun h=>h j
  · intro h
    let L:=edgeLeft N α j
    let R:=edgeRight N α j
    let lam:ℝ:=(ξ 0-L)/(R-L)
    have hLR:L<R:=edge_length_pos hN α j hθ
    have hlam0:0≤lam:=div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hLR).le
    have hlam1:lam≤1:=(div_le_one (sub_pos.mpr hLR)).mpr (by change ξ 0-L≤R-L;linarith [hx.2])
    let U:=((1-lam)•vertex N α j+lam•vertex N α (j-1):Plane)
    have hU:U∈polygon N α:=(polygon_convex N α) (vertex_mem_polygon hN α j) (vertex_mem_polygon hN α (j-1))
      (by linarith) hlam0 (by ring)
    have hUx:U 0=ξ 0:=by
      unfold U
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      change (1-lam)*L+lam*R=ξ 0
      unfold lam
      field_simp [(sub_pos.mpr hLR).ne']
      ring
    have hUc:coord (normalAngle N α j) U=apothem N:=by
      unfold U coord
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      have H:=vertex_coord_current N α j
      have H':=vertex_coord_previous N α j
      unfold coord at H H'
      linear_combination (1-lam)*H+lam*H'
    have hUy:ξ 1≤U 1:=by
      unfold coord at h hUc
      rw [hUx] at hUc
      exact le_of_mul_le_mul_right (by linarith : ξ 1*Real.sin (normalAngle N α j)≤U 1*Real.sin (normalAngle N α j)) hθ
    let B:Plane:=!₂[ξ 0,0]
    have hb:B∈polygon N α:=inner_disk_subset N α (by
      rw [mem_closedBall,dist_zero_right]
      have HB:‖B‖^2=(ξ 0)^2:=by rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [B,Real.norm_eq_abs,sq_abs]
      nlinarith [sq_abs (ξ 0),norm_nonneg B,abs_nonneg (ξ 0),apothem_pos hN])
    by_cases HU:U 1=0
    · have HE:ξ=B:=by apply PiLp.ext;intro k;fin_cases k <;> simp [B] <;> linarith
      rwa [HE]
    have hUpos:0<U 1:=lt_of_le_of_ne (hy.trans hUy) (Ne.symm HU)
    let t:ℝ:=ξ 1/U 1
    have ht0:0≤t:=div_nonneg hy hUpos.le
    have ht1:t≤1:=(div_le_one hUpos).mpr hUy
    have HE:ξ=(1-t)•B+t•U:=by
      apply PiLp.ext;intro k
      fin_cases k
      · simp [PiLp.add_apply,PiLp.smul_apply,B,hUx];ring
      · simp [PiLp.add_apply,PiLp.smul_apply,B,t];field_simp [HU]
    rw [HE]
    exact (polygon_convex N α) hb hU (by linarith) ht0 (by ring)

end
end R210.Actual
