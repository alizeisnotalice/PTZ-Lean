import R506.Physical
import R506.GridParameters
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {k d : ℕ}
local notation "V" => Phase d
local notation "C" => Coordinates (k+1)

def coordsIso (h : k+1 = d+d) : C ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Fintype.equivOfCardEq (by simpa using h : Fintype.card (Fin (k+1)) = Fintype.card (Fin d ⊕ Fin d)))

def pole (k:ℕ) : Coordinates (k+1) := EuclideanSpace.single 0 1
def tanDir (j:Fin k) : C := EuclideanSpace.single j.succ 1
theorem pole_norm : ‖pole k‖=1 := by simp [pole,EuclideanSpace.norm_single]
theorem tan_norm (j:Fin k) : ‖tanDir j‖=1 := by simp [tanDir,EuclideanSpace.norm_single]
theorem pole_tan (j:Fin k) : ⟪pole k,tanDir j⟫_ℝ=0 := by
  simp [pole,tanDir,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply, (Fin.succ_ne_zero j).symm]

theorem physical_frame (L : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:0<R) {m:V} (hm:‖m‖=R) :
    ∃ A : C ≃ₗᵢ[ℝ] V, R • A (pole k) = m ∧ R • A (tanDir j) = J m := by
  let u := R⁻¹ • m
  let v := R⁻¹ • J m
  have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hm,hR.ne']
  have hv : ‖v‖=1 := by simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos hR,J_norm,hm,hR.ne']
  have huv : ⟪u,v⟫_ℝ=0 := by rw [show u = R⁻¹ • m from rfl, show v = R⁻¹ • J m from rfl,real_inner_smul_left,real_inner_smul_right,J_orthogonal,mul_zero,mul_zero]
  obtain ⟨B,hB,hC⟩ := align_two (L (pole k)) (L (tanDir j)) u v
    (by rw [L.norm_map,pole_norm,hu]) (by rw [L.norm_map,tan_norm,hv])
    (by rw [L.inner_map_map,pole_tan]) huv
  refine ⟨L.trans B,?_,?_⟩
  · change R • B (L (pole k))=m; rw [hB]; simp [u,smul_smul,hR.ne']
  · change R • B (L (tanDir j))=J m; rw [hC]; simp [v,smul_smul,hR.ne']

def gridOff (j:Fin k) (i:Fin k) : ℝ := if i=j then 1/2 else 0
theorem gridOff_bounds (j i:Fin k) : 0 ≤ gridOff j i ∧ gridOff j i ≤ 1 := by
  unfold gridOff; split <;> norm_num

def localPoint (A : C ≃ₗᵢ[ℝ] V) (j:Fin k) (R:ℝ) (a:GIndex k R) : V :=
  A (sphereChart R (grid (1/(2*R)) (gridOff j) a))

theorem localPoint_norm (A : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:1≤R) (a:GIndex k R) :
    ‖localPoint A j R a‖=R := by
  have hh := grid_local_norm (by linarith : 0<R) (gridOff j) (gridOff_bounds j) a
  rw [localPoint,A.norm_map,chart_on_sphere _ (by linarith)]

theorem localPoint_near (A : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:1≤R) {m:V}
    (hA:R • A (pole k)=m) (a:GIndex k R) : ‖localPoint A j R a-m‖≤1/100 := by
  have hh := grid_local_norm (by linarith : 0<R) (gridOff j) (gridOff_bounds j) a
  rw [← hA,localPoint,← A.map_smul,← A.map_sub,A.norm_map]
  have tt := chart_near_pole R (grid (1/(2*R)) (gridOff j) a) (by linarith)
  exact tt.trans (by linarith)

theorem localPoint_phase (A : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:0<R) {m:V}
    (hA:R • A (tanDir j)=J m) (a:GIndex k R) :
    ⟪(2:ℝ) • J m, localPoint A j R a⟫_ℝ = (a j:ℕ)+1/2 := by
  rw [← hA,smul_smul,real_inner_smul_left,localPoint,A.inner_map_map,tanDir,
    EuclideanSpace.inner_single_left,chart_succ,grid_apply]
  simp [gridOff]; field_simp; ring

theorem localPoint_sep (A : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:0<R)
    {a b:GIndex k R} (hab:a≠b) : 1/(2*R) ≤ ‖localPoint A j R a-localPoint A j R b‖ := by
  rw [localPoint,localPoint,← A.map_sub,A.norm_map]
  exact grid_on_sphere_sep (by positivity) _ hab _
end PTZ.R506
