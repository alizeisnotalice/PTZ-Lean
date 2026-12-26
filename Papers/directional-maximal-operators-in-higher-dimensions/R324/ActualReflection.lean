import R324.ActualOrthogonalHaar
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
abbrev Vec (d:ℕ):Type:=Fin d→ℝ

lemma matrix_eq_of_mulVec_eq {d:ℕ}{M N:Matrix (Fin d) (Fin d) ℝ}
    (h:∀ v:Vec d,M *ᵥ v=N *ᵥ v):M=N:=by
  ext i j
  have H:=congrFun (h (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using H

def reflectMatrix {d:ℕ}(a:Vec d):Matrix (Fin d) (Fin d) ℝ:=
  fun i j=>(1:Matrix (Fin d) (Fin d) ℝ) i j-(2/(a ⬝ᵥ a))*a i*a j

lemma reflectMatrix_symmetric {d:ℕ}(a:Vec d):(reflectMatrix a)ᵀ=reflectMatrix a:=by
  ext i j
  unfold reflectMatrix
  rw [transpose_apply]
  congr 1
  · simp [Matrix.one_apply,eq_comm]
  · ring

lemma reflectMatrix_mulVec {d:ℕ}(a v:Vec d):
    reflectMatrix a *ᵥ v=v-(2/(a ⬝ᵥ a)*(a ⬝ᵥ v)) • a:=by
  funext i
  unfold reflectMatrix
  rw [Matrix.mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
  simp only [sub_mul,Finset.sum_sub_distrib]
  have h1:(∑ j:Fin d,(1:Matrix (Fin d) (Fin d) ℝ) i j*v j)=v i:=by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  simp only [dotProduct]
  rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma reflectMatrix_involutive {d:ℕ}(a:Vec d)(ha:a≠0):
    reflectMatrix a*reflectMatrix a=1:=by
  have hd:(a ⬝ᵥ a)≠0:=fun h=>ha (dotProduct_self_eq_zero.mp h)
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [←mulVec_mulVec,reflectMatrix_mulVec,reflectMatrix_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul]
  have hE:2/(a⬝ᵥa)*((a⬝ᵥv)-(2/(a⬝ᵥa)*(a⬝ᵥv)) • (a⬝ᵥa))= -(2/(a⬝ᵥa)*(a⬝ᵥv)):=by
    rw [smul_eq_mul]
    field_simp [hd]
    ring
  rw [hE,neg_smul,sub_neg_eq_add,sub_add_cancel]

def reflection {d:ℕ}(a:Vec d)(ha:a≠0):O d:=
  ⟨reflectMatrix a,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by
    have hS:star (reflectMatrix a)=(reflectMatrix a)ᵀ:=by ext i j;simp [Matrix.star_apply]
    rw [hS,reflectMatrix_symmetric]
    exact reflectMatrix_involutive a ha)⟩

lemma dot_reflection_fixed {d:ℕ}(a v:Vec d)(ha:a≠0)(hv:a⬝ᵥv=0):
    (reflection a ha).val *ᵥ v=v:=by
  change reflectMatrix a *ᵥ v=v
  rw [reflectMatrix_mulVec,hv,mul_zero,zero_smul,sub_zero]

lemma reflection_maps_unit {d:ℕ}{v w:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1)(he:v≠w):
    (reflection (v-w) (sub_ne_zero.mpr he)).val *ᵥ v=w:=by
  change reflectMatrix (v-w) *ᵥ v=w
  rw [reflectMatrix_mulVec]
  have hDen:(v-w)⬝ᵥ(v-w)≠0:=fun h=>he (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h))
  have hE:2/((v-w)⬝ᵥ(v-w))*((v-w)⬝ᵥv)=1:=by
    apply (div_mul_eq_mul_div ..).trans
    apply (div_eq_iff hDen).mpr
    rw [sub_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hw,dotProduct_comm w v]
    ring
  rw [hE,one_smul,sub_sub_cancel]

lemma ortho_transitive_unit {d:ℕ}{v w:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1):
    ∃ Q:O d,Q.val *ᵥ v=w:=by
  by_cases he:v=w
  · exact ⟨1,by simpa using he⟩
  · exact ⟨reflection (v-w) (sub_ne_zero.mpr he),reflection_maps_unit hv hw he⟩

lemma ortho_transitive_perp_unit {d:ℕ}{v w e:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1)
    (hve:v⬝ᵥe=0)(hwe:w⬝ᵥe=0):
    ∃ Q:O d,Q.val *ᵥ v=w∧Q.val *ᵥ e=e:=by
  by_cases he:v=w
  · exact ⟨1,by simpa using he,by simp⟩
  · have hA:(v-w)⬝ᵥe=0:=by rw [sub_dotProduct,hve,hwe,sub_self]
    exact ⟨reflection (v-w) (sub_ne_zero.mpr he),reflection_maps_unit hv hw he,dot_reflection_fixed _ _ _ hA⟩

lemma ortho_preserves_dot {d:ℕ}(Q:O d)(v w:Vec d):
    (Q.val *ᵥ v)⬝ᵥ(Q.val *ᵥ w)=v⬝ᵥw:=by
  have hS:star Q.val=Q.valᵀ:=by ext i j;simp [Matrix.star_apply]
  have h:Q.valᵀ*Q.val=1:=by simpa only [hS] using Q.prop.1
  rw [dotProduct_mulVec,←mulVec_transpose, mulVec_mulVec,h,one_mulVec,dotProduct_comm]
end
end R324
