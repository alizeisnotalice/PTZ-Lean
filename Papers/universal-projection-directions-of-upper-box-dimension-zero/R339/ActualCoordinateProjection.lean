import R339.ActualGrid
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def paramEntry {k m:ℕ}(θ:Param (k*m))(i:Fin k)(j:Fin m):ℝ:=θ (finProdFinEquiv (i,j))
def coordinateProjection {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):Param k:=
    fun i=>x (Fin.castAdd m i)+∑j:Fin m,paramEntry θ i j*x (Fin.natAdd k j)

def unitCube (d:ℕ):Set (Param d):={x|∀i,0≤x i∧x i≤1}
lemma unitCube_measurable (d:ℕ):MeasurableSet (unitCube d):=by
  have H:unitCube d=⋂i:Fin d,{x|0≤x i∧x i≤1}:=by ext x;simp [unitCube]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
     (measurableSet_le (continuous_apply i).measurable measurable_const)
lemma coordinateProjection_joint_continuous (k m:ℕ):
    Continuous (fun p:Param (k*m)×Param (k+m)=>coordinateProjection p.1 p.2):=by
  apply continuous_pi fun i=>?_
  unfold coordinateProjection paramEntry
  exact ((continuous_apply _).comp continuous_snd).add (continuous_finset_sum _ fun j _=>
    ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd))

lemma coordinateProjection_add {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    coordinateProjection θ (x+y)=coordinateProjection θ x+coordinateProjection θ y:=by
  ext i
  simp only [coordinateProjection,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
lemma coordinateProjection_smul {k m:ℕ}(θ:Param (k*m))(c:ℝ)(x:Param (k+m)):
    coordinateProjection θ (c•x)=c•coordinateProjection θ x:=by
  ext i
  simp only [coordinateProjection,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [show (∑j:Fin m,paramEntry θ i j*(c*x (Fin.natAdd k j)))=
    ∑j:Fin m,c*(paramEntry θ i j*x (Fin.natAdd k j)) by
      apply Finset.sum_congr rfl;intro j _;ring]
  rw [←Finset.mul_sum]
  ring

def coordinateProjectionLinear {k m:ℕ}(θ:Param (k*m)):Param (k+m)→ₗ[ℝ] Param k where
  toFun:=coordinateProjection θ
  map_add':=coordinateProjection_add θ
  map_smul':=coordinateProjection_smul θ
lemma coordinateProjection_lipschitz {k m:ℕ}(θ:Param (k*m)):∃K:ℝ≥0,LipschitzWith K (coordinateProjection θ):=
  ⟨‖(coordinateProjectionLinear θ).toContinuousLinearMap‖₊,
    (coordinateProjectionLinear θ).toContinuousLinearMap.lipschitz⟩
lemma coordinateProjection_unit_bound {k m:ℕ}{θ:Param (k*m)}{x:Param (k+m)}
    (hθ:θ∈unitCube (k*m))(hx:x∈unitCube (k+m))(i:Fin k):
    0≤coordinateProjection θ x i∧coordinateProjection θ x i≤(m:ℝ)+1:=by
  unfold coordinateProjection paramEntry
  constructor
  · exact add_nonneg (hx _).1 (Finset.sum_nonneg fun j _=>mul_nonneg (hθ _).1 (hx _).1)
  · have H: (∑j:Fin m,θ (finProdFinEquiv (i,j))*x (Fin.natAdd k j))≤∑j:Fin m,(1:ℝ):=
      Finset.sum_le_sum fun j _=>mul_le_one₀ (hθ _).2 (hx _).1 (hx _).2
    simp at H
    linarith [(hx (Fin.castAdd m i)).2]

lemma coordinateProjection_dist_input {k m:ℕ}{θ:Param (k*m)}(hθ:θ∈unitCube (k*m))
    (x y:Param (k+m)):dist (coordinateProjection θ x) (coordinateProjection θ y)≤((m:ℝ)+1)*dist x y:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,coordinateProjection,coordinateProjection,add_sub_add_comm,←Finset.sum_sub_distrib]
  have H:∀j:Fin m, |paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j)|≤dist x y:=by
    intro j
    rw [←mul_sub,abs_mul]
    have h0:0≤paramEntry θ i j:=hθ _ |>.1
    rw [abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (Fin.natAdd k j)) (hθ _).1).trans
      (mul_le_of_le_one_left dist_nonneg (hθ _).2)
  calc
    _≤|x (Fin.castAdd m i)-y (Fin.castAdd m i)|+|∑j:Fin m,(paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j))|:=abs_add_le _ _
    _≤dist x y+∑j:Fin m,|paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j)|:=
      add_le_add (dist_le_pi_dist x y _) (Finset.abs_sum_le_sum_abs _ _)
    _≤dist x y+∑j:Fin m,dist x y:=add_le_add_left (Finset.sum_le_sum fun j _=>H j) _
    _=_:=by simp;ring
lemma coordinateProjection_dist_parameter {k m:ℕ}{x:Param (k+m)}(hx:x∈unitCube (k+m))
    (θ φ:Param (k*m)):dist (coordinateProjection θ x) (coordinateProjection φ x)≤(m:ℝ)*dist θ φ:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,coordinateProjection,coordinateProjection,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  have H:∀j:Fin m, |paramEntry θ i j*x (Fin.natAdd k j)-paramEntry φ i j*x (Fin.natAdd k j)|≤dist θ φ:=by
    intro j
    rw [←sub_mul,abs_mul,abs_of_nonneg (hx _).1]
    exact (mul_le_mul_of_nonneg_right (dist_le_pi_dist θ φ (finProdFinEquiv (i,j))) (hx _).1).trans
      (mul_le_of_le_one_right dist_nonneg (hx _).2)
  calc
    _≤∑j:Fin m,|paramEntry θ i j*x (Fin.natAdd k j)-paramEntry φ i j*x (Fin.natAdd k j)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin m,dist θ φ:=Finset.sum_le_sum fun j _=>H j
    _=_:=by simp

end
end R339.Actual
