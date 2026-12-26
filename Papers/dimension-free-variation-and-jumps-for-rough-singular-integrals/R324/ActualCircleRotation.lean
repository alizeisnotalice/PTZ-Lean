import R324.ActualPolarPlane
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

instance circleMeasurable:MeasurableSpace Circle:=borel _
instance circleBorel:BorelSpace Circle:=⟨rfl⟩
def circleProb:Measure Circle:=Measure.haarMeasure (⊤:PositiveCompacts Circle)
instance circleProb_probability:IsProbabilityMeasure circleProb:=by
  constructor
  rw [circleProb,←PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self
instance circleProb_leftInvariant:Measure.IsMulLeftInvariant circleProb:=by unfold circleProb;infer_instance
instance circleProb_rightInvariant:Measure.IsMulRightInvariant circleProb:=by
  constructor
  intro g
  have he:(fun x:Circle=>x*g)=(fun x=>g*x):=funext fun _=>mul_comm _ _
  rw [he,map_mul_left_eq_self]

def circleVec (n:ℕ)(z:Circle):Vec (n+2):=(z:ℂ).re • e0 n+(z:ℂ).im • e1 n
lemma circleVec_unit (z:Circle):circleVec n z⬝ᵥcircleVec n z=1:=by
  unfold circleVec
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,e0_unit,e1_unit,e01_orth,e10_orth,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  have h:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith
lemma circleVec_measurable:Measurable (circleVec n):=by
  apply Continuous.measurable
  unfold circleVec
  have hc:Continuous (fun z:Circle=>(z:ℂ)):=continuous_subtype_val
  exact (Complex.continuous_re.comp hc).smul continuous_const |>.add ((Complex.continuous_im.comp hc).smul continuous_const)

def rotationRow (n:ℕ)(z:Circle)(i:Fin (n+2)):Vec (n+2):=
  if i=0 then (z:ℂ).re • e0 n-(z:ℂ).im • e1 n
  else if i=1 then (z:ℂ).im • e0 n+(z:ℂ).re • e1 n
  else Pi.single i 1

def rotationMatrix (n:ℕ)(z:Circle):Matrix (Fin (n+2)) (Fin (n+2)) ℝ:=
  rotationRow n z

lemma circle_rows_orthonormal (z:Circle)(i j:Fin (n+2)):
    rotationRow n z i⬝ᵥrotationRow n z j=(if i=j then 1 else 0):=by
  have h:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  unfold rotationRow
  by_cases hi0:i=0 <;> by_cases hj0:j=0 <;> by_cases hi1:i=1 <;> by_cases hj1:j=1
  all_goals
    try subst i
    try subst j
    simp_all [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_single_one,single_dotProduct,e0,e1,
      Pi.single_apply]
  all_goals
    try split_ifs <;> simp_all
  all_goals try simp [eq_comm]
  all_goals nlinarith

def circleRotation (n:ℕ)(z:Circle):O (n+2):=
  ⟨rotationMatrix n z,(Matrix.mem_orthogonalGroup_iff (Fin (n+2)) ℝ).mpr (by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k,rotationRow n z i k*star (rotationRow n z j k))=_
    simp only [star_trivial]
    exact circle_rows_orthonormal z i j)⟩

lemma circleRotation_mulVec (z w:Circle):
    (circleRotation n z).val *ᵥ circleVec n w=circleVec n (z*w):=by
  funext i
  change rotationRow n z i⬝ᵥcircleVec n w=circleVec n (z*w) i
  unfold rotationRow circleVec
  by_cases h0:i=0
  · subst i
    simp [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,sub_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      e0,e1,dotProduct_single_one,single_dotProduct,Complex.mul_re]
    ring
  · by_cases h1:i=1
    · subst i
      simp [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        e0,e1,dotProduct_single_one,single_dotProduct,Complex.mul_im]
      ring
    · simp [h0,h1,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        e0,e1,dotProduct_single_one,single_dotProduct,Pi.single_apply]
lemma circleVec_one (n:ℕ):circleVec n 1=e0 n:=by simp [circleVec]
lemma circleRotation_e0 (z:Circle):(circleRotation n z).val *ᵥ e0 n=circleVec n z:=by
  rw [←circleVec_one n,circleRotation_mulVec,mul_one]

end
end R324
