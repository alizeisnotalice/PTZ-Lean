import R210.ActualSmoothPatchUpper
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2000000

def quarterLinear:Plane→ₗ[ℝ]Plane:=Matrix.toEuclideanLin !![0,-1;1,0]
lemma quarterLinear_apply (x:Plane):quarterLinear x=!₂[-x 1,x 0]:=by
  apply PiLp.ext;intro i;fin_cases i <;> simp [quarterLinear,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def quarterEquiv:Plane≃ₗ[ℝ]Plane:=LinearEquiv.ofBijective quarterLinear (by
  constructor
  · intro x y H
    rw [quarterLinear_apply,quarterLinear_apply] at H
    apply PiLp.ext;intro i;fin_cases i
    · simpa using congrArg (fun z:Plane=>z 1) H
    · simpa using congrArg (fun z:Plane=>z 0) H
  · intro y
    refine ⟨!₂[y 1,-y 0],?_⟩
    rw [quarterLinear_apply]
    apply PiLp.ext;intro i;fin_cases i <;> simp)

def quarterRotate:Plane≃ₗᵢ[ℝ]Plane:=
  { toLinearEquiv:=quarterEquiv
    norm_map':=fun x=>by
      change ‖quarterLinear x‖=‖x‖
      have H:‖quarterLinear x‖^2=‖x‖^2:=by
        rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two,quarterLinear_apply]
        simp [Real.norm_eq_abs,sq_abs,add_comm]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp H).elim id (fun h=>by linarith [norm_nonneg x,norm_nonneg (quarterLinear x)]) }

lemma quarterRotate_apply (x:Plane):quarterRotate x=!₂[-x 1,x 0]:=quarterLinear_apply x

def rotateIndex (k:Fin 4):Plane≃ₗᵢ[ℝ]Plane:=
  if k=0 then LinearIsometryEquiv.refl ℝ Plane
  else if k=1 then quarterRotate
  else if k=2 then quarterRotate.trans quarterRotate
  else (quarterRotate.trans quarterRotate).trans quarterRotate

lemma rotateIndex_second_0 (x:Plane):rotateIndex 0 x 1=x 1:=by simp [rotateIndex]
lemma rotateIndex_second_1 (x:Plane):rotateIndex 1 x 1=x 0:=by simp [rotateIndex,quarterRotate_apply]
lemma rotateIndex_second_2 (x:Plane):rotateIndex 2 x 1= -x 1:=by simp [rotateIndex,quarterRotate_apply]
lemma rotateIndex_second_3 (x:Plane):rotateIndex 3 x 1= -x 0:=by simp [rotateIndex,quarterRotate_apply]

def Spectrum.rotate (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane):Spectrum:=⟨s.fn ∘ A,s.meas.comp A.continuous.measurable,
    (A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).mpr s.int,by obtain ⟨B,hB⟩:=s.bound;exact ⟨B,fun ξ=>hB _⟩⟩
lemma Spectrum.rotate_inverse (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane) (x:Plane):
    (s.rotate A).inverse x=s.inverse (A x):=Real.fourierIntegralInv_comp_linearIsometry A s.fn x

lemma Spectrum.rotate_fourth (s:Spectrum) (A:Plane≃ₗᵢ[ℝ]Plane):
    (∫ x,‖(s.rotate A).inverse x‖^4)=∫ x,‖s.inverse x‖^4:=by
  simp_rw [Spectrum.rotate_inverse]
  exact A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun x:Plane=>‖s.inverse x‖^4)

lemma radialDeficit_rotate (A:Plane≃ₗᵢ[ℝ]Plane) (x:Plane):radialDeficit (A x)=radialDeficit x:=by simp [radialDeficit_norm]

lemma band_rotates (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (A:Plane≃ₗᵢ[ℝ]Plane) (j:ℕ) (x:Plane):
    (bandSpectrum (s.rotate A) (Q ∘ A) (hQ.comp A.continuous) (fun ξ=>hQb (A ξ)) j).inverse x=
      (bandSpectrum s Q hQ hQb j).inverse (A x):=by
  rw [←Spectrum.rotate_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change ↑(bandFn j ξ*Q (A ξ))*s (A ξ)=↑(bandFn j (A ξ)*Q (A ξ))*s (A ξ)
  simp [bandFn,radialDeficit_rotate]

end
end R210.Actual
