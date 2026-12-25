import R263.ActualShell
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def basisRotation {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)) : Space d≃ᵐ Space d :=
  ((EuclideanSpace.measurableEquiv (Fin d)).symm.trans B.measurableEquiv).trans
    (EuclideanSpace.measurableEquiv (Fin d))

lemma basisRotation_preserves {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)):
    MeasurePreserving (basisRotation B) volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv _).comp
    (B.measurePreserving_measurableEquiv.comp (EuclideanSpace.volume_preserving_measurableEquiv _).symm)

lemma basisRotation_radius {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)) (z:Space d):
    radius (basisRotation B z)=radius z := by
  unfold basisRotation
  simp only [MeasurableEquiv.trans_apply]
  rw [radius_eq_euclidean]
  rw [show B.measurableEquiv ((EuclideanSpace.measurableEquiv (Fin d)).symm z)=
    B.repr ((EuclideanSpace.measurableEquiv (Fin d)).symm z) by rfl,B.repr.norm_map]
  rw [← radius_eq_euclidean,MeasurableEquiv.apply_symm_apply]

lemma basisRotation_sub {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)) (x y:Space d):
    basisRotation B (x-y)=basisRotation B x-basisRotation B y := by
  unfold basisRotation
  simp only [MeasurableEquiv.trans_apply]
  change (EuclideanSpace.measurableEquiv (Fin d)) (B.repr ((EuclideanSpace.measurableEquiv (Fin d)).symm (x-y)))=_
  have h:(EuclideanSpace.measurableEquiv (Fin d)).symm (x-y)=
    (EuclideanSpace.measurableEquiv (Fin d)).symm x-(EuclideanSpace.measurableEquiv (Fin d)).symm y:=rfl
  rw [h,map_sub]
  rfl
lemma basisRotation_smul {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)) (r:ℝ) (x:Space d):
    basisRotation B (r • x)=r • basisRotation B x := by
  unfold basisRotation
  simp only [MeasurableEquiv.trans_apply]
  change (EuclideanSpace.measurableEquiv (Fin d)) (B.repr ((EuclideanSpace.measurableEquiv (Fin d)).symm (r • x)))=_
  have h:(EuclideanSpace.measurableEquiv (Fin d)).symm (r • x)=
      r • (EuclideanSpace.measurableEquiv (Fin d)).symm x:=rfl
  rw [h,map_smul]
  rfl

lemma basisRotation_poisson {d:ℕ} (B:OrthonormalBasis (Fin d) ℝ (ESpace d)) (t:ℝ)
    (y:Space d) {g:ℝ→ℝ≥0∞} (hg:Measurable g) :
    poissonPos t (fun z=>g (radius z)) (basisRotation B y)=poissonPos t (fun z=>g (radius z)) y := by
  unfold poissonPos
  rw [(basisRotation_preserves B).lintegral_map_equiv
    (fun z:Space d=>poissonDensity t (basisRotation B y) z*g (radius z))]
  apply lintegral_congr
  intro z
  rw [basisRotation_radius]
  have he:R245.radiusSq (basisRotation B y-basisRotation B z)=R245.radiusSq (y-z) := by
    rw [← basisRotation_sub,← radius_sq, basisRotation_radius, radius_sq]
  unfold poissonDensity poissonKernel
  rw [he]

lemma exists_radial_rotation {n:ℕ} (x:Space (n+1)) (hr:0<radius x):
    ∃ B:OrthonormalBasis (Fin (n+1)) ℝ (ESpace (n+1)),basisRotation B x=axis (radius x) := by
  let e:=EuclideanSpace.measurableEquiv (Fin (n+1))
  let v:ESpace (n+1):=(radius x)⁻¹ • e.symm x
  have hrE:‖e.symm x‖=radius x:=by rw [← radius_eq_euclidean,e.apply_symm_apply]
  have hv:‖v‖=1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hrE,inv_mul_cancel₀ hr.ne']
  let I:Set (Fin (n+1)):={0}
  let z:Fin (n+1)→ESpace (n+1):=fun _=>v
  have hvorth:Orthonormal ℝ (I.restrict z) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi:i.1=0:=i.2
    have hj:j.1=0:=j.2
    have heq:i=j:=Subtype.ext (hi.trans hj.symm)
    simp only [heq,if_pos rfl]
    change inner ℝ v v=1
    rw [real_inner_self_eq_norm_sq,hv]
    norm_num
  obtain ⟨B,hB⟩:=hvorth.exists_orthonormalBasis_extension_of_card_eq (by simp [finrank_euclideanSpace])
  have hB0:B 0=v:=hB 0 (by simp [I])
  have hx:e.symm x=radius x • B 0 := by
    rw [hB0]
    dsimp[v]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  refine ⟨B,?_⟩
  unfold basisRotation
  simp only [MeasurableEquiv.trans_apply]
  change e (B.repr (e.symm x))=_
  rw [hx,map_smul,B.repr_self]
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (radius x • EuclideanSpace.single 0 (1:ℝ)) (0:Fin (n+1))=radius x
    simp
  · change (radius x • EuclideanSpace.single 0 (1:ℝ)) j.succ=0
    simp
end
end R263
