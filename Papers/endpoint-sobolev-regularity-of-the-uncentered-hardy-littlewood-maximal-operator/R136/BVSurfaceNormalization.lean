import R136.BVHalfspaceFluxVector
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Hausdorff measure normalized so that its restriction to an isometric
n-plane is exactly n-dimensional Euclidean Haar/Lebesgue measure.
Mathlib's primitive Hausdorff measure uses diam^n without normalization. -/
def surfaceFactor (n:ℕ):ℝ≥0∞:=unitVolume n/(μH[(n:ℝ)] (ball (0:BVSpace n) 1))

def surfaceMeasure (n:ℕ):Measure (BVSpace (n+1)):=surfaceFactor n • μH[(n:ℝ)]

lemma hausdorff_euclidean_haar (n:ℕ):IsAddHaarMeasure (μH[(n:ℝ)]:Measure (BVSpace n)):=by
  have H:=isAddHaarMeasure_hausdorffMeasure (E:=BVSpace n)
  simpa [finrank_euclideanSpace_fin] using H

lemma surfaceFactor_pos (n:ℕ):0<surfaceFactor n:=by
  letI:=hausdorff_euclidean_haar n
  unfold surfaceFactor
  exact ENNReal.div_pos (unitVolume_pos n).ne' measure_ball_lt_top.ne

lemma surfaceFactor_ne_top (n:ℕ):surfaceFactor n≠⊤:=by
  letI:=hausdorff_euclidean_haar n
  unfold surfaceFactor
  exact ENNReal.div_ne_top (unitVolume_ne_top n) (measure_ball_pos _ _ (by norm_num)).ne'

theorem normalized_hausdorff_volume (n:ℕ):
    surfaceFactor n • (μH[(n:ℝ)]:Measure (BVSpace n))=volume:=by
  let H:Measure (BVSpace n):=μH[(n:ℝ)]
  letI:=hausdorff_euclidean_haar n
  let C:ℝ≥0:=addHaarScalarFactor H volume
  have hH:H=C • volume:=isAddLeftInvariant_eq_smul H volume
  have hC:0<C:=by
    by_contra! h
    have h0:C=0:=le_antisymm h (zero_le _)
    rw [h0,zero_smul] at hH
    have H':H (ball 0 1)>0:=measure_ball_pos H _ (by norm_num)
    rw [hH] at H';simp at H'
  have hHV:H (ball 0 1)=(C:ℝ≥0∞)*unitVolume n:=by
    rw [hH]
    change ((C:ℝ≥0∞) • volume) (ball (0:BVSpace n) 1)=_
    rw [Measure.smul_apply,smul_eq_mul];rfl
  have hFactor:surfaceFactor n=(C:ℝ≥0∞)⁻¹:=by
    unfold surfaceFactor
    change unitVolume n/H (ball 0 1)=_
    rw [hHV]
    calc
      _ = (1*unitVolume n)/(↑C*unitVolume n):=by rw [one_mul]
      _ = _:=by rw [ENNReal.mul_div_mul_right _ _ (unitVolume_pos n).ne' (unitVolume_ne_top n),one_div]
  change surfaceFactor n • H=volume
  rw [hH,hFactor]
  change (↑C:ℝ≥0∞)⁻¹ • ((↑C:ℝ≥0∞) • volume)=volume
  rw [smul_smul,ENNReal.inv_mul_cancel (by exact_mod_cast hC.ne') ENNReal.coe_ne_top,one_smul]

lemma planeChart_repr {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:Fin n→ℝ):B.repr (lineChart B i (t,z))=(coordSplit i).symm (t,z):=by
  change B.repr (B.repr.symm ((coordSplit i).symm (t,z)))=_
  exact B.repr.apply_symm_apply _

def planeChart {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:BVSpace n):BVSpace (n+1):=
  lineChart B i (t,EuclideanSpace.measurableEquiv (Fin n) z)

lemma planeChart_dist_sq {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t t':ℝ) (z z':BVSpace n):
    dist (planeChart B i t z) (planeChart B i t' z')^2=(t-t')^2+dist z z'^2:=by
  rw [dist_eq_norm,dist_eq_norm,←B.repr.norm_map, _root_.map_sub,PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succAbove _ i]
  simp only [planeChart,planeChart_repr,PiLp.sub_apply,coordSplit_symm_apply_same,coordSplit_symm_apply_other,
    Real.norm_eq_abs,sq_abs]
  congr 1

lemma planeChart_isometry {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    Isometry (planeChart B i 0):=by
  apply Isometry.of_dist_eq
  intro x y
  have H:=planeChart_dist_sq B i 0 0 x y
  rw [_root_.sub_self,zero_pow (by norm_num:2≠0),zero_add] at H
  nlinarith [dist_nonneg (x:=planeChart B i 0 x) (y:=planeChart B i 0 y),dist_nonneg (x:=x) (y:=y)]

lemma planeChart_zero_zero {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    planeChart B i 0 0=0:=by
  apply B.repr.injective
  rw [_root_.map_zero]
  unfold planeChart
  rw [planeChart_repr]
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · rw [coordSplit_symm_apply_same];rfl
  · rw [coordSplit_symm_apply_other];rfl

lemma planeChart_norm {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (z:BVSpace n):‖planeChart B i 0 z‖=‖z‖:=by
  have H:dist (planeChart B i 0 z) (planeChart B i 0 0)=dist z 0:=(planeChart_isometry B i).dist_eq z 0
  rwa [planeChart_zero_zero,dist_zero_right,dist_zero_right] at H

theorem plane_surface_volume {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (S:Set (BVSpace n)):
    surfaceMeasure n (planeChart B i 0 '' S)=volume S:=by
  unfold surfaceMeasure
  rw [Measure.smul_apply,smul_eq_mul,(planeChart_isometry B i).hausdorffMeasure_image (Or.inl (by positivity:(0:ℝ)≤n))]
  have H:=congrArg (fun μ:Measure (BVSpace n)=>μ S) (normalized_hausdorff_volume n)
  simpa only [Measure.smul_apply,smul_eq_mul] using H

end
end R136
