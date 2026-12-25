import R136.BVJumpGraphs
import R136.BVStepDensityFull
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma graphChart_image_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)):
    graphChart B i f '' (planeProjection B i '' A)=A:=by
  ext x
  constructor
  · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩:=hA hy
    rwa [graphChart_projection]
  · intro hx
    obtain ⟨z,rfl⟩:=hA hx
    exact ⟨z,⟨graphChart B i f z,hx,graphChart_projection B i f z⟩,rfl⟩

lemma graphProjection_image_measurable {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A):
    MeasurableSet (planeProjection B i '' A):=by
  have H:planeProjection B i '' A=graphChart B i f ⁻¹' A:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,rfl⟩:=hA hx
      rwa [graphChart_projection]
    · intro hz;exact ⟨graphChart B i f z,hz,graphChart_projection B i f z⟩
  rw [H]
  exact hAm.preimage (graphChart_lipschitz B i hf).continuous.measurable

/-- Exact graph-measure comparison between normalized surface measure
and Euclidean transverse projection, with distortion only (1+K)^n. -/
theorem graph_surface_measure_compare {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)):
    volume (planeProjection B i '' A)≤surfaceMeasure n A ∧
      surfaceMeasure n A≤(↑(1+K):ℝ≥0∞)^n*volume (planeProjection B i '' A):=by
  have H:μH[(n:ℝ)] (planeProjection B i '' A)≤(1:ℝ≥0∞)^(n:ℝ)*μH[(n:ℝ)] A:=
    (planeProjection_lipschitz B i).hausdorffMeasure_image_le (by positivity) A
  have H':μH[(n:ℝ)] A≤(↑(1+K):ℝ≥0∞)^(n:ℝ)*μH[(n:ℝ)] (planeProjection B i '' A):=by
    rw [←graphChart_image_projection B i f hA]
    have HI:planeProjection B i '' (graphChart B i f '' (planeProjection B i '' A))=planeProjection B i '' A:=by
      rw [graphChart_image_projection B i f hA]
    rw [HI]
    exact (graphChart_lipschitz B i hf).hausdorffMeasure_image_le (by positivity) _
  have hN:surfaceFactor n*μH[(n:ℝ)] (planeProjection B i '' A)=volume (planeProjection B i '' A):=by
    have H:=congrArg (fun μ:Measure (BVSpace n)=>μ (planeProjection B i '' A)) (normalized_hausdorff_volume n)
    simpa only [Measure.smul_apply,smul_eq_mul] using H
  unfold surfaceMeasure
  rw [Measure.smul_apply,smul_eq_mul,←hN]
  simp only [ENNReal.one_rpow,one_mul] at H
  simp only [ENNReal.rpow_natCast] at H'
  refine ⟨mul_le_mul_left' H _,?_⟩
  exact (mul_le_mul_left' H' _).trans_eq (by ac_rfl)

lemma graph_surface_bounded_finite {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) {A:Set (BVSpace (n+1))}
    (hA:A⊆range (graphChart B i f)) {R:ℝ} (hR:A⊆closedBall 0 R):surfaceMeasure n A<⊤:=by
  have H:planeProjection B i '' A⊆closedBall 0 R:=by
    rintro z ⟨x,hx,rfl⟩
    have H:= (planeProjection_lipschitz B i).dist_le_mul x 0
    rw [_root_.map_zero,NNReal.coe_one,one_mul] at H
    exact H.trans (hR hx)
  exact (graph_surface_measure_compare B i hf hA).2.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ((measure_mono H).trans_lt measure_closedBall_lt_top))

lemma graph_surface_density_transfer {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    {S:Set (BVSpace n)} (hS:volume.restrict (planeProjection B i '' A) S=0):
    (surfaceMeasure n).restrict A (planeProjection B i ⁻¹' S)=0:=by
  rw [Measure.restrict_apply' hAm]
  have hSub:(planeProjection B i ⁻¹' S∩A)⊆range (graphChart B i f):=inter_subset_right.trans hA
  have H:= (graph_surface_measure_compare B i hf hSub).2
  have hEq:planeProjection B i '' (planeProjection B i ⁻¹' S∩A)=S∩(planeProjection B i '' A):=
    image_preimage_inter _ _ _
  have hM:=graphProjection_image_measurable B i hf hA hAm
  rw [Measure.restrict_apply' hM] at hS
  rw [hEq,hS,mul_zero] at H
  exact le_antisymm H (zero_le _)

theorem graph_surface_density_bounds {n:ℕ} [Nonempty (Fin n)]
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (x:BVSpace (n+1)) (hx:x∈A) {r:ℝ} (hr:0<r):
    volume ((planeProjection B i '' A)∩closedBall (planeProjection B i x) (r/(1+(K:ℝ))))≤
      (surfaceMeasure n).restrict A (closedBall x r) ∧
      (surfaceMeasure n).restrict A (closedBall x r)≤
        (↑(1+K):ℝ≥0∞)^n*volume ((planeProjection B i '' A)∩closedBall (planeProjection B i x) r):=by
  rw [Measure.restrict_apply' hAm]
  let T:=closedBall x r∩A
  let P:=planeProjection B i
  have hT:T⊆range (graphChart B i f):=inter_subset_right.trans hA
  have hSmall:(P '' A)∩closedBall (P x) (r/(1+(K:ℝ)))⊆P '' T:=by
    rintro z ⟨⟨y,hy,rfl⟩,hz⟩
    refine ⟨y,⟨?_,hy⟩,rfl⟩
    obtain ⟨w,rfl⟩:=hA hx
    obtain ⟨q,rfl⟩:=hA hy
    rw [graphChart_projection,graphChart_projection] at hz
    have H:dist q w≤r/(1+(K:ℝ)):=hz
    have HH:=(graphChart_lipschitz B i hf).dist_le_mul q w
    change dist (graphChart B i f q) (graphChart B i f w)≤r
    exact HH.trans (by simp only [NNReal.coe_add,NNReal.coe_one]; exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [show 1+(K:ℝ)≠0 by positivity]))
  have hBig:P '' T⊆(P '' A)∩closedBall (P x) r:=by
    rintro z ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.2,rfl⟩,?_⟩
    have H:=(planeProjection_lipschitz B i).dist_le_mul y x
    rw [NNReal.coe_one,one_mul] at H
    exact H.trans hy.1
  obtain ⟨h1,h2⟩:=graph_surface_measure_compare B i hf hT
  exact ⟨(measure_mono hSmall).trans h1,h2.trans (mul_le_mul_left' (measure_mono hBig) _)⟩

end
end R136
