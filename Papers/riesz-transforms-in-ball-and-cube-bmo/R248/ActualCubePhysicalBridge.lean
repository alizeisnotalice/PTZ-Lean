import R248.ActualLargeHeat
import R248.ActualCubeSmallTail
import R248.ActualExteriorKernel

/-! Connect the true normalized product heat inequalities to the actual
Euclidean Riesz kernels. The time-truncated physical convolution equals
the actual finite time integral, with Fubini justified by the previously
verified integrable finite-window envelope. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def heatCoordEquiv (d:ℕ):Space d≃ᵐ R245.HeatSpace d:=EuclideanSpace.measurableEquiv (Fin d)

theorem heatCoord_preserving (d:ℕ):MeasurePreserving (heatCoordEquiv d) volume volume:=
  EuclideanSpace.volume_preserving_measurableEquiv (Fin d)

theorem gradHeat_translate_eq {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d) (x y:Space d):
    gradHeatReal t i (x-y)=R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y):=by
  rw [gradHeatReal_eq_product t ht i]
  unfold R245.heatDK
  have he:heatCoordEquiv d (x-y)=heatCoordEquiv d x-heatCoordEquiv d y:=rfl
  rw [show EuclideanSpace.measurableEquiv (Fin d) (x-y)=heatCoordEquiv d x-heatCoordEquiv d y from he]
  have hK:R245.heatKernel d t (heatCoordEquiv d x-heatCoordEquiv d y) 0=
      R245.heatKernel d t (heatCoordEquiv d x) (heatCoordEquiv d y):=by
    unfold R245.heatKernel R245.heat1
    apply Finset.prod_congr rfl
    intro j _
    simp only [Pi.sub_apply,Pi.zero_apply]
    congr 2 <;> ring
  rw [hK]
  congr 1
  change (0-(heatCoordEquiv d x i-heatCoordEquiv d y i))/(2*t)=_
  ring

def euclideanCubeInput {d:ℕ} (q:R245.HeatSpace d→ℝ) (x:Space d):ℂ:=(cubeInput q (heatCoordEquiv d x):ℂ)

theorem euclideanCubeInput_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (euclideanCubeInput q):=Complex.measurable_ofReal.comp ((cubeInput_measurable hq).comp (heatCoordEquiv d).measurable)

theorem euclideanCubeInput_integrable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    Integrable (euclideanCubeInput q):=
  ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
    (cubeInput_integrable hq hM hb).ofReal

theorem timeKernel_cube_pair {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d) (q:R245.HeatSpace d→ℝ) (x:Space d):
    ∫ y,timeKernel i t (x-y)*euclideanCubeInput q y=
      (timeWeight t*R245.heatR_DK t (cubeInput q) i (heatCoordEquiv d x):ℝ):=by
  have he:∀ y:Space d,timeKernel i t (x-y)*euclideanCubeInput q y=
      ((timeWeight t*(R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y)*cubeInput q (heatCoordEquiv d y))):ℝ):=by
    intro y
    unfold timeKernel gradHeatComplex euclideanCubeInput
    rw [gradHeat_translate_eq ht]
    push_cast
    ring
  simp_rw [he]
  rw [integral_complex_ofReal,integral_const_mul]
  have H: (∫ y:Space d,R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y)*cubeInput q (heatCoordEquiv d y))=
      ∫ y:R245.HeatSpace d,R245.heatDK t i (heatCoordEquiv d x) y*cubeInput q y:=
    (heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding (fun y=>R245.heatDK t i (heatCoordEquiv d x) y*cubeInput q y)
  rw [H]
  rfl

theorem truncatedKernel_convolution_time {d:ℕ} (i:Fin d) {a b:ℝ} (ha:0<a)
    {f:Space d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:Space d):
    convolution (truncatedKernel i a b) f x=
      ∫ t in Icc a b,∫ y,timeKernel i t (x-y)*f y:=by
  let μ:Measure ℝ:=volume.restrict (Icc a b)
  let B:=fun t:ℝ=>‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t))
  have hK:Measurable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)):=
    (timeKernel_measurable i).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hI:Integrable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)*f p.2) (μ.prod volume):=by
    apply ((kernelSupEnvelope_integrable (d:=d) (b:=b) ha).mul_prod hf.norm).mono'
      (hK.mul (hfm.comp measurable_snd)).aestronglyMeasurable
    have hT:∀ᵐ p:ℝ×Space d ∂μ.prod volume,p.1∈Icc a b:=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>Eventually.of_forall fun _=>ht))
    filter_upwards [hT] with p hp
    change ‖timeKernel i p.1 (x-p.2)*f p.2‖≤B p.1*‖f p.2‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ht:0<p.1:=ha.trans_le hp.1
    unfold timeKernel B
    rw [norm_mul,Complex.norm_real]
    apply mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound i ht (x-p.2)) (norm_nonneg _)
  rw [convolution_commute_source]
  unfold truncatedKernel
  simp_rw [←integral_mul_const]
  exact (integral_integral_swap hI).symm

theorem timeWeight_abs {t:ℝ} (ht:0<t):|timeWeight t|=(Real.sqrt Real.pi)⁻¹*(Real.sqrt t)⁻¹:=by
  unfold timeWeight
  rw [show -(1:ℝ)/2= -(1/2) by ring,Real.rpow_neg ht.le,←Real.sqrt_eq_rpow,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem truncatedCubeDivergence_time {d:ℕ} {a b:ℝ} (ha:0<a)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M) (x:Space d):
    ∑ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x=
      ((∫ t in Icc a b,timeWeight t*cubeDivergence t q (heatCoordEquiv d x)):ℝ):=by
  let μ:Measure ℝ:=volume.restrict (Icc a b)
  have hI (i:Fin d):Integrable (fun t=>∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y) μ:=by
    have hF:=euclideanCubeInput_integrable (hq i) hM (hb i)
    have hK:Measurable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)):=
      (timeKernel_measurable i).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    have hP:Integrable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)*euclideanCubeInput (q i) p.2) (μ.prod volume):=by
      apply ((kernelSupEnvelope_integrable (d:=d) (b:=b) ha).mul_prod hF.norm).mono'
        (hK.mul ((euclideanCubeInput_measurable (hq i)).comp measurable_snd)).aestronglyMeasurable
      have hT:∀ᵐ p:ℝ×Space d ∂μ.prod volume,p.1∈Icc a b:=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>Eventually.of_forall fun _=>ht))
      filter_upwards [hT] with p hp
      change ‖timeKernel i p.1 (x-p.2)*euclideanCubeInput (q i) p.2‖≤_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold timeKernel
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound i (ha.trans_le hp.1) (x-p.2)) (norm_nonneg _)
    exact hP.integral_prod_left
  have he:∀ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x=
      ∫ t in Icc a b,∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y:=
    fun i=>truncatedKernel_convolution_time i ha (euclideanCubeInput_integrable (hq i) hM (hb i))
      (euclideanCubeInput_measurable (hq i)) x
  simp_rw [he]
  rw [←integral_finset_sum _ (fun i _=>hI i),←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hT:∀ i:Fin d,(∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y)=
      ((timeWeight t*R245.heatR_DK t (cubeInput (q i)) i (heatCoordEquiv d x):ℝ):ℂ):=
    fun i=>timeKernel_cube_pair (ha.trans_le ht.1) i (q i) x
  simp_rw [hT,←Complex.ofReal_sum,←Finset.mul_sum,cubeDivergence]

end
end R248.Actual
