import Caloric.ActualJWInfinityChartLaw
import Caloric.ActualRenewalTailScale
import Caloric.ActualAllPoleBackwardBlock

/-! Actual positive spatial dilation and affine translation of
true Wiener harmonic exit law, for arbitrary open domains, including
unbounded domains and paths that never exit. It is an exact spatial
projection of the already verified actual parabolic law.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real
set_option maxHeartbeats 1200000

theorem jw_harmonicMeasure_normalize {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (Spatial n)}(hD:IsOpen D)(x:Spatial n):
    Measure.map (fun y:Spatial n=>(√(d:ℝ))⁻¹•y) (harmonicMeasure D x)=
      harmonicMeasure ((fun y:Spatial n=>√(d:ℝ)•y) ⁻¹' D) ((√(d:ℝ))⁻¹•x):=by
  let N:=actualParabolicNormalize (n:=n) d
  let F:Spatial n→Spatial n:=fun y=>(√(d:ℝ))⁻¹•y
  let G:Spatial n→Spatial n:=fun y=>√(d:ℝ)•y
  let U:=G ⁻¹' D
  have hG:Continuous G:=by dsimp [G];fun_prop
  have hU:IsOpen U:=hD.preimage hG
  have hFC:Continuous F:=by dsimp [F];fun_prop
  have hF:Measurable F:=hFC.measurable
  have hN:Measurable N:=(actualParabolicNormalize_continuous d).measurable
  have hP:=actualPhysicalHitKernel_parabolic_scale hd (harmonicCylinder_open hD) (harmonicPole x)
  have hDom:actualParabolicNormalizedDomain d (harmonicCylinder D)=harmonicCylinder U:=rfl
  have hPole:N (harmonicPole x)=harmonicPole (F x):=by
    apply Prod.ext
    · rfl
    · simp [N,F,actualParabolicNormalize,harmonicPole,timeValue_make]
  change Measure.map N (actualPhysicalHitKernel (harmonicCylinder_open hD) (harmonicPole x))=
    actualPhysicalHitKernel (harmonicCylinder_open hU) (N (harmonicPole x)) at hP
  rw [hPole] at hP
  have hP':Measure.map N (actualPhysicalHitKernel (harmonicCylinder_open hD) (harmonicPole x))=
      actualPhysicalHitKernel (harmonicCylinder_open hU) (harmonicPole (F x)):=hP
  have hComp:F∘Prod.fst=Prod.fst∘N:=rfl
  calc
    _=Measure.map F (Measure.map Prod.fst
        (actualPhysicalHitKernel (harmonicCylinder_open hD) (harmonicPole x))) :=by
          rw [harmonicMeasure_eq_spatial_pushforward hD,
            actualPhysicalHitKernel_caloric (harmonicCylinder_open hD)]
    _=Measure.map Prod.fst (Measure.map N
        (actualPhysicalHitKernel (harmonicCylinder_open hD) (harmonicPole x))) :=by
          rw [Measure.map_map hF measurable_fst,hComp,←Measure.map_map measurable_fst hN]
    _=harmonicMeasure U (F x):=by
          rw [hP',actualPhysicalHitKernel_caloric (harmonicCylinder_open hU),
            harmonicMeasure_eq_spatial_pushforward hU]

theorem jw_harmonicMeasure_affine_positive {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(a x:Spatial n){r:ℝ}(hr:0<r):
    Measure.map (fun y:Spatial n=>a+r•y)
      (harmonicMeasure ((fun y:Spatial n=>a+r•y) ⁻¹' D) x)=harmonicMeasure D (a+r•x):=by
  let T:Spatial n→Spatial n:=fun y=>a+y
  let R:Spatial n→Spatial n:=fun y=>r•y
  let V:=T ⁻¹' D
  let W:=R ⁻¹' V
  let d:ℝ≥0:=(r^2).toNNReal
  have hd:0<d:=Real.toNNReal_pos.mpr (sq_pos_of_pos hr)
  have hdR:(d:ℝ)=r^2:=Real.coe_toNNReal _ (sq_nonneg _)
  have hS:√(d:ℝ)=r:=by rw [hdR,sqrt_sq_eq_abs,abs_of_pos hr]
  have hV:IsOpen V:=hD.preimage (continuous_const.add continuous_id)
  have hRC:Continuous R:=by dsimp [R];fun_prop
  have hW:IsOpen W:=hV.preimage hRC
  have hScale:=jw_harmonicMeasure_normalize hd hV (R x)
  rw [hS] at hScale
  have hInv:∀y:Spatial n,r⁻¹•(r•y)=y:=fun y=>by rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hInv':∀y:Spatial n,r•(r⁻¹•y)=y:=fun y=>by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hScale':Measure.map (fun y:Spatial n=>r⁻¹•y) (harmonicMeasure V (R x))=harmonicMeasure W x:=by
    simpa [R,W,hInv] using hScale
  have hRm:Measurable R:=hRC.measurable
  have hIm:Measurable (fun y:Spatial n=>r⁻¹•y):=by fun_prop
  have hTm:Measurable T:=(continuous_const.add continuous_id).measurable
  have hRInv:R∘(fun y:Spatial n=>r⁻¹•y)=id:=funext hInv'
  have hScaleBack:Measure.map R (harmonicMeasure W x)=harmonicMeasure V (R x):=by
    rw [←hScale',Measure.map_map hRm hIm,hRInv,Measure.map_id]
  change Measure.map (T∘R) (harmonicMeasure W x)=harmonicMeasure D (T (R x))
  rw [←Measure.map_map hTm hRm,hScaleBack]
  exact harmonicMeasure_translate_actual hD a (R x)

end Caloric.Actual
