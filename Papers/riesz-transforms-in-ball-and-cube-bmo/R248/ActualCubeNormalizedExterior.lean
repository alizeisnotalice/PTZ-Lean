import R248.ActualCubePhysicalBridge
import R248.ActualCubeWholeTime

/-! Normalized true Euclidean exterior estimate, using finite time
truncations, actual product coordinates, Tonelli and Fatou on the
classical Riesz convolution. No singular-internal point is used. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 3500000

def physicalCubeExterior (d:ℕ):Set (Space d):=(heatCoordEquiv d)⁻¹' cubeExterior d

theorem physicalCubeExterior_measurable (d:ℕ):MeasurableSet (physicalCubeExterior d):=
  (heatCoordEquiv d).measurable (cubeExterior_measurable d)

theorem euclideanCubeInput_separated {n:ℕ} (q:R245.HeatSpace (n+1)→ℝ)
    {x:Space (n+1)} (hx:x∈physicalCubeExterior (n+1)):
    ∀ y:Space (n+1),euclideanCubeInput q y≠0→ 1/((n+1:ℕ):ℝ)≤‖x-y‖:=by
  intro y hy
  have hY:heatCoordEquiv (n+1) y∈unitCube (n+1):=by
    by_contra h
    exact hy (by unfold euclideanCubeInput;rw [cubeInput_outside_zero h];norm_num)
  obtain ⟨i,hi⟩:=cubeExterior_displacement hx hY
  have H:‖(x-y) i‖≤‖x-y‖:=PiLp.norm_apply_le _ _
  exact hi.trans (by simpa [Real.norm_eq_abs,heatCoordEquiv,PiLp.sub_apply] using H)

theorem convolution_measurable_actual {d:ℕ} {k f:Space d→ℂ} (hk:Measurable k) (hf:Measurable f):
    Measurable (convolution k f):=by
  have H:Measurable (fun p:Space d×Space d=>k (p.1-p.2)*f p.2):=
    (hk.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  have he:convolution k f=(fun x=>∫ y,k (x-y)*f y):=funext (convolution_commute_source k f)
  rw [he];exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem physicalExterior_lintegral_comp {d:ℕ} (g:R245.HeatSpace d→ℝ≥0∞):
    ∫⁻ x in physicalCubeExterior d,g (heatCoordEquiv d x)=∫⁻ x in cubeExterior d,g x:=by
  rw [←lintegral_indicator (physicalCubeExterior_measurable d),←lintegral_indicator (cubeExterior_measurable d),
    ←(heatCoord_preserving d).lintegral_comp_emb (heatCoordEquiv d).measurableEmbedding]
  apply lintegral_congr
  intro x
  by_cases hx:heatCoordEquiv d x∈cubeExterior d
  · simp [physicalCubeExterior,hx]
  · simp [physicalCubeExterior,hx]

theorem truncated_cube_norm_bound {n:ℕ} {a b:ℝ} (ha:0<a)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
      ‖∑ i:Fin (n+1),convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x‖≤
      ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹
  let μ:=volume.restrict (Icc a b)
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let F:=fun t:ℝ=>fun x:Space d=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*ENNReal.ofReal |cubeDivergence t q (heatCoordEquiv d x)|
  have hF:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry
    exact ((Real.continuous_sqrt.measurable.comp measurable_fst).inv.ennreal_ofReal).mul
      ((_root_.continuous_abs.measurable.comp ((cubeDivergence_heat_measurable q hq).comp
        (show Measurable (fun p:ℝ×Space d=>(p.1,heatCoordEquiv d p.2)) from measurable_fst.prodMk ((heatCoordEquiv d).measurable.comp measurable_snd)))).ennreal_ofReal)
  have hP:∀ x:Space d,ENNReal.ofReal ‖∑ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x‖≤
      C*(∫⁻ t,F t x ∂μ):=by
    intro x
    rw [truncatedCubeDivergence_time ha q hq hM hb,Complex.norm_real,Real.norm_eq_abs]
    change ENNReal.ofReal |∫ t,timeWeight t*cubeDivergence t q (heatCoordEquiv d x) ∂μ|≤_
    have H:=enorm_integral_le_lintegral_enorm (μ:=μ) (fun t=>timeWeight t*cubeDivergence t q (heatCoordEquiv d x))
    simp only [enorm_eq_ofReal_abs] at H
    refine H.trans ?_
    have hM:Measurable (fun t:ℝ=>F t x):=by
      have hPair:Measurable (fun t:ℝ=>(t,x)):=measurable_id.prodMk measurable_const
      change Measurable ((Function.uncurry F) ∘ (fun t:ℝ=>(t,x)))
      exact hF.comp hPair
    rw [←lintegral_const_mul _ hM]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [abs_mul,timeWeight_abs (ha.trans_le ht.1),ENNReal.ofReal_mul (by positivity : 0≤(Real.sqrt Real.pi)⁻¹*(Real.sqrt t)⁻¹),
      ENNReal.ofReal_mul (by positivity : 0≤(Real.sqrt Real.pi)⁻¹)]
    unfold C F
    rw [mul_assoc]
  calc
    _≤∫⁻ x,(C*(∫⁻ t,F t x ∂μ)) ∂ν:=lintegral_mono hP
    _=C*(∫⁻ t,(∫⁻ x,F t x ∂ν) ∂μ):=by
      have hSwap:Measurable (fun p:Space d×ℝ=>(p.2,p.1)):=measurable_snd.prodMk measurable_fst
      have hSw:Measurable (fun p:Space d×ℝ=>F p.2 p.1):=by
        change Measurable ((Function.uncurry F) ∘ (fun p:Space d×ℝ=>(p.2,p.1)))
        exact hF.comp hSwap
      have hM:Measurable (fun x:Space d=>∫⁻ t,F t x ∂μ):=hSw.lintegral_prod_right' (ν:=μ)
      rw [lintegral_const_mul _ hM]
      congr 1
      exact lintegral_lintegral_swap (μ:=ν) (ν:=μ) hSw.aemeasurable
    _≤_:=by
      apply mul_le_mul_left'
      have he:∀ t:ℝ,(∫⁻ x,F t x ∂ν)=ENNReal.ofReal ((Real.sqrt t)⁻¹)*
         (∫⁻ x in cubeExterior d,ENNReal.ofReal |cubeDivergence t q x|):=by
        intro t
        unfold F
        have hPair:Measurable (fun x:Space d=>(t,heatCoordEquiv d x)):=measurable_const.prodMk (heatCoordEquiv d).measurable
        have hDiv:Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2):=cubeDivergence_heat_measurable q hq
        have hD:Measurable (fun x:Space d=>cubeDivergence t q (heatCoordEquiv d x)):=by
          change Measurable ((fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2) ∘ (fun x:Space d=>(t,heatCoordEquiv d x)))
          exact hDiv.comp hPair
        have hG:Measurable (fun x:Space d=>ENNReal.ofReal |cubeDivergence t q (heatCoordEquiv d x)|):=(_root_.continuous_abs.measurable.comp hD).ennreal_ofReal
        rw [lintegral_const_mul _ hG]
        have H:=physicalExterior_lintegral_comp (d:=d) (fun x=>ENNReal.ofReal |cubeDivergence t q x|)
        exact congrArg (fun v:ℝ≥0∞=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*v) H
      simp_rw [he]
      exact (lintegral_mono_set (show Icc a b⊆Ioi (0:ℝ) from fun t ht=>ha.trans_le ht.1)).trans
        (cube_whole_time_budget q hq hM hb hzero hE)

theorem normalized_cube_classical_exterior {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
        ‖∑ i:Fin (n+1),convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖≤
        ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d
  let F:=fun k:ℕ=>fun x:Space d=>ENNReal.ofReal
    ‖∑ i:Fin d,convolution (truncatedKernel i (1/((k:ℝ)+1)) ((k:ℝ)+1)) (euclideanCubeInput (q i)) x‖
  let G:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖
  have hFm:∀ k,Measurable (F k):=by
    intro k
    unfold F
    exact (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual
      (truncatedKernel_measurable i _ _) (euclideanCubeInput_measurable (hq i)))).norm.ennreal_ofReal
  have hLim:∀ᵐ x ∂ν,G x=liminf (fun k=>F k x) atTop:=by
    filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
    have H:∀ i:Fin d,Tendsto (fun k:ℕ=>convolution (truncatedKernel i (1/((k:ℝ)+1)) ((k:ℝ)+1))
        (euclideanCubeInput (q i)) x) atTop
        (𝓝 (convolution (classicalKernel i) (euclideanCubeInput (q i)) x)):=fun i=>
      physical_clock_pointwise_tendsto i (euclideanCubeInput_integrable (hq i) hM (hb i)) (euclideanCubeInput_measurable (hq i))
        x (by positivity : (0:ℝ)<1/(d:ℝ)) (euclideanCubeInput_separated (q i) hx)
    have Hs:=tendsto_finset_sum Finset.univ (fun i _=>H i)
    have HH:Tendsto (fun k=>F k x) atTop (𝓝 (G x)):=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp Hs.norm
    exact HH.liminf_eq.symm
  change (∫⁻ x,G x ∂ν)≤C
  rw [lintegral_congr_ae hLim]
  exact (lintegral_liminf_le (μ:=ν) hFm).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k=>
    truncated_cube_norm_bound (by positivity : 0<1/((k:ℝ)+1)) q hq hM hb hzero hE))

end
end R248.Actual
