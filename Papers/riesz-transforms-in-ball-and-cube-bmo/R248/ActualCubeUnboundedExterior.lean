import R248.ActualCubeNormalizedExterior

/-! Actual extension from bounded normalized data to arbitrary normalized
L² atoms, by support truncation, true mean correction and dominated
convergence only on the separated exterior. No unproved Lp-density
principle or singular-point passage is needed. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def realClip {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):ℝ:=if |f x|≤(k:ℝ) then f x else 0

theorem realClip_measurable {α:Type*} [MeasurableSpace α] {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    Measurable (realClip f k):=Measurable.ite (measurableSet_le (_root_.continuous_abs.measurable.comp hf) measurable_const) hf measurable_const

theorem realClip_abs_le {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):|realClip f k x|≤|f x|:=by
  unfold realClip;split <;> simp

theorem realClip_bounded {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):|realClip f k x|≤(k:ℝ):=by
  unfold realClip
  split
  · assumption
  · simp

theorem realClip_tendsto {α:Type*} (f:α→ℝ) (x:α):Tendsto (fun k=>realClip f k x) atTop (𝓝 (f x)):=by
  obtain ⟨N,hN⟩:=exists_nat_ge |f x|
  have H:∀ᶠ k:ℕ in atTop,realClip f k x=f x:=by
    filter_upwards [eventually_ge_atTop N] with k hk
    unfold realClip
    rw [if_pos (hN.trans (by exact_mod_cast hk))]
  exact tendsto_const_nhds.congr' (H.mono (fun _ h=>h.symm))

def correctedRealClip {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ) (k:ℕ) (x:α):ℝ:=
    realClip f k x-∫ y,realClip f k y ∂μ

theorem correctedRealClip_measurable {α:Type*} [MeasurableSpace α] (μ:Measure α) {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    Measurable (correctedRealClip μ f k):=(realClip_measurable hf k).sub_const _

theorem correctedRealClip_bounded {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (k:ℕ) (x:α):|correctedRealClip μ f k x|≤2*(k:ℝ):=by
  unfold correctedRealClip
  exact (abs_sub _ _).trans (by linarith [realClip_bounded f k x,bounded_prob_mean_abs_le (μ:=μ) (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)])

theorem correctedRealClip_zero {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    ∫ x,correctedRealClip μ f k x ∂μ=0:=by
  unfold correctedRealClip
  rw [integral_sub (bounded_prob_integrable (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)) (integrable_const _),integral_const]
  simp

theorem correctedRealClip_energy {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable (fun x=>f x^2) μ) (k:ℕ):
    ∫ x,(correctedRealClip μ f k x)^2 ∂μ≤∫ x,f x^2 ∂μ:=by
  unfold correctedRealClip
  rw [←realVariance_centered (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)]
  unfold realVariance
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  apply integral_mono (bounded_prob_integrable ((realClip_measurable hf k).pow_const (2:ℕ)) (sq_nonneg _)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (realClip_bounded f k x) 2)) hI
  intro x
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (realClip_abs_le f k x) 2

theorem correctedRealClip_dominated {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable f μ) (k:ℕ) (x:α):
    |correctedRealClip μ f k x|≤|f x|+(∫ y,|f y| ∂μ):=by
  unfold correctedRealClip
  have H:|∫ y,realClip f k y ∂μ|≤∫ y,|f y| ∂μ:=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono (bounded_prob_integrable (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)).norm hI.abs
    exact fun y=>by simpa only [Real.norm_eq_abs] using realClip_abs_le f k y
  exact (abs_sub _ _).trans (add_le_add (realClip_abs_le f k x) H)

theorem correctedRealClip_tendsto {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable f μ) (hZ:∫ y,f y ∂μ=0) (x:α):
    Tendsto (fun k=>correctedRealClip μ f k x) atTop (𝓝 (f x)):=by
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) (bound:=fun x=>|f x|)
    (fun k=>(realClip_measurable hf k).aestronglyMeasurable)
    hI.abs (fun k=>Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using realClip_abs_le f k x)
    (Eventually.of_forall (realClip_tendsto f))
  rw [hZ] at H
  simpa only [correctedRealClip,sub_zero] using (realClip_tendsto f x).sub H

theorem cubeInput_integrable_of_prob {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q)
    (hI:Integrable q (cubeProb d)):Integrable (cubeInput q):=by
  have H:Integrable q (volume.withDensity (fun x=>ENNReal.ofReal (cubeUniform x))):=hI
  have HH:Integrable (fun x=>((ENNReal.ofReal (cubeUniform x)).toReal) • q x) volume:=
    (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp H
  exact HH.congr (Eventually.of_forall fun x=>by dsimp only;rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul];rfl)

theorem euclideanCubeInput_integrable_of_prob {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q)
    (hI:Integrable q (cubeProb d)):Integrable (euclideanCubeInput q):=
  ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
    (cubeInput_integrable_of_prob hq hI).ofReal

theorem normalized_cube_unbounded_classical_exterior {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    (hI:∀ i,Integrable (q i) (cubeProb (n+1)))
    (hI2:∀ i,Integrable (fun y=>(q i y)^2) (cubeProb (n+1)))
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
      ‖∑ i:Fin (n+1),convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖≤
      ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d
  let Q:=fun k i=>correctedRealClip (cubeProb d) (q i) k
  have hQm:∀ k i,Measurable (Q k i):=fun k i=>correctedRealClip_measurable _ (hq i) k
  have hQzero:∀ k i,∫ y,Q k i y ∂cubeProb d=0:=fun k i=>correctedRealClip_zero _ (hq i) k
  have hQb:∀ k i y,|Q k i y|≤2*(k:ℝ):=fun k i y=>correctedRealClip_bounded _ (hq i) k y
  have hQE:∀ k,∑ i:Fin d,∫ y,(Q k i y)^2 ∂cubeProb d≤1:=fun k=>
    (Finset.sum_le_sum fun i _=>correctedRealClip_energy _ (hq i) (hI2 i) k).trans hE
  let F:=fun k:ℕ=>fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Q k i)) x‖
  let G:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖
  have hFm:∀ k,Measurable (F k):=fun k=>
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (hQm k i)))).norm.ennreal_ofReal
  have hLim:∀ᵐ x ∂ν,G x=liminf (fun k=>F k x) atTop:=by
    filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
    have H:∀ i:Fin d,Tendsto (fun k=>convolution (classicalKernel i) (euclideanCubeInput (Q k i)) x) atTop
      (𝓝 (convolution (classicalKernel i) (euclideanCubeInput (q i)) x)):=by
      intro i
      let B:=fun y:R245.HeatSpace d=>|q i y|+∫ z,|q i z| ∂cubeProb d
      have hBm:Measurable B:=(_root_.continuous_abs.measurable.comp (hq i)).add_const _
      have hBI:Integrable B (cubeProb d):=(hI i).abs.add (integrable_const _)
      let D:=fun y:Space d=>(rieszConstant d/(1/(d:ℝ))^d)*cubeInput B (heatCoordEquiv d y)
      have hDI:Integrable D:=(((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
        (cubeInput_integrable_of_prob hBm hBI)).const_mul _
      simp_rw [convolution_commute_source]
      apply tendsto_integral_of_dominated_convergence D
        (fun k=>(((classicalKernel_measurable i).comp (measurable_const.sub measurable_id)).mul
          (euclideanCubeInput_measurable (hQm k i))).aestronglyMeasurable) hDI
      · intro k
        exact Eventually.of_forall fun y=>by
          by_cases hy:heatCoordEquiv d y∈unitCube d
          · have hSep:1/(d:ℝ)≤‖x-y‖:=by
              obtain ⟨l,hl⟩:=cubeExterior_displacement hx hy
              exact hl.trans (by simpa [Real.norm_eq_abs,heatCoordEquiv,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) l)
            rw [norm_mul,show ‖euclideanCubeInput (Q k i) y‖=|cubeInput (Q k i) (heatCoordEquiv d y)| by
              unfold euclideanCubeInput;rw [Complex.norm_real,Real.norm_eq_abs]]
            unfold cubeInput D
            rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
            exact (mul_le_mul (classicalKernel_far_norm i _ (by positivity) hSep)
              (mul_le_mul_of_nonneg_left (correctedRealClip_dominated _ (hq i) (hI i) k _) (cubeUniform_nonneg _))
              (mul_nonneg (cubeUniform_nonneg _) (abs_nonneg _)) (by have :=rieszConstant_pos d;positivity))
          · unfold euclideanCubeInput D
            rw [cubeInput_outside_zero hy,cubeInput_outside_zero hy]
            simp
      · exact Eventually.of_forall fun y=>by
          have H:=correctedRealClip_tendsto (cubeProb d) (hq i) (hI i) (hzero i) (heatCoordEquiv d y)
          exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul H))
    have Hs:=tendsto_finset_sum Finset.univ (fun i _=>H i)
    have HH:Tendsto (fun k=>F k x) atTop (𝓝 (G x)):=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp Hs.norm
    exact HH.liminf_eq.symm
  change (∫⁻ x,G x ∂ν)≤C
  rw [lintegral_congr_ae hLim]
  refine (lintegral_liminf_le (μ:=ν) hFm).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k=>?_))
  exact normalized_cube_classical_exterior (Q k) (hQm k) (by positivity) (hQb k) (hQzero k) (hQE k)

end
end R248.Actual
