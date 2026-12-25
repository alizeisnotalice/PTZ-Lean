import R210.RadialPolygonLarge
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem actual_polygon_identity_test {N:ℕ}(hN:3≤N)(α:ℝ):
    ∃(f:Plane→ℂ)(hf2:MemLp f 2 volume),MemLp f 4 volume∧
      0<(∫x,‖f x‖^4)∧pointwiseT (polygonSymbol N α) (hf2.toLp f)=f:=by
  let K:=closedBall (0:Plane) (apothem N)
  have hK:MeasurableSet K:=measurableSet_closedBall
  have hKt:volume K≠⊤:=measure_closedBall_lt_top.ne
  have hKp:0<volume K:=(measure_ball_pos volume _ (apothem_pos hN)).trans_le (measure_mono ball_subset_closedBall)
  let s:Spectrum:=⟨K.indicator fun _=>(1:ℂ),measurable_const.indicator hK,
    (integrableOn_const (C:=(1:ℂ)) hKt).integrable_indicator hK,⟨1,fun x=>by by_cases h:x∈K <;> simp [h]⟩⟩
  let f:=s.inverse
  let hf2:=s.inverse_mem2
  have hF:s.l2=hf2.toLp f:=Lp.ext (s.inverse_ae.symm.trans hf2.coeFn_toLp.symm)
  have hN0:f 0≠0:=by
    unfold f Spectrum.inverse
    rw [Real.fourierIntegralInv_eq']
    have he:(fun v:Plane=>Complex.exp ((↑(2*Real.pi*inner ℝ v (0:Plane)):ℂ)*Complex.I) • s.fn v)=s.fn:=by
      funext v
      simp
    rw [he]
    change (∫x,K.indicator (fun _=>(1:ℂ)) x)≠0
    rw [integral_indicator hK,setIntegral_const,Measure.real_def]
    have hp:0<(volume K).toReal:=ENNReal.toReal_pos hKp.ne' hKt
    exact smul_ne_zero hp.ne' (by norm_num)
  have hPos:0<(∫x,‖f x‖^4):=
    integral_pos_of_integrable_nonneg_nonzero (x:=(0:Plane)) (s.inverse_continuous.norm.pow 4)
      (square_norm_integrable s.inverse_mem4) (fun _=>by positivity) (pow_ne_zero _ (norm_ne_zero_iff.mpr hN0))
  have hId:∀ξ:Plane,polygonSymbol N α ξ*s.fn ξ=s.fn ξ:=by
    intro ξ
    change polygonSymbol N α ξ*K.indicator (fun _=>(1:ℂ)) ξ=K.indicator (fun _=>(1:ℂ)) ξ
    by_cases h:ξ∈K
    · have hh:ξ∈polygon N α:=inner_disk_subset N α h
      rw [indicator_of_mem h]
      simp [polygonSymbol,hh]
    · rw [indicator_of_notMem h,mul_zero]
  refine ⟨f,hf2,s.inverse_mem4,hPos,?_⟩
  rw [←hF]
  funext x
  unfold pointwiseT
  change 𝓕⁻ (fun ξ=>polygonSymbol N α ξ*F s.l2 ξ) x=𝓕⁻ s.fn x
  have hFreq:F s.l2=s.mem2.toLp s.fn:=F.apply_symm_apply _
  rw [hFreq,Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards [s.mem2.coeFn_toLp] with ξ hξ
  change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (polygonSymbol N α ξ*(s.mem2.toLp s.fn) ξ)=
      Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s.fn ξ
  rw [hξ,hId]

lemma positive_polygon_output_forces_input {f:Plane→ℂ}(hf2:MemLp f 2 volume)(hf4:MemLp f 4 volume)
    {m:Symbol}(hOut:0<(∫x,‖pointwiseT m (hf2.toLp f) x‖^4)):
    0<(∫x,‖f x‖^4):=by
  apply lt_of_le_of_ne (integral_nonneg (fun _=>by positivity))
  intro hz
  have hz':(∫x,‖f x‖^4)=0:=hz.symm
  have hA:∀ᵐx:Plane∂volume,‖f x‖^4=0:=(integral_eq_zero_iff_of_nonneg (fun _=>by positivity) (square_norm_integrable hf4)).mp hz'
  have hZ:hf2.toLp f=0:=by
    apply Lp.ext
    filter_upwards [hA,hf2.coeFn_toLp,Lp.coeFn_zero (p:=2) (μ:=(volume:Measure Plane)) (E:=ℂ)] with x hx hfx hzero
    have he:f x=0:=norm_eq_zero.mp (pow_eq_zero hx)
    rw [hfx,he,hzero]
    rfl
  have hPt:pointwiseT m (0:L2)=ᵐ[volume] fun _=>0:=by
    -- The zero L2 representative is zero a.e in actual Fourier space.
    have H:F (0:L2)=0:=map_zero F
    unfold pointwiseT
    rw [H]
    refine Eventually.of_forall fun x=>?_
    change 𝓕⁻ (fun ξ:Plane=>m ξ*(0:L2) ξ) x=0
    rw [Real.fourierIntegralInv_eq']
    have hI:∀ᵐξ:Plane∂volume,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (m ξ*(0:L2) ξ)=0:=by
      filter_upwards [Lp.coeFn_zero (p:=2) (μ:=(volume:Measure Plane)) (E:=ℂ)] with ξ hξ
      rw [hξ,Pi.zero_apply,mul_zero,smul_zero]
    rw [integral_congr_ae hI,integral_zero]
  rw [hZ] at hOut
  have h0:(∫x,‖pointwiseT m (0:L2) x‖^4)=0:=by
    have he:∀ᵐx:Plane∂volume,‖pointwiseT m (0:L2) x‖^4=0:=hPt.mono fun x hx=>by simp [hx]
    rw [integral_congr_ae he,integral_zero]
  rw [h0] at hOut
  exact (lt_irrefl _ hOut).elim
end
end R210.Actual
