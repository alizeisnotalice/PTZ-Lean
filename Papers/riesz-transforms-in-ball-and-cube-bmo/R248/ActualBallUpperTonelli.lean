import R248.ActualBallUpperSpectralReceiver
import R248.ActualBallUpperTransport

/-! Tonelli and positive source/receiver recombination of actual
ball kernels. The only argument passed through the interface is the
separately established spherical spectral integral. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem ballReal_exterior_upper {d:ℕ} [Fact (0<d)] (hd:2≤d) {C:ℝ} (hC:0≤C) (hSpec:BallSpectralBound d C)
    {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q) (hSq:Integrable (fun x=>‖Q x‖^2))
    (hB:(∫ x,‖Q x‖^2)≤ballVolume d) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):
    (∫⁻ x in (closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ,ENNReal.ofReal |ballPhysical Q x|)≤
      ENNReal.ofReal (ballVolume d*(3*C*Real.sqrt (Real.log ((d:ℝ)+2)))):=by
  have hd0:0<d:=Fact.out
  let K:=C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))
  have hK:0≤K:=by unfold K;positivity
  let A:=ENNReal.ofReal (sphereArea d)*ENNReal.ofReal (sphereRieszConstant d)
  have H:=ballPolar_positive_transport hd hQ hI hSupp hMean
  refine H.trans ?_
  have hBound:(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)))≤
        ENNReal.ofReal K*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*((1+ballSliceEnergy Q s)*(1/2))):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ballSlice_actual_L2_ae hd0 hQ hSq,ae_restrict_mem measurableSet_Ioc] with s hs hs'
    obtain ⟨q,hq,hE⟩:=hs
    exact (mul_le_mul_left' (ballRadialAngular_bound hC hSpec hs' q hq hE) _).trans_eq (by ring)
  have hSrc:=ballSliceNorm_budget hd0 hQ hSq hB
  change A*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)))≤_
  refine (mul_le_mul_left' (hBound.trans (mul_le_mul_left' hSrc _)) A).trans ?_
  have hCD:0≤sphereRieszConstant d:=by
    have H:=sphereRieszConstant_scaled_bounds hd
    have hS:0<Real.sqrt (d:ℝ):=by positivity
    exact (mul_nonneg_iff_of_pos_right hS).mp (by linarith [H.1])
  have hCd:= (sphereRieszConstant_scaled_bounds hd).2
  unfold A
  rw [←ENNReal.ofReal_mul (sphereArea_pos hd0).le,←ENNReal.ofReal_mul hK,
    ←ENNReal.ofReal_mul (mul_nonneg (sphereArea_pos hd0).le hCD),sphereArea_eq_ballVolume hd0]
  apply ENNReal.ofReal_le_ofReal
  have hId:((d:ℝ)*ballVolume d*sphereRieszConstant d)*(K*(1/(d:ℝ)))=
      ballVolume d*(C*Real.sqrt (Real.log ((d:ℝ)+2)))*(sphereRieszConstant d*Real.sqrt (d:ℝ)):=by
    unfold K;field_simp [show (d:ℝ)≠0 by positivity] <;> ring
  rw [hId]
  exact (mul_le_mul_of_nonneg_left hCd (by have :=ballVolume_pos hd0;positivity)).trans_eq (by ring)

end
end R248.Actual
