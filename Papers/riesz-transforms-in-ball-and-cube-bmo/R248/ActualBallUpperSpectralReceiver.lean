import R248.ActualBallUpperPointwise
import R248.ActualBallUpperEnergy
import R248.ActualSphereConstants

/-! Tonelli and positive source/receiver recombination of actual
ball kernels. The only argument passed through the interface is the
separately established spherical spectral integral. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def BallSpectralBound (d:ℕ) [Fact (0<d)] (C:ℝ):Prop:=
  ∀ q:SphereVectorL2 d,IntegrableOn (fun ρ=>‖sphereKernelLp (sphereDBoundedMap d ρ) q-
       sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ) (Ioc 0 (sphereRhoEnd d)) ∧
    (∫ ρ in Ioc 0 (sphereRhoEnd d),‖sphereKernelLp (sphereDBoundedMap d ρ) q-
      sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ)≤C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖

theorem ballRadialAngular_bound {d:ℕ} [Fact (0<d)] {C:ℝ} (hC:0≤C) (hSpec:BallSpectralBound d C)
    {Q:Space d→Space d} {s:ℝ} (hs:s∈Ioc (0:ℝ) 1) (q:SphereVectorL2 d)
    (hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) (hE:ENNReal.ofReal (‖q‖^2)=ballSliceEnergy Q s):
    (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r))≤
      ENNReal.ofReal (C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2)))*((1+ballSliceEnergy Q s)*(1/2)):=by
  let R:ℝ:=1+1/(d:ℝ)
  let F:=fun ρ=>ballAngularAbs Q s ρ
  have hd0:0<d:=Fact.out
  have hDp:0<(d:ℝ):=by exact_mod_cast hd0
  have hR:0<R:=by unfold R;positivity
  have hr:s/R≤sphereRhoEnd d:=by
    unfold R sphereRhoEnd
    have he:1+1/(d:ℝ)=((d:ℝ)+1)/d:=by field_simp [hDp.ne']
    rw [he,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hs.2 hDp.le]) (by positivity)
  change (∫⁻ r in Ioi R,ENNReal.ofReal (1/r)*F (s/r))≤_
  rw [reciprocal_radial_clock hs.1 hR F]
  have hSub:Ioo 0 (s/R)⊆Ioc 0 (sphereRhoEnd d):=fun ρ hρ=>⟨hρ.1,hρ.2.le.trans hr⟩
  have hMono:(∫⁻ ρ in Ioo 0 (s/R),ENNReal.ofReal (1/ρ)*F ρ)≤∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (1/ρ)*F ρ:=lintegral_mono_set hSub
  refine hMono.trans ?_
  let G:=fun ρ:ℝ=>‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ
  have hB:(∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (1/ρ)*F ρ)≤∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (G ρ):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    refine (mul_le_mul_left' (ballAngularAbs_L2 q hq ρ) _).trans_eq ?_
    unfold G
    rw [←ENNReal.ofReal_mul (div_nonneg zero_le_one hρ.1.le)]
    rw [show 1/ρ*‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖=‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ by rw [div_eq_mul_inv,one_mul,div_eq_mul_inv,mul_comm]]
  refine hB.trans ?_
  unfold BallSpectralBound at hSpec
  have hSpecQ:=hSpec q
  have hI:IntegrableOn G (Ioc 0 (sphereRhoEnd d)):=hSpecQ.1
  have hSpec':(∫ ρ in Ioc 0 (sphereRhoEnd d),G ρ)≤C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=hSpecQ.2
  have hNN:∀ᵐ ρ∂volume.restrict (Ioc 0 (sphereRhoEnd d)),0≤G ρ:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact div_nonneg (norm_nonneg _) hρ.1.le
  have hIntEq:ENNReal.ofReal (∫ ρ in Ioc 0 (sphereRhoEnd d),G ρ)=∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (G ρ):=
    ofReal_integral_eq_lintegral_ofReal hI hNN
  rw [←hIntEq]
  have hN:ENNReal.ofReal ‖q‖≤(1+ballSliceEnergy Q s)*(1/2):=by
    calc
      _≤ENNReal.ofReal ((1+‖q‖^2)*(1/2:ℝ)):=ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖q‖-1)])
      _=_:=by
        rw [ENNReal.ofReal_mul (by positivity :0≤(1+‖q‖^2)),ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,hE]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have hK:0≤C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2)):=by positivity
  exact (ENNReal.ofReal_le_ofReal hSpec').trans (by rw [ENNReal.ofReal_mul hK];exact mul_le_mul_left' hN _)


end
end R248.Actual
