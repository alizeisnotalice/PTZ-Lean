import PlanarFourier.OSTEnergyPackets
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace PlanarFourier.OST
open MeasureTheory Set Real Complex Filter
open scoped Classical FourierTransform SchwartzMap RealInnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma schwartz_inverse_line (s:𝓢(ℝ,ℂ))(t:ℝ):
    ((SchwartzMap.fourierTransformCLE ℂ).symm s) t=PlanarFourier.lineInverse s t:=by
  rw [SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq']
  unfold PlanarFourier.lineInverse PlanarFourier.cis2pi
  simp [RCLike.inner_apply,smul_eq_mul,mul_comm]

lemma tilePhysical_formula {ρ:TreeClass}(P:MultiTile ρ)(x:ℝ):
    tilePhysical P x=
      (Real.sqrt P.time.len*P.freq.len:ℝ) •
        (PlanarFourier.cis2pi (P.freq.center*(x-P.time.center)) *
          modelKernel ρ (P.freq.len*(x-P.time.center))):=by
  unfold tilePhysical tileSchwartz modelKernel
  rw [schwartz_inverse_line,schwartz_inverse_line]
  unfold PlanarFourier.lineInverse
  let L:=P.freq.len
  let c:=P.freq.center
  let a:=P.time.center
  let H:ℝ→ℂ:=fun ξ=>PlanarFourier.cis2pi (ξ*x)*tileFourier P ξ
  have hp:0<L:=P.freq.len_pos
  change (∫ ξ,H ξ)=_
  rw [←integral_add_right_eq_self H c]
  have hscale:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℝ)
    (fun ξ=>H (ξ+c)) L (hR:=hp.le)
  have hdim:Module.finrank ℝ ℝ=1:=by simp
  rw [hdim,pow_one] at hscale
  have hscale':(∫ η,H (L*η+c))=L⁻¹ • (∫ ξ,H (ξ+c)):=by simpa [smul_eq_mul] using hscale
  have hh:(∫ ξ,H (ξ+c))=L • (∫ η,H (L*η+c)):=by
    rw [hscale',smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [hh]
  have he:∀η,H (L*η+c)=
      (Real.sqrt P.time.len:ℝ) •
        (PlanarFourier.cis2pi (c*(x-a))*
          (PlanarFourier.cis2pi (η*(L*(x-a))) * (modelRoot ρ η:ℂ))):=by
    intro η
    unfold H tileFourier tileRoot
    change _=_
    have harg:(L*η+c-P.freq.center)/P.freq.len=η:=by
      change (L*η+c-c)/L=η
      field_simp [hp.ne']
    rw [harg]
    have hphase:(L*η+c)*x+(-a*(L*η+c))=c*(x-a)+η*(L*(x-a)):=by ring
    have hp':PlanarFourier.cis2pi ((L*η+c)*x)*PlanarFourier.cis2pi (-a*(L*η+c)) =
        PlanarFourier.cis2pi (c*(x-a))*PlanarFourier.cis2pi (η*(L*(x-a))):=by
      rw [←PlanarFourier.cis2pi_add,←PlanarFourier.cis2pi_add,hphase]
    change PlanarFourier.cis2pi ((L*η+c)*x) *
      (↑(Real.sqrt P.time.len)*(modelRoot ρ η:ℂ)*PlanarFourier.cis2pi (-a*(L*η+c)))=_
    rw [Complex.real_smul]
    calc
      _=(↑(Real.sqrt P.time.len):ℂ)*(modelRoot ρ η:ℂ)*
          (PlanarFourier.cis2pi ((L*η+c)*x)*PlanarFourier.cis2pi (-a*(L*η+c))):=by ring
      _=_:=by rw [hp'];ring
  simp_rw [he]
  rw [integral_smul,integral_const_mul,smul_smul]
  change (L*Real.sqrt P.time.len) • _ = (Real.sqrt P.time.len*L) • _
  rw [mul_comm L]
  rfl

/-- Uniform actual Schwartz bound, not a postulated adapted packet. -/
lemma uniform_modelKernel_decay (N:ℕ):∃ C:ℝ,0<C∧∀ρ:TreeClass,∀u:ℝ,
    ‖modelKernel ρ u‖≤C/(1+|u|)^N:=by
  let A:TreeClass→ℝ:=fun ρ=>(SchwartzMap.seminorm ℝ 0 0) (modelKernel ρ)
  let B:TreeClass→ℝ:=fun ρ=>(SchwartzMap.seminorm ℝ N 0) (modelKernel ρ)
  let C:ℝ:=(2:ℝ)^N*(1+∑ρ:TreeClass,(A ρ+B ρ))
  have hA:∀ρ,0≤A ρ:=fun _=>by positivity
  have hB:∀ρ,0≤B ρ:=fun _=>by positivity
  have hsum(ρ:TreeClass):A ρ+B ρ≤∑ k:TreeClass,(A k+B k):=
    Finset.single_le_sum (fun k _=>add_nonneg (hA k) (hB k)) (Finset.mem_univ ρ)
  refine ⟨C,by unfold C; positivity,fun ρ u=>?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h0:‖modelKernel ρ u‖≤A ρ:=SchwartzMap.norm_le_seminorm ℝ _ _
  have hN:|u|^N*‖modelKernel ρ u‖≤B ρ:=by
    simpa [Real.norm_eq_abs,B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ (modelKernel ρ) N u
  by_cases h:|u|≤1
  · have H:(1+|u|)^N≤(2:ℝ)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      ‖modelKernel ρ u‖*(1+|u|)^N≤A ρ*(2:ℝ)^N:=mul_le_mul h0 H (by positivity) (hA ρ)
      _≤C:=by unfold C;rw [mul_comm];gcongr;linarith [hsum ρ,hB ρ]
  · have H:(1+|u|)^N≤(2*|u|)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      ‖modelKernel ρ u‖*(1+|u|)^N≤‖modelKernel ρ u‖*(2*|u|)^N:=
        mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _=(2:ℝ)^N*(|u|^N*‖modelKernel ρ u‖):=by rw [mul_pow];ring
      _≤C:=by unfold C;gcongr;linarith [hsum ρ,hA ρ,hN]

lemma uniform_modelPacket_decay (N:ℕ):∃ C:ℝ,0<C∧
    ∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖ ≤ C/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^N):=by
  obtain ⟨C,hC,H⟩:=uniform_modelKernel_decay N
  refine ⟨(2:ℝ)^N*C,by positivity,fun ρ P x=>?_⟩
  have hL:=P.time.len_pos
  rw [tilePhysical_formula,norm_smul]
  simp only [norm_mul,PlanarFourier.cis2pi_norm,one_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos P.freq.len_pos,P.freq_len]
  have hs:=Real.sq_sqrt hL.le
  have hsp:=Real.sqrt_pos.mpr hL
  have hp:0<1+|x-P.time.center|/P.time.len:=by positivity
  have h:=H ρ (1/(2*P.time.len)*(x-P.time.center))
  rw [abs_mul,abs_of_pos (by positivity:0<1/(2*P.time.len))] at h
  have hb:(1+|x-P.time.center|/P.time.len)^N ≤
      (2:ℝ)^N*(1+(1/(2*P.time.len))*|x-P.time.center|)^N:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have H':2*(1+(1/(2*P.time.len))*|x-P.time.center|)=2+|x-P.time.center|/P.time.len:=by
      field_simp [hL.ne'];ring
    rw [H'];linarith
  let U:=1+|x-P.time.center|/P.time.len
  let V:=1+(1/(2*P.time.len))*|x-P.time.center|
  have hV:0<V:=by unfold V;positivity
  have hU:0<U:=by unfold U;positivity
  have hscale:Real.sqrt P.time.len*(1/(2*P.time.len))=1/(2*Real.sqrt P.time.len):=by
    field_simp [hL.ne',hsp.ne']
    nlinarith [hs]
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left h (by positivity:0≤1/(2*Real.sqrt P.time.len))).trans ?_
  change (1/(2*Real.sqrt P.time.len))*(C/V^N)≤(2:ℝ)^N*C/(Real.sqrt P.time.len*U^N)
  rw [show (1/(2*Real.sqrt P.time.len))*(C/V^N)=C/(2*Real.sqrt P.time.len*V^N) by
    field_simp [hsp.ne',pow_ne_zero _ hV.ne'] <;> ring]
  have h1:0<2*Real.sqrt P.time.len*V^N:=by positivity
  have h2:0<Real.sqrt P.time.len*U^N:=by positivity
  apply (div_le_div_iff₀ h1 h2).2
  have hh:C*Real.sqrt P.time.len*U^N≤C*Real.sqrt P.time.len*((2:ℝ)^N*V^N):=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hh0:0≤(2:ℝ)^N*C*(Real.sqrt P.time.len*V^N):=by positivity
  nlinarith



end
end PlanarFourier.OST
