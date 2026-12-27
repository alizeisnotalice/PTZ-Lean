import PlanarFourier.OSTPacketPhysical
import Mathlib.Analysis.Complex.RealDeriv
namespace PlanarFourier.OST
open MeasureTheory Set Real Complex
open scoped Classical FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

lemma uniform_family_schwartz_decay (F:TreeClass→𝓢(ℝ,ℂ))(N:ℕ):∃ C:ℝ,0<C∧∀ρ:TreeClass,∀u:ℝ,
    ‖F ρ u‖≤C/(1+|u|)^N:=by
  let A:TreeClass→ℝ:=fun ρ=>(SchwartzMap.seminorm ℝ 0 0) (F ρ)
  let B:TreeClass→ℝ:=fun ρ=>(SchwartzMap.seminorm ℝ N 0) (F ρ)
  let C:ℝ:=(2:ℝ)^N*(1+∑ρ:TreeClass,(A ρ+B ρ))
  have hA:∀ρ,0≤A ρ:=fun _=>by positivity
  have hB:∀ρ,0≤B ρ:=fun _=>by positivity
  have hsum(ρ:TreeClass):A ρ+B ρ≤∑ k:TreeClass,(A k+B k):=
    Finset.single_le_sum (fun k _=>add_nonneg (hA k) (hB k)) (Finset.mem_univ ρ)
  refine ⟨C,by unfold C; positivity,fun ρ u=>?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h0:‖F ρ u‖≤A ρ:=SchwartzMap.norm_le_seminorm ℝ _ _
  have hN:|u|^N*‖F ρ u‖≤B ρ:=by
    simpa [Real.norm_eq_abs,B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ (F ρ) N u
  by_cases h:|u|≤1
  · have H:(1+|u|)^N≤(2:ℝ)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      ‖F ρ u‖*(1+|u|)^N≤A ρ*(2:ℝ)^N:=mul_le_mul h0 H (by positivity) (hA ρ)
      _≤C:=by unfold C;rw [mul_comm];gcongr;linarith [hsum ρ,hB ρ]
  · have H:(1+|u|)^N≤(2*|u|)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      ‖F ρ u‖*(1+|u|)^N≤‖F ρ u‖*(2*|u|)^N:=
        mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _=(2:ℝ)^N*(|u|^N*‖F ρ u‖):=by rw [mul_pow];ring
      _≤C:=by unfold C;gcongr;linarith [hsum ρ,hA ρ,hN]

lemma uniform_modelKernel_deriv_decay (N:ℕ):∃ C:ℝ,0<C∧∀ρ:TreeClass,∀u:ℝ,
    ‖deriv (fun y=>modelKernel ρ y) u‖≤C/(1+|u|)^N:=by
  obtain ⟨C,hC,H⟩:=uniform_family_schwartz_decay
    (fun ρ=>SchwartzMap.derivCLM ℝ (modelKernel ρ)) N
  refine ⟨C,hC,fun ρ u=>?_⟩
  simpa [SchwartzMap.derivCLM_apply] using H ρ u

lemma cis_linear_deriv (d c x:ℝ):
    HasDerivAt (fun y:ℝ=>PlanarFourier.cis2pi (d*y+c))
      (PlanarFourier.cis2pi (d*x+c)*((2*Real.pi*d:ℝ):ℂ)*Complex.I) x:=by
  have hR:HasDerivAt (fun y:ℝ=>2*Real.pi*(d*y+c)) (2*Real.pi*d) x:=
    by simpa [Function.id_def,add_comm] using (((hasDerivAt_id x).const_mul d).const_add c).const_mul (2*Real.pi)
  have hC:HasDerivAt (fun y:ℝ=>(↑(2*Real.pi*(d*y+c)):ℂ)) (↑(2*Real.pi*d):ℂ) x:=
    by simpa [Function.comp_def,Complex.real_smul] using Complex.ofRealCLM.hasDerivAt.scomp x hR
  have h:HasDerivAt (fun y:ℝ=>Complex.exp ((↑(2*Real.pi*(d*y+c)):ℂ)*Complex.I))
      (Complex.exp ((↑(2*Real.pi*(d*x+c)):ℂ)*Complex.I)*((↑(2*Real.pi*d):ℂ)*Complex.I)) x:=
    (hC.mul_const Complex.I).cexp
  simpa [PlanarFourier.cis2pi,mul_assoc] using h

def demodPacket {ρ:TreeClass}(P:MultiTile ρ)(θ:ℝ)(x:ℝ):ℂ :=
  PlanarFourier.cis2pi (-θ*x)*tilePhysical P x

lemma demodPacket_formula {ρ:TreeClass}(P:MultiTile ρ)(θ x:ℝ):
    demodPacket P θ x =
     (Real.sqrt P.time.len*P.freq.len:ℝ) •
     (PlanarFourier.cis2pi ((P.freq.center-θ)*x-P.freq.center*P.time.center)*
         modelKernel ρ (P.freq.len*(x-P.time.center))):=by
  rw [demodPacket,tilePhysical_formula,Complex.real_smul,Complex.real_smul]
  have he:-θ*x+P.freq.center*(x-P.time.center)=(P.freq.center-θ)*x-P.freq.center*P.time.center:=by ring
  calc
    _=(↑(Real.sqrt P.time.len*P.freq.len):ℂ)*
       (PlanarFourier.cis2pi (-θ*x)*PlanarFourier.cis2pi (P.freq.center*(x-P.time.center)))*
       modelKernel ρ (P.freq.len*(x-P.time.center)):=by ring
    _=_:=by rw [←PlanarFourier.cis2pi_add,he];ring

lemma lower_overlap_center {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)(h:lOverlaps P T):
    |P.freq.center-T.freq|≤5*P.freq.len:=by
  unfold lOverlaps at h
  rw [MultiTile.lowerDouble_eq] at h
  have hm:(classM ρ:ℝ)≤3:=by exact_mod_cast (classM_bounds ρ).2
  have hm0:0≤(classM ρ:ℝ):=by positivity
  have H:=P.lowerCenter_eq
  apply abs_le.mpr
  constructor <;> nlinarith [h.1,h.2,H,
    mul_le_mul_of_nonneg_right hm P.freq.len_pos.le,
    mul_nonneg hm0 P.freq.len_pos.le]

lemma demodPacket_deriv_bound {ρ:TreeClass}(P:MultiTile ρ)(θ x:ℝ):
    ‖deriv (demodPacket P θ) x‖≤Real.sqrt P.time.len*P.freq.len*
      ((2*Real.pi*|P.freq.center-θ|)*‖modelKernel ρ (P.freq.len*(x-P.time.center))‖+
        P.freq.len*‖deriv (fun y=>modelKernel ρ y) (P.freq.len*(x-P.time.center))‖):=by
  let L:=P.time.len
  let F:=P.freq.len
  let a:=P.time.center
  let d:=P.freq.center-θ
  let c:ℝ:=-P.freq.center*a
  let phase:ℝ→ℂ:=fun y=>PlanarFourier.cis2pi (d*y+c)
  let K:ℝ→ℂ:=fun y=>modelKernel ρ (F*(y-a))
  have hphase:=cis_linear_deriv d c x
  have hK:HasDerivAt K (F•deriv (fun y=>modelKernel ρ y) (F*(x-a))) x:=by
    have harg:HasDerivAt (fun y:ℝ=>F*(y-a)) F x:=by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul F
    exact (modelKernel ρ).differentiableAt.hasDerivAt.scomp x harg
  have hformula:(demodPacket P θ)=fun y=>(Real.sqrt L*F:ℝ) • (phase y*K y):=by
    funext y
    simpa [L,F,a,d,c,phase,K,sub_eq_add_neg] using demodPacket_formula P θ y
  rw [hformula,((hphase.mul hK).const_smul (Real.sqrt L*F:ℝ)).deriv,norm_smul]
  have hs:0≤Real.sqrt L*F:=mul_nonneg (Real.sqrt_nonneg L) P.freq.len_pos.le
  rw [Real.norm_eq_abs,abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_smul,PlanarFourier.cis2pi_norm,Complex.norm_I,mul_one,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.pi_pos.le),
    abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos P.freq.len_pos]
  change _≤_
  simp [phase,K,L,F,a,d,c,mul_assoc,abs_of_pos P.freq.len_pos]

/-- True first derivative of the modulated physical packet, uniformly
controlled on l-overlapping trees and all finite decay orders. -/
theorem uniform_modelPacket_demod_derivative (N:ℕ):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀P:MultiTile ρ,∀T:TreeTop,
      lOverlaps P T→∀x:ℝ,
      ‖deriv (demodPacket P T.freq) x‖≤
         C/(Real.sqrt P.time.len*P.time.len*(1+|x-P.time.center|/P.time.len)^N):=by
  obtain ⟨A,hA,HA⟩:=uniform_modelKernel_decay N
  obtain ⟨B,hB,HB⟩:=uniform_modelKernel_deriv_decay N
  let C:ℝ:=(2:ℝ)^N*(10*Real.pi*A+B)
  have hc:0<C:=by unfold C;positivity
  refine ⟨C,hc,fun ρ P T hT x=>?_⟩
  let L:=P.time.len
  let F:=P.freq.len
  let z:=x-P.time.center
  let U:=1+|z|/L
  let V:=1+F*|z|
  have hL:0<L:=P.time.len_pos
  have hF:0<F:=P.freq.len_pos
  have hU:0<U:=by unfold U;positivity
  have hV:0<V:=by unfold V;positivity
  have hFK:F=1/(2*L):=P.freq_len
  have hd:=lower_overlap_center P T hT
  have hK:=HA ρ (F*z)
  have hK':=HB ρ (F*z)
  rw [abs_mul,abs_of_pos hF] at hK hK'
  have hpoint := demodPacket_deriv_bound P T.freq x
  refine hpoint.trans ?_
  change Real.sqrt L*F*((2*Real.pi*|P.freq.center-T.freq|)*‖modelKernel ρ (F*z)‖+
    F*‖deriv (fun y=>modelKernel ρ y) (F*z)‖)≤C/(Real.sqrt L*L*U^N)
  have hA':(2*Real.pi*|P.freq.center-T.freq|)*‖modelKernel ρ (F*z)‖≤
      (2*Real.pi*(5*F))*(A/V^N):=
    mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hK
      (norm_nonneg _) (by positivity)
  have hB':F*‖deriv (fun y=>modelKernel ρ y) (F*z)‖≤F*(B/V^N):=
    mul_le_mul_of_nonneg_left hK' hF.le
  refine (mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by positivity)).trans ?_
  have hscale:Real.sqrt L*F*F=1/(4*Real.sqrt L*L):=by
    rw [hFK]
    have hs:=Real.sq_sqrt hL.le
    have hsp:=Real.sqrt_pos.mpr hL
    field_simp [hL.ne',hsp.ne']
    nlinarith
  have hUV:U^N≤(2:ℝ)^N*V^N:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ hU.le
    unfold U V
    rw [hFK]
    have H:2*(1+1/(2*L)*|z|)=2+|z|/L:=by field_simp [hL.ne'];ring
    rw [H];linarith
  have hm:Real.sqrt L*F*(2*Real.pi*(5*F)*(A/V^N)+F*(B/V^N))=
      (10*Real.pi*A+B)/(4*Real.sqrt L*L*V^N):=by
    calc
      _= (Real.sqrt L*F*F)*((10*Real.pi*A+B)/V^N):=by ring
      _=_:=by rw [hscale];field_simp [pow_ne_zero _ hV.ne',hL.ne',ne_of_gt (Real.sqrt_pos.mpr hL)] <;> ring
  rw [hm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  unfold C
  have hmul:=mul_le_mul_of_nonneg_left hUV (show 0≤(10*Real.pi*A+B)*Real.sqrt L*L by positivity)
  have hextra:0≤(2:ℝ)^N*(10*Real.pi*A+B)*(Real.sqrt L*L*V^N):=by positivity
  nlinarith

end
end PlanarFourier.OST
