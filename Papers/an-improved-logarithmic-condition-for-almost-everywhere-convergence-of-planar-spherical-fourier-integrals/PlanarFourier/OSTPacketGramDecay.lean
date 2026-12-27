import PlanarFourier.OSTPacketPhysical
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
namespace PlanarFourier.OST
open MeasureTheory Set Real Complex Filter
open scoped Classical RealInnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def packetWeight (N:ℕ)(L c x:ℝ):ℝ := ((1+|x-c|/L)^N)⁻¹

lemma packetWeight_nonneg (N:ℕ){L:ℝ}(hL:0<L)(c x:ℝ):0≤packetWeight N L c x:=by
  unfold packetWeight; positivity
lemma packetWeight_le_one (N:ℕ){L:ℝ}(hL:0<L)(c x:ℝ):packetWeight N L c x≤1:=by
  unfold packetWeight
  apply inv_le_one_of_one_le₀
  have h:(1:ℝ)≤1+|x-c|/L:=by linarith [show 0≤|x-c|/L by positivity]
  simpa using (pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) h N)

def weightMass (N:ℕ):ℝ := ∫u:ℝ,packetWeight N 1 0 u
lemma weightMass_nonneg (N:ℕ):0≤weightMass N:=integral_nonneg (packetWeight_nonneg N zero_lt_one 0)
lemma packetWeight_integrable {N:ℕ}(hN:1<N){L:ℝ}(hL:0<L)(c:ℝ):
    Integrable (packetWeight N L c) volume:=by
  let W:ℝ→ℝ:=packetWeight N 1 0
  have hn:(Module.finrank ℝ ℝ:ℝ)<(N:ℝ):=by
    simp
    exact_mod_cast hN
  have hW:Integrable W volume:=by
    have H:=integrable_one_add_norm (μ:=(volume:Measure ℝ)) hn
    convert H using 1
    funext u
    simp only [W,packetWeight,sub_zero,div_one,Real.norm_eq_abs]
    rw [Real.rpow_neg (show 0≤1+|u| by positivity),Real.rpow_natCast]
  have hS:Integrable (fun u:ℝ=>W (L⁻¹ • u)) volume:=
    (integrable_comp_smul_iff volume W (inv_ne_zero hL.ne')).mpr hW
  have hh:=hS.comp_sub_right c
  convert hh using 1
  funext x
  simp [W,packetWeight,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL),div_eq_mul_inv,mul_comm]

lemma packetWeight_integral (N:ℕ){L:ℝ}(hL:0<L)(c:ℝ):
    (∫x:ℝ,packetWeight N L c x)=L*weightMass N:=by
  let W:ℝ→ℝ:=packetWeight N 1 0
  have hh:(fun x:ℝ=>packetWeight N L c x)=(fun x=>W ((x-c)/L)):=by
    funext x
    simp [W,packetWeight,abs_div,abs_of_pos hL]
  rw [hh,integral_sub_right_eq_self (fun x=>W (x/L)) c,
    Measure.integral_comp_div W L,abs_of_pos hL,smul_eq_mul]
  rfl

lemma scale_distance_product {L M a b x:ℝ}(hL:0<L)(hM:L≤M):
    1+|a-b|/M≤(1+|x-a|/L)*(1+|x-b|/M):=by
  have hM0:0<M:=hL.trans_le hM
  have h₁:|x-a|/M≤|x-a|/L:=div_le_div_of_nonneg_left (abs_nonneg _) hL hM
  have h₂:|a-b|≤|x-a|+|x-b|:=by
    have H:=abs_add (a-x) (x-b)
    rwa [show a-x+(x-b)=a-b by ring,abs_sub_comm a x] at H
  have h₃:|a-b|/M≤|x-a|/M+|x-b|/M:=by
    rw [←add_div]
    exact div_le_div_of_nonneg_right h₂ hM0.le
  nlinarith [mul_nonneg (show 0≤|x-a|/L by positivity) (show 0≤|x-b|/M by positivity)]

/-- Genuine physical packet Gram estimate.  Exponent N=8 is sufficient
for OST’s tree/forest tail packing.  No Gram bound is a structure field. -/
theorem uniform_modelPacket_pair_decay :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀P Q:MultiTile ρ,
      P.time.len≤Q.time.len→
      ‖inner ℂ (tileVector P) (tileVector Q)‖ ≤
      C*(Real.sqrt (P.time.len/Q.time.len))*packetWeight 8 Q.time.len P.time.center Q.time.center:=by
  obtain ⟨A,hA,HA⟩:=uniform_modelPacket_decay 16
  let C:=A^2*(1+weightMass 8)
  refine ⟨C,by unfold C; have H:=weightMass_nonneg 8;positivity,fun ρ P Q hPQ=>?_⟩
  let L:=P.time.len
  let M:=Q.time.len
  let a:=P.time.center
  let b:=Q.time.center
  let D:=1+|a-b|/M
  let K:=A^2/(Real.sqrt L*Real.sqrt M*D^8)
  have hL:0<L:=P.time.len_pos
  have hM:0<M:=Q.time.len_pos
  have hD:0<D:=by unfold D;positivity
  have hK:0≤K:=by unfold K;positivity
  have hpoint:∀x:ℝ,
      ‖inner ℂ (tilePhysical P x) (tilePhysical Q x)‖≤K*packetWeight 8 L a x:=by
    intro x
    let U:=1+|x-a|/L
    let V:=1+|x-b|/M
    have hU:0<U:=by unfold U;positivity
    have hV:0<V:=by unfold V;positivity
    have hV1:1≤V:=by unfold V;linarith [show 0≤|x-b|/M by positivity]
    have hDV:D≤U*V:=scale_distance_product hL hPQ
    have hpow:D^8≤(U*V)^8:=pow_le_pow_left₀ hD.le hDV _
    have hVV:V^8≤V^16:=pow_le_pow_right₀ hV1 (by norm_num)
    have hh:D^8*U^8≤U^16*V^16:=by
      rw [mul_pow] at hpow
      calc
        D^8*U^8≤(U^8*V^8)*U^8:=mul_le_mul_of_nonneg_right hpow (by positivity)
        _=U^16*V^8:=by ring
        _≤_:=mul_le_mul_of_nonneg_left hVV (by positivity)
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (HA ρ P x) (HA ρ Q x) (norm_nonneg _) (by positivity)).trans ?_
    change A/(Real.sqrt L*U^16)*(A/(Real.sqrt M*V^16))≤K*(U^8)⁻¹
    unfold K
    rw [←mul_div_mul_comm,←div_eq_mul_inv]
    have hpos:0<Real.sqrt L*U^16*(Real.sqrt M*V^16):=by positivity
    have hpos':0<Real.sqrt L*Real.sqrt M*D^8*U^8:=by positivity
    rw [div_div]
    apply (div_le_div_iff₀ hpos hpos').2
    have hh': A^2*(Real.sqrt L*Real.sqrt M)*(D^8*U^8)≤
        A^2*(Real.sqrt L*Real.sqrt M)*(U^16*V^16):=
      mul_le_mul_of_nonneg_left hh (by positivity)
    nlinarith
  have hF:(fun x=>inner ℂ (tileVector P x) (tileVector Q x))=ᵐ[volume]
       fun x=>inner ℂ (tilePhysical P x) (tilePhysical Q x):=by
    filter_upwards [SchwartzMap.coeFn_toLp (tileSchwartz P) 2 volume,
      SchwartzMap.coeFn_toLp (tileSchwartz Q) 2 volume] with x hx hy
    change inner ℂ ((tileSchwartz P).toLp 2 volume x) ((tileSchwartz Q).toLp 2 volume x)=_
    rw [hx,hy];rfl
  rw [L2.inner_def,integral_congr_ae hF]
  have hi:Integrable (fun x=>K*packetWeight 8 L a x) volume:=
    (packetWeight_integrable (by norm_num:1<(8:ℕ)) hL a).const_mul K
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hpoint)).trans ?_
  rw [integral_const_mul,packetWeight_integral _ hL]
  have hL':0<Real.sqrt L:=Real.sqrt_pos.mpr hL
  have hM':0<Real.sqrt M:=Real.sqrt_pos.mpr hM
  have hsL:=Real.sq_sqrt hL.le
  rw [Real.sqrt_div hL.le]
  change K*(L*weightMass 8)≤C*(Real.sqrt L/Real.sqrt M)*((1+|b-a|/M)^8)⁻¹
  rw [abs_sub_comm b a]
  change K*(L*weightMass 8)≤C*(Real.sqrt L/Real.sqrt M)*(D^8)⁻¹
  unfold K C
  have hc:=weightMass_nonneg 8
  have hd:D^8≠0:=by positivity
  have hEq:A^2/(Real.sqrt L*Real.sqrt M*D^8)*(L*weightMass 8)=
      A^2*weightMass 8*Real.sqrt L/(Real.sqrt M*D^8):=by
    rw [←hsL]
    field_simp [hL'.ne',hM'.ne',hd] <;> ring_nf <;> rw [hsL] <;> ring
  rw [hEq]
  have hh: A^2*weightMass 8*Real.sqrt L≤A^2*(1+weightMass 8)*Real.sqrt L:=by
    gcongr <;> linarith
  calc
    _≤A^2*(1+weightMass 8)*Real.sqrt L/(Real.sqrt M*D^8):=
      div_le_div_of_nonneg_right hh (by positivity)
    _=_:=by ring

end
end PlanarFourier.OST
