import PlanarFourier.OSTRealSchwartzPairing
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import PlanarFourier.OSTWhitneyPartitionSmooth

/- Canonical consolidated source component: PlanarFourier.OSTCircleSeries -/


namespace PlanarFourier.OST
open MeasureTheory Set Filter Complex AddCircle ContinuousMap
open scoped Classical FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 1600000

lemma fourierCis {T:ℝ}(n:ℤ)(x:ℝ):
    fourier n (x:AddCircle T)=PlanarFourier.cis2pi ((n:ℝ)*x/T):=by
  rw [fourier_coe_apply]
  unfold PlanarFourier.cis2pi
  congr 1
  push_cast
  ring

def circleLift {T:ℝ}[Fact (0<T)](a:ℝ)(f:ℝ→ℂ)
    (hf:Continuous f)(hbc:f a=f (a+T)):ContinuousMap (AddCircle T) ℂ:=
  ⟨AddCircle.liftIco T a f,AddCircle.liftIco_continuous hbc hf.continuousOn⟩

lemma circleLift_apply {T:ℝ}[Fact (0<T)](a:ℝ)(f:ℝ→ℂ)
    (hf:Continuous f)(hbc:f a=f (a+T)){x:ℝ}(hx:x∈Ico a (a+T)):
    circleLift a f hf hbc (x:AddCircle T)=f x:=
  AddCircle.liftIco_coe_apply hx

lemma circleCoeff_integral {T:ℝ}[Fact (0<T)](a:ℝ)(f:ℝ→ℂ)
    (hf:Continuous f)(hbc:f a=f (a+T))(n:ℤ):
    fourierCoeff (circleLift a f hf hbc) n=(T⁻¹:ℝ)•
      ∫x in Ico a (a+T),PlanarFourier.cis2pi (-(n:ℝ)*x/T)*f x:=by
  have hT:0<T:=Fact.out
  rw [fourierCoeff_eq_intervalIntegral _ _ a,intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo,integral_Ico_eq_integral_Ioo,one_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change fourier (-n) (x:AddCircle T) • circleLift a f hf hbc (x:AddCircle T)=_
  rw [circleLift_apply a f hf hbc (Ioo_subset_Ico_self hx),fourierCis]
  simp only [Int.cast_neg,smul_eq_mul]

abbrev CircleL2 (T:ℝ)[Fact (0<T)] := Lp ℂ 2 (@haarAddCircle T ‹Fact (0<T)›)

def liftCircleLp {T:ℝ}[Fact (0<T)](a:ℝ)(f:ℝ→ℂ)
    (hf:Continuous f)(hbc:f a=f (a+T)):CircleL2 T:=
  (circleLift a f hf hbc).toLp 2 haarAddCircle ℂ

lemma liftCircleCoeff {T:ℝ}[Fact (0<T)](a:ℝ)(f:ℝ→ℂ)
    (hf:Continuous f)(hbc:f a=f (a+T))(n:ℤ):
    fourierCoeff (liftCircleLp a f hf hbc) n=(T⁻¹:ℝ)•
      ∫x in Ico a (a+T),PlanarFourier.cis2pi (-(n:ℝ)*x/T)*f x:=by
  unfold liftCircleLp
  rw [fourierCoeff_toLp,circleCoeff_integral]

/-- Bilinear Parseval in a real period cell, obtained by mapping the genuine
Mathlib Fourier Hilbert basis convergent series through a continuous
inner-product functional. No pointwise Fourier series assumption. -/
lemma circleBilinear_hasSum {T:ℝ}[Fact (0<T)](F G:CircleL2 T):
    HasSum (fun n:ℤ=>fourierCoeff F n*inner ℂ G (fourierLp 2 n)) (inner ℂ G F):=by
  have H:=(hasSum_fourier_series_L2 F).mapL (innerSL ℂ G)
  simpa only [innerSL_apply,inner_smul_right,smul_eq_mul] using H

lemma circleL2_inner_coeff {T:ℝ}[Fact (0<T)](F G:CircleL2 T):
    inner ℂ G F=fourierCoeff (fun t:AddCircle T=>star (G t)*F t) 0:=by
  rw [L2.inner_def,fourierCoeff]
  simp only [neg_zero,fourier_zero,one_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [RCLike.inner_apply,starRingEnd_apply]
  exact mul_comm _ _

lemma circleLift_inner {T:ℝ}[Fact (0<T)](a:ℝ)(f g:ℝ→ℂ)
    (hf:Continuous f)(hg:Continuous g)(hfb:f a=f (a+T))(hgb:g a=g (a+T)):
    inner ℂ (liftCircleLp a g hg hgb) (liftCircleLp a f hf hfb)=
      (T⁻¹:ℝ)•∫x in Ico a (a+T),star (g x)*f x:=by
  let F:=circleLift a f hf hfb
  let G:=circleLift a g hg hgb
  let H:=circleLift (T:=T) a (fun x=>star (g x)*f x) (hg.star.mul hf) (by
    change star (g a)*f a=star (g (a+T))*f (a+T)
    rw [hfb,hgb])
  rw [circleL2_inner_coeff]
  have he:fourierCoeff (fun t:AddCircle T=>star (liftCircleLp a g hg hgb t)*liftCircleLp a f hf hfb t) 0=
      fourierCoeff H 0:=by
    rw [fourierCoeff,fourierCoeff]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle F,ContinuousMap.coeFn_toAEEqFun haarAddCircle G] with t htF htG
    rw [show liftCircleLp a g hg hgb t=G t from htG,
      show liftCircleLp a f hf hfb t=F t from htF]
    rfl
  rw [he]
  unfold H
  rw [circleCoeff_integral]
  simp [PlanarFourier.cis2pi]

lemma circleLift_inner_character {T:ℝ}[Fact (0<T)](a:ℝ)(g:ℝ→ℂ)
    (hg:Continuous g)(hgb:g a=g (a+T))(n:ℤ):
    inner ℂ (liftCircleLp a g hg hgb) (fourierLp 2 n)=
      (T⁻¹:ℝ)•∫x in Ico a (a+T),star (g x)*PlanarFourier.cis2pi ((n:ℝ)*x/T):=by
  have hT:0<T:=Fact.out
  rw [L2.inner_def]
  let G:=circleLift a g hg hgb
  have he:(fun t:AddCircle T=>inner ℂ (liftCircleLp a g hg hgb t) (fourierLp 2 n t))
      =ᵐ[haarAddCircle] fun t=>star (G t)*fourier n t:=by
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle G,coeFn_fourierLp 2 n] with t hG hn
    rw [show liftCircleLp a g hg hgb t=G t from hG,hn,RCLike.inner_apply,starRingEnd_apply]
    exact mul_comm _ _
  rw [integral_congr_ae he]
  have H:fourierCoeff (fun t:AddCircle T=>star (G t)*fourier n t) 0=
      (T⁻¹:ℝ)•∫x in Ico a (a+T),star (g x)*PlanarFourier.cis2pi ((n:ℝ)*x/T):=by
    rw [fourierCoeff_eq_intervalIntegral _ _ a,intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo,integral_Ico_eq_integral_Ioo,one_div]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change fourier (-0) (x:AddCircle T) • (star (G (x:AddCircle T))*fourier n (x:AddCircle T))=_
    rw [show G (x:AddCircle T)=g x from circleLift_apply a g hg hgb (Ioo_subset_Ico_self hx),
      neg_zero,fourier_zero,one_smul,fourierCis]
  rw [←H,fourierCoeff]
  simp

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTWavepacketSeries -/

namespace PlanarFourier.OST
open MeasureTheory Set Filter Complex
open scoped Classical FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

def timePacket (ρ:TreeClass)(I:Dyadic)(hI:I.right=classRight ρ)(k:ℤ):MultiTile ρ:=
  ⟨⟨-1-I.scale,k⟩,I,by change -1-I.scale+I.scale=-1;omega,hI⟩
def freqRoot (ρ:TreeClass)(I:Dyadic)(ξ:ℝ):ℝ :=
  modelRoot ρ ((ξ-I.center)/I.len)
def timeLen (I:Dyadic):ℝ:=(2*I.len)⁻¹
lemma timeLen_pos (I:Dyadic):0<timeLen I:=by unfold timeLen;exact inv_pos.mpr (mul_pos (by norm_num) I.len_pos)
lemma timePacket_len (ρ:TreeClass)(I:Dyadic)(hI:I.right=classRight ρ)(k:ℤ):
    (timePacket ρ I hI k).time.len=timeLen I:=by
  have h:=(timePacket ρ I hI k).area
  change _*I.len=1/2 at h
  unfold timeLen
  apply (mul_eq_one_iff_eq_inv₀ (mul_pos (by norm_num:(0:ℝ)<2) I.len_pos).ne').mp
  nlinarith
lemma timePacket_center (ρ:TreeClass)(I:Dyadic)(hI:I.right=classRight ρ)(k:ℤ):
    (timePacket ρ I hI k).time.center=((k:ℝ)+1/2)*timeLen I:=by
  unfold Dyadic.center Dyadic.lo
  rw [timePacket_len]
  change (k:ℝ)*timeLen I+timeLen I/2=_
  ring
lemma freqRoot_smooth (ρ:TreeClass)(I:Dyadic):Continuous (freqRoot ρ I):=
  (modelRoot_smooth ρ).continuous.comp (by fun_prop)
lemma freqRoot_outside {ρ:TreeClass}{I:Dyadic}{ξ:ℝ}
    (h:13/25*I.len≤|ξ-I.center|):freqRoot ρ I ξ=0:=by
  apply modelRoot_outside
  rw [abs_div,abs_of_pos I.len_pos,le_div_iff₀ I.len_pos]
  exact h
lemma freqRoot_period_support {ρ:TreeClass}{I:Dyadic}{ξ:ℝ}
    (h:ξ∉Ico (I.center-I.len) (I.center+I.len)):freqRoot ρ I ξ=0:=by
  apply freqRoot_outside
  by_contra he
  apply h
  have H:=abs_lt.mp (lt_of_not_ge he)
  exact ⟨by linarith [H.1,I.len_pos],by linarith [H.2,I.len_pos]⟩
lemma freqRoot_left (ρ:TreeClass)(I:Dyadic):freqRoot ρ I (I.center-I.len)=0:=by
  apply freqRoot_outside
  rw [show I.center-I.len-I.center= -I.len from by ring,abs_neg,abs_of_pos I.len_pos]
  linarith [I.len_pos]
lemma freqRoot_right (ρ:TreeClass)(I:Dyadic):freqRoot ρ I (I.center+I.len)=0:=by
  apply freqRoot_outside
  rw [show I.center+I.len-I.center= I.len from by ring,abs_of_pos I.len_pos]
  linarith [I.len_pos]
lemma cis_neg_star (x:ℝ):star (PlanarFourier.cis2pi x)=PlanarFourier.cis2pi (-x):=by
  unfold PlanarFourier.cis2pi
  change (starRingEnd ℂ) _=_
  rw [←Complex.exp_conj]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring
lemma cis_continuous : Continuous PlanarFourier.cis2pi:=by unfold PlanarFourier.cis2pi;fun_prop

def spectralInput (h:𝓢(ℝ,ℂ)):TimeL2:=
  ((SchwartzMap.fourierTransformCLE ℂ).symm h).toLp 2 volume

lemma packetCoefficient_integral (h:𝓢(ℝ,ℂ))(ρ:TreeClass)(I:Dyadic)(hI:I.right=classRight ρ)(k:ℤ):
    packetCoefficient (spectralInput h) (timePacket ρ I hI k)=
      (Real.sqrt (timeLen I):ℂ)*
      ∫ξ, h ξ*(freqRoot ρ I ξ:ℂ)*PlanarFourier.cis2pi (((k:ℝ)+1/2)*timeLen I*ξ):=by
  unfold packetCoefficient spectralInput tileVector tileSchwartz
  rw [real_inverse_inner,L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (tileFrequency (timePacket ρ I hI k)) 2 volume,
    SchwartzMap.coeFn_toLp h 2 volume] with ξ hP hH
  rw [hP,hH,RCLike.inner_apply]
  change h ξ*star (tileFourier (timePacket ρ I hI k) ξ)=_
  rw [tileFourier,timePacket_len,timePacket_center,show tileRoot (timePacket ρ I hI k) ξ=freqRoot ρ I ξ from rfl]
  simp only [star_mul,cis_neg_star,Complex.star_def,Complex.conj_ofReal]
  rw [show -(-(((k:ℝ)+1/2)*timeLen I)*ξ)=((k:ℝ)+1/2)*timeLen I*ξ from by ring]
  ring

lemma tilePhysical_integral (ρ:TreeClass)(I:Dyadic)(hI:I.right=classRight ρ)(k:ℤ)(x:ℝ):
    tilePhysical (timePacket ρ I hI k) x=
      (Real.sqrt (timeLen I):ℂ)*
      ∫ξ,(freqRoot ρ I ξ:ℂ)*PlanarFourier.cis2pi ((x-((k:ℝ)+1/2)*timeLen I)*ξ):=by
  unfold tilePhysical tileSchwartz
  rw [SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  have hi:inner ℝ ξ x=ξ*x:=by simp [RCLike.inner_apply,mul_comm]
  rw [hi,smul_eq_mul]
  change PlanarFourier.cis2pi (ξ*x)*tileFourier (timePacket ρ I hI k) ξ=_
  rw [tileFourier,timePacket_len,timePacket_center,show tileRoot (timePacket ρ I hI k) ξ=freqRoot ρ I ξ from rfl]
  have he:(x-((k:ℝ)+1/2)*timeLen I)*ξ=ξ*x+(-(((k:ℝ)+1/2)*timeLen I)*ξ):=by ring
  rw [he,PlanarFourier.cis2pi_add]
  ring

def freqCellValue (h:𝓢(ℝ,ℂ))(ρ:TreeClass)(I:Dyadic)(x:ℝ):ℂ:=
  PlanarFourier.lineInverse (fun ξ=>(freqRoot ρ I ξ:ℂ)^2*h ξ) x

/-- Actual Fourier resolution of a single Whitney frequency window by all
integer translated packets, with exact area 1/2 and half-cell modulation.
Uses L² Fourier series, not a postulated frame expansion. -/
theorem packet_series_actual (h:𝓢(ℝ,ℂ))(ρ:TreeClass)(I:Dyadic)
    (hI:I.right=classRight ρ)(x:ℝ):
    HasSum (fun n:ℤ=>packetCoefficient (spectralInput h) (timePacket ρ I hI (-n))*
      tilePhysical (timePacket ρ I hI (-n)) x) (freqCellValue h ρ I x):=by
  let T:ℝ:=2*I.len
  let L:ℝ:=timeLen I
  let a:ℝ:=I.center-I.len
  have hT:0<T:=by dsimp [T];exact mul_pos (by norm_num) I.len_pos
  letI:Fact (0<T):=⟨hT⟩
  have hL:0<L:=timeLen_pos I
  have harea:L=T⁻¹:=rfl
  let root:ℝ→ℂ:=fun ξ=>(freqRoot ρ I ξ:ℂ)
  let F:ℝ→ℂ:=fun ξ=>h ξ*root ξ*PlanarFourier.cis2pi (L/2*ξ)
  let G:ℝ→ℂ:=fun ξ=>root ξ*PlanarFourier.cis2pi (-(x-L/2)*ξ)
  have hr:Continuous root:=Complex.continuous_ofReal.comp (freqRoot_smooth ρ I)
  have hF:Continuous F:=(h.continuous.mul hr).mul (cis_continuous.comp (by fun_prop))
  have hG:Continuous G:=hr.mul (cis_continuous.comp (by fun_prop))
  have hends:root a=0∧root (a+T)=0:=by
    unfold root a T
    rw [freqRoot_left,Complex.ofReal_zero,show I.center-I.len+2*I.len=I.center+I.len from by ring,
      freqRoot_right,Complex.ofReal_zero]
    exact ⟨rfl,rfl⟩
  have hFb:F a=F (a+T):=by simp [F,hends.1,hends.2]
  have hGb:G a=G (a+T):=by simp [G,hends.1,hends.2]
  let f:=liftCircleLp a F hF hFb
  let g:=liftCircleLp a G hG hGb
  have hout:∀ξ∉Ico a (a+T),root ξ=0:=by
    intro ξ hξ
    apply Complex.ofReal_eq_zero.mpr (freqRoot_period_support (I:=I) (ρ:=ρ) ?_)
    simpa [a,T,show I.center-I.len+2*I.len=I.center+I.len from by ring] using hξ
  have hinner:inner ℂ g f=(L:ℂ)*freqCellValue h ρ I x:=by
    rw [show inner ℂ g f=inner ℂ (liftCircleLp a G hG hGb) (liftCircleLp a F hF hFb) from rfl,
      circleLift_inner]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ=>by simp [G,F,hout ξ hξ])]
    unfold freqCellValue PlanarFourier.lineInverse
    rw [←harea,Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold G F root
    simp only [star_mul,cis_neg_star,Complex.star_def,Complex.conj_ofReal]
    rw [show -(-(x-L/2)*ξ)=(x-L/2)*ξ from by ring]
    have H:ξ*x=(x-L/2)*ξ+L/2*ξ:=by ring
    rw [H,PlanarFourier.cis2pi_add]
    ring
  have hCoeff (n:ℤ):fourierCoeff f n=(Real.sqrt L:ℂ)*
      packetCoefficient (spectralInput h) (timePacket ρ I hI (-n)):=by
    rw [show fourierCoeff f n=fourierCoeff (liftCircleLp a F hF hFb) n from rfl,
      liftCircleCoeff,packetCoefficient_integral,show timeLen I=L from rfl]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ=>by simp [F,hout ξ hξ]),←mul_assoc,
      ←Complex.ofReal_mul,Real.mul_self_sqrt hL.le,←harea,Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold F
    have H:-(n:ℝ)*ξ/T+L/2*ξ=(((-n:ℤ):ℝ)+1/2)*L*ξ:=by
      rw [harea,Int.cast_neg];ring
    rw [←H,PlanarFourier.cis2pi_add]
    ring
  have hChar (n:ℤ):inner ℂ g (fourierLp 2 n)=(Real.sqrt L:ℂ)*
      tilePhysical (timePacket ρ I hI (-n)) x:=by
    rw [show inner ℂ g (fourierLp 2 n)=inner ℂ (liftCircleLp a G hG hGb) (fourierLp 2 n) from rfl,
      circleLift_inner_character,tilePhysical_integral,show timeLen I=L from rfl]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ=>by simp [G,hout ξ hξ]),←mul_assoc,
      ←Complex.ofReal_mul,Real.mul_self_sqrt hL.le,←harea,Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold G root
    simp only [star_mul,cis_neg_star,Complex.star_def,Complex.conj_ofReal]
    have H: -(-(x-L/2)*ξ)+(n:ℝ)*ξ/T=(x-(((-n:ℤ):ℝ)+1/2)*L)*ξ:=by
      rw [harea,Int.cast_neg];ring
    rw [←H,PlanarFourier.cis2pi_add]
    ring
  have H:=circleBilinear_hasSum f g
  simp_rw [hCoeff,hChar] at H
  rw [hinner] at H
  have he:∀n:ℤ,(Real.sqrt L:ℂ)*packetCoefficient (spectralInput h) (timePacket ρ I hI (-n))*
      ((Real.sqrt L:ℂ)*tilePhysical (timePacket ρ I hI (-n)) x)=
      (L:ℂ)*(packetCoefficient (spectralInput h) (timePacket ρ I hI (-n))*
      tilePhysical (timePacket ρ I hI (-n)) x):=by
    intro n
    have hs:(Real.sqrt L:ℂ)*(Real.sqrt L:ℂ)=(L:ℂ):=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt hL.le]
    calc
      _=((Real.sqrt L:ℂ)*(Real.sqrt L:ℂ))*(packetCoefficient (spectralInput h) (timePacket ρ I hI (-n))*
        tilePhysical (timePacket ρ I hI (-n)) x):=by ring
      _=_:=by rw [hs]
  simp_rw [he] at H
  exact (hasSum_mul_left_iff (Complex.ofReal_ne_zero.mpr hL.ne')).mp H

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTSpectralFrequencyLimit -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical Topology SchwartzMap ENNReal BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2400000

def frequencyBox (M:ℕ):Finset Dyadic:=
  (Finset.Icc (-(M:ℤ)) (M:ℤ) ×ˢ Finset.Icc (-(M:ℤ)) (M:ℤ)).image (fun p=>⟨p.1,p.2⟩)
lemma frequencyBox_mem (M:ℕ)(I:Dyadic):I∈frequencyBox M↔
    |I.scale|≤ (M:ℤ)∧|I.index|≤ (M:ℤ):=by
  unfold frequencyBox
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h
    rcases mem_product.mp hp with ⟨hp,hq⟩
    exact ⟨abs_le.mpr (mem_Icc.mp hp),abs_le.mpr (mem_Icc.mp hq)⟩
  · rintro ⟨h1,h2⟩
    exact mem_image.mpr ⟨ (I.scale,I.index),mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h1),mem_Icc.mpr (abs_le.mp h2)⟩,by cases I;rfl⟩
lemma frequencyBox_mono :Monotone frequencyBox:=by
  intro M K hMK I hI
  rw [frequencyBox_mem] at hI ⊢
  exact ⟨hI.1.trans (by exact_mod_cast hMK),hI.2.trans (by exact_mod_cast hMK)⟩
lemma frequencyBox_exhaust (I:Dyadic):∀ᶠM:ℕ in atTop,I∈frequencyBox M:=by
  refine eventually_atTop.mpr ⟨max I.scale.natAbs I.index.natAbs,fun M hM=>?_⟩
  rw [frequencyBox_mem]
  constructor
  · have H:I.scale.natAbs≤M:=(le_max_left ..).trans hM
    rw [←Int.natCast_natAbs]
    exact_mod_cast H
  · have H:I.index.natAbs≤M:=(le_max_right ..).trans hM
    rw [←Int.natCast_natAbs]
    exact_mod_cast H

def rawClassWeight (ρ:TreeClass)(I:Dyadic)(u:ℝ):ℝ:=
  (rawModelRoot ρ ((u-I.center)/I.len))^2
def truncatedWhitneyWeight (a b:ℝ)(M:ℕ)(u:ℝ):ℝ:=
  ∑I∈frequencyBox M,∑ρ:TreeClass,if classSelector ρ I a b then rawClassWeight ρ I u else 0

lemma truncatedWhitney_equiv {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(M:ℕ)(u:ℝ):
    truncatedWhitneyWeight a b M u=∑'I:WhitneyIndex a b,
      if I.1∈frequencyBox M then whitneyWeight ha hb I u else 0:=by
  let F:Finset Dyadic:=(frequencyBox M).filter (whitneyCell a b)
  have hI:∀I:Dyadic,(∑ρ:TreeClass,if classSelector ρ I a b then rawClassWeight ρ I u else 0)=
      if h:whitneyCell a b I then whitneyWeight ha hb ⟨I,h⟩ u else 0:=by
    intro I
    by_cases h:whitneyCell a b I
    · rw [dif_pos h]
      let J:WhitneyIndex a b:=⟨I,h⟩
      let ρ:=whitneyClass ha hb J
      have H:classSelector ρ I a b:=whitneyClass_spec ha hb J
      rw [Finset.sum_eq_single ρ]
      · rw [if_pos H];rfl
      · intro σ _ hs
        have hh:¬classSelector σ I a b:=fun hσ=>hs
          (((whitney_class_partition ha hb I).mp h).unique hσ H)
        rw [if_neg hh]
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero (fun ρ _=>?_ )
      rw [if_neg (fun hρ=>h ((whitney_class_partition ha hb I).mpr
        ⟨ρ,hρ,fun σ hσ=>gapSelector_unique I _ _ (classSelector_gap σ I a b |>.mp hσ) (classSelector_gap ρ I a b |>.mp hρ)⟩))]
  unfold truncatedWhitneyWeight
  simp_rw [hI]
  let G:Finset (WhitneyIndex a b):=F.attach.image (fun I=>⟨I.1,(mem_filter.mp I.2).2⟩)
  have hmem:∀I:WhitneyIndex a b,I∈G↔I.1∈frequencyBox M:=by
    intro I
    constructor
    · intro h
      obtain ⟨J,hJ,he⟩:=mem_image.mp h
      rw [←he];exact (mem_filter.mp J.2).1
    · intro h
      exact mem_image.mpr ⟨⟨I.1,mem_filter.mpr ⟨h,I.2⟩⟩,mem_attach _ _,by simp⟩
  rw [tsum_eq_sum (s:=G) (fun I hI=>if_neg (fun h=>hI ((hmem I).mpr h)))]
  have hg:∀I∈G,(if I.1∈frequencyBox M then whitneyWeight ha hb I u else 0)=whitneyWeight ha hb I u:=
    fun I hI=>if_pos ((hmem I).mp hI)
  rw [Finset.sum_congr rfl hg]
  unfold G
  have hInject: Set.InjOn
      (fun I:{x:Dyadic//x∈F} => (⟨I.1,(mem_filter.mp I.2).2⟩:WhitneyIndex a b))
      (↑F.attach:Set {x:Dyadic//x∈F}):=by
    intro I hI J hJ hij
    apply Subtype.ext
    exact congrArg (fun u:WhitneyIndex a b=>u.1) hij
  rw [Finset.sum_image hInject]
  let v:Dyadic→ℝ:=fun I=>if h:whitneyCell a b I then whitneyWeight ha hb ⟨I,h⟩ u else 0
  change ∑I∈frequencyBox M,v I=∑I∈F.attach,whitneyWeight ha hb ⟨I.1,(mem_filter.mp I.2).2⟩ u
  calc
    _=∑I∈F,v I:=by
      unfold F
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hi
      by_cases h:whitneyCell a b I <;> simp [v,h]
    _=∑I∈F.attach,v I.1:=(Finset.sum_attach F v).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro I hi
      unfold v
      rw [dif_pos (mem_filter.mp I.2).2]

lemma truncatedWhitney_bounds {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(M:ℕ)(u:ℝ):
    0≤truncatedWhitneyWeight a b M u∧truncatedWhitneyWeight a b M u≤1:=by
  rw [truncatedWhitney_equiv ha hb]
  have hSum:=actual_whitney_weight_sum ha hb u
  let v:=fun I:WhitneyIndex a b=>if I.1∈frequencyBox M then whitneyWeight ha hb I u else 0
  have hpos:∀I,0≤v I:=by
    intro I
    unfold v
    split_ifs
    · exact whitneyWeight_nonneg ha hb I u
    · exact le_rfl
  have hle:∀I,v I≤whitneyWeight ha hb I u:=by
    intro I
    unfold v
    split_ifs
    · exact le_rfl
    · exact whitneyWeight_nonneg ha hb I u
  have hs:Summable v:=hSum.summable.of_nonneg_of_le hpos hle
  refine ⟨tsum_nonneg hpos,?_⟩
  exact (tsum_le_tsum hle hs hSum.summable).trans
    (by rw [hSum.tsum_eq];split_ifs <;> norm_num)

lemma truncatedWhitney_tendsto {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(u:ℝ):
    Tendsto (fun M:ℕ=>truncatedWhitneyWeight a b M u) atTop (𝓝 (if u∈Ioo a b then 1 else 0)):=by
  let g:=fun I:WhitneyIndex a b=>whitneyWeight ha hb I u
  have hs:=actual_whitney_weight_sum ha hb u
  have H:∀M, (fun I:WhitneyIndex a b=>if I.1∈frequencyBox M then g I else 0)≤g:=fun M I=>by
    change (if I.1∈frequencyBox M then g I else 0)≤g I
    split_ifs
    · exact le_rfl
    · exact whitneyWeight_nonneg ha hb I u
  have ht:∀I:WhitneyIndex a b,Tendsto (fun M:ℕ=>if I.1∈frequencyBox M then g I else 0) atTop (𝓝 (g I)):=fun I=>
    tendsto_const_nhds.congr' ((frequencyBox_exhaust I.1).mono (fun M h=>by simp [h]))
  have H':Tendsto (fun M:ℕ=>∑'I:WhitneyIndex a b,if I.1∈frequencyBox M then g I else 0) atTop
      (𝓝 (∑'I:WhitneyIndex a b,g I)):=by
    apply tendsto_tsum_of_dominated_convergence (g:=g) (bound:=g) hs.summable ht
    exact Eventually.of_forall (fun M I=>by
      change ‖(if I.1∈frequencyBox M then g I else 0)‖≤g I
      rw [Real.norm_eq_abs,abs_of_nonneg (by split_ifs <;> (first | exact whitneyWeight_nonneg ha hb I u | positivity))]
      exact H M I)
  change Tendsto (fun M:ℕ=>∑'I:WhitneyIndex a b,
    if I.1∈frequencyBox M then whitneyWeight ha hb I u else 0) atTop
    (𝓝 (∑'I:WhitneyIndex a b,whitneyWeight ha hb I u)) at H'
  simp_rw [←truncatedWhitney_equiv ha hb] at H' 
  rw [hs.tsum_eq] at H'
  exact H'

/-- Dominated passage from the finite smooth frequency windows to
the actual sharp interval Fourier integral, for every off-grid pair. -/
lemma actual_frequency_limit (h:𝓢(ℝ,ℂ)){a b:ℝ}
    (ha:OffDyadic a)(hb:OffDyadic b)(x:ℝ):
    Tendsto (fun M:ℕ=>PlanarFourier.lineInverse
      (fun u=>(truncatedWhitneyWeight a b M u:ℂ)*h u) x)
      atTop (𝓝 (∫u in Ioo a b,PlanarFourier.cis2pi (u*x)*h u)):=by
  unfold PlanarFourier.lineInverse
  rw [←integral_indicator measurableSet_Ioo]
  apply tendsto_integral_of_dominated_convergence (bound:=fun u=>‖h u‖)
  · intro M
    unfold truncatedWhitneyWeight rawClassWeight
    simpa only [mul_assoc] using (show Continuous (fun u:ℝ=>PlanarFourier.cis2pi (u*x)*
      (↑ (∑I∈frequencyBox M,∑ρ:TreeClass,if classSelector ρ I a b then
        (rawModelRoot ρ ((u-I.center)/I.len))^2 else 0):ℂ)*h u) from by
          apply ((cis_continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp ?_)).mul h.continuous
          exact continuous_finset_sum _ (fun I _=>continuous_finset_sum _ (fun ρ _=>by
            by_cases hh:classSelector ρ I a b
            · simp only [if_pos hh]
              exact ((rawModelRoot_smooth ρ).continuous.comp (by fun_prop)).pow 2
            · simp only [if_neg hh]
              exact continuous_const))).aestronglyMeasurable
  · exact h.integrable.norm
  · intro M
    exact Eventually.of_forall (fun u=>by
      have H:=truncatedWhitney_bounds ha hb M u
      simp [norm_mul,PlanarFourier.cis2pi_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right H.2 (norm_nonneg (h u)))
  · exact Eventually.of_forall (fun u=>by
      have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (truncatedWhitney_tendsto ha hb u)
      have H':Tendsto (fun M:ℕ=>PlanarFourier.cis2pi (u*x)*(truncatedWhitneyWeight a b M u:ℂ)*h u)
          atTop (𝓝 (PlanarFourier.cis2pi (u*x)*((if u∈Ioo a b then (1:ℝ) else 0):ℂ)*h u)):=
        by
          have E:=((tendsto_const_nhds (x:=PlanarFourier.cis2pi (u*x))).mul H).mul
            (tendsto_const_nhds (x:=h u))
          simpa only [Function.comp_def,apply_ite,Complex.ofReal_zero,Complex.ofReal_one] using E
      by_cases hu:u∈Ioo a b <;>simpa [hu,Set.indicator_of_mem,Set.indicator_of_notMem,mul_assoc] using H')

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.fourierCis
#print axioms PlanarFourier.OST.circleLift_apply
#print axioms PlanarFourier.OST.circleCoeff_integral
#print axioms PlanarFourier.OST.liftCircleCoeff
#print axioms PlanarFourier.OST.circleBilinear_hasSum
#print axioms PlanarFourier.OST.circleL2_inner_coeff
#print axioms PlanarFourier.OST.circleLift_inner
#print axioms PlanarFourier.OST.circleLift_inner_character
#print axioms PlanarFourier.OST.timeLen_pos
#print axioms PlanarFourier.OST.timePacket_len
#print axioms PlanarFourier.OST.timePacket_center
#print axioms PlanarFourier.OST.freqRoot_smooth
#print axioms PlanarFourier.OST.freqRoot_outside
#print axioms PlanarFourier.OST.freqRoot_period_support
#print axioms PlanarFourier.OST.freqRoot_left
#print axioms PlanarFourier.OST.freqRoot_right
#print axioms PlanarFourier.OST.cis_neg_star
#print axioms PlanarFourier.OST.cis_continuous
#print axioms PlanarFourier.OST.packetCoefficient_integral
#print axioms PlanarFourier.OST.tilePhysical_integral
#print axioms PlanarFourier.OST.packet_series_actual
#print axioms PlanarFourier.OST.frequencyBox_mem
#print axioms PlanarFourier.OST.frequencyBox_mono
#print axioms PlanarFourier.OST.frequencyBox_exhaust
#print axioms PlanarFourier.OST.truncatedWhitney_equiv
#print axioms PlanarFourier.OST.truncatedWhitney_bounds
#print axioms PlanarFourier.OST.truncatedWhitney_tendsto
#print axioms PlanarFourier.OST.actual_frequency_limit
