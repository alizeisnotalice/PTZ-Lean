import PlanarFourier.OSTSpectralFrequencyLimit
import Mathlib.Data.ZMod.Basic
import PlanarFourier.OSTTreeGeometry
import PlanarFourier.OSTShortL1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import PlanarFourier.OSTSpectralBlockBounds
import PlanarFourier.OSTTimeWeightIntegral
import Mathlib.Data.Complex.BigOperators
import Mathlib.RingTheory.Int.Basic

set_option maxRecDepth 4096

/- Canonical consolidated source component: PlanarFourier.OSTOffGridCutoffs -/


namespace PlanarFourier.OST
open Set MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

def offGridRound (n:ℕ)(z:ℤ):ℝ:=((z:ℝ)+1/3)/(2:ℝ)^n

lemma offGridRound_offDyadic (n:ℕ)(z:ℤ):OffDyadic (offGridRound n z):=by
  intro J h
  unfold offGridRound Dyadic.lo Dyadic.len at h
  have hpow:((2:ℝ)^J.scale)*((2:ℝ)^n)=(2:ℝ)^(J.scale+(n:ℤ)):=by rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast]
  have H:(3*(z:ℝ)+1)=3*(J.index:ℝ)*(2:ℝ)^(J.scale+(n:ℤ)):=by
    have H:((z:ℝ)+1/3)=(J.index:ℝ)*(2:ℝ)^J.scale*(2:ℝ)^n:=(div_eq_iff (by positivity:(2:ℝ)^n≠0)).mp h
    rw [mul_assoc,hpow] at H
    linarith
  by_cases hpos:0≤J.scale+(n:ℤ)
  · let m:ℕ:=(J.scale+(n:ℤ)).toNat
    have hm:(m:ℤ)=J.scale+(n:ℤ):=Int.toNat_of_nonneg hpos
    rw [←hm,zpow_natCast] at H
    have H':3*z+1=3*J.index*(2:ℤ)^m:=by exact_mod_cast H
    rw [mul_assoc] at H'
    omega
  · let m:ℕ:=(-(J.scale+(n:ℤ))).toNat
    have hm:(m:ℤ)=-(J.scale+(n:ℤ)):=Int.toNat_of_nonneg (by omega)
    rw [show J.scale+(n:ℤ)=-(m:ℤ) from by rw [hm];ring,zpow_neg,zpow_natCast] at H
    have H':(3*(z:ℝ)+1)*(2:ℝ)^m=3*(J.index:ℝ):=by
      field_simp at H ⊢
      linarith
    have H'':(3*z+1)*(2:ℤ)^m=3*J.index:=by exact_mod_cast H'
    have hD:((3:ℕ):ℤ)∣(3*z+1)*(2:ℤ)^m:=⟨J.index,H''⟩
    have hp:Nat.Prime 3:=by decide
    rcases Int.Prime.dvd_mul' hp hD with h1|h2
    · change (3:ℤ)∣3*z+1 at h1
      omega
    · have h3:=Int.Prime.dvd_pow' hp h2
      norm_num at h3

def roundedCutoffs {N:ℕ}(n:ℕ)(ξ:Fin (N+1)→ℝ→ℝ)(i:Fin (N+1))(x:ℝ):ℝ:=
  offGridRound n (⌊ (2:ℝ)^n*ξ i x⌋+(i.val:ℤ))
lemma roundedCutoffs_offDyadic {N:ℕ}(n:ℕ)(ξ:Fin (N+1)→ℝ→ℝ)(i:Fin (N+1))(x:ℝ):
    OffDyadic (roundedCutoffs n ξ i x):=offGridRound_offDyadic n _
lemma roundedCutoffs_measurable {N:ℕ}(n:ℕ){ξ:Fin (N+1)→ℝ→ℝ}(hξ:∀i,Measurable (ξ i))(i:Fin (N+1)):
    Measurable (roundedCutoffs n ξ i):=by
  unfold roundedCutoffs offGridRound
  have H:Measurable (fun x=>⌊ (2:ℝ)^n*ξ i x⌋+(i.val:ℤ)):=
    (Int.measurable_floor.comp ((hξ i).const_mul _)).add_const _
  exact (((measurable_of_countable (fun z:ℤ=>(z:ℝ))).comp H).add_const _).div_const _
lemma roundedCutoffs_strict {N:ℕ}(n:ℕ){ξ:Fin (N+1)→ℝ→ℝ}{x:ℝ}
    (hξ:StrictMono (fun i=>ξ i x)):StrictMono (fun i=>roundedCutoffs n ξ i x):=by
  intro i j hij
  unfold roundedCutoffs offGridRound
  apply (div_lt_div_iff_of_pos_right (by positivity:(0:ℝ)<2^n)).mpr
  push_cast
  have H:⌊ (2:ℝ)^n*ξ i x⌋≤⌊ (2:ℝ)^n*ξ j x⌋:=Int.floor_mono
    (mul_le_mul_of_nonneg_left (hξ.monotone hij.le) (by positivity))
  have H':(⌊ (2:ℝ)^n*ξ i x⌋:ℝ)≤⌊ (2:ℝ)^n*ξ j x⌋:=by exact_mod_cast H
  have hI:(i.val:ℝ)<j.val:=by exact_mod_cast hij
  linarith
lemma roundedCutoffs_error {N:ℕ}(n:ℕ)(ξ:Fin (N+1)→ℝ→ℝ)(i:Fin (N+1))(x:ℝ):
    |roundedCutoffs n ξ i x-ξ i x|≤((N:ℝ)+1)/(2:ℝ)^n:=by
  let a:ℝ:=(2:ℝ)^n*ξ i x
  have hL:0<(2:ℝ)^n:=by positivity
  have h1:=Int.floor_le a
  have h2:=Int.lt_floor_add_one a
  have hI:(i.val:ℝ)≤N:=by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  unfold roundedCutoffs offGridRound
  push_cast
  have H:((⌊ (2:ℝ)^n*ξ i x⌋:ℝ)+(i.val:ℝ)+1/3)/(2:ℝ)^n-ξ i x=
      ((⌊a⌋:ℝ)-a+(i.val:ℝ)+1/3)/(2:ℝ)^n:=by unfold a;field_simp [hL.ne'];ring
  rw [H,abs_div,abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  exact abs_le.mpr ⟨by linarith [h2,Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) N],
    by linarith [h1,hI]⟩
lemma roundedCutoffs_tendsto {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(i:Fin (N+1))(x:ℝ):
    Tendsto (fun n:ℕ=>roundedCutoffs n ξ i x) atTop (𝓝 (ξ i x)):=by
  have H:Tendsto (fun n:ℕ=>((N:ℝ)+1)*(1/2:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤ (1/2:ℝ)) (by norm_num)).const_mul ((N:ℝ)+1)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun n=>?_ ) H
  rw [Real.dist_eq]
  exact (roundedCutoffs_error n ξ i x).trans_eq (by rw [div_eq_mul_inv,←inv_pow];norm_num)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFiniteModelColor -/

namespace PlanarFourier.OST
open Set Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def separationColor {ρ:TreeClass}(P:MultiTile ρ):Fin 6×Fin 13:=
  (⟨ (P.freq.scale%6).toNat,by have H:=Int.emod_lt_of_pos P.freq.scale (by norm_num: (0:ℤ)<6);omega⟩,
   ⟨ (P.freq.index%13).toNat,by have H:=Int.emod_lt_of_pos P.freq.index (by norm_num:(0:ℤ)<13);omega⟩)

lemma separationColor_scale {ρ:TreeClass}{P Q:MultiTile ρ}(h:separationColor P=separationColor Q):
    P.freq.scale%6=Q.freq.scale%6:=by
  have H:=congrArg (fun p:Fin 6×Fin 13=>p.1.val) h
  change (P.freq.scale%6).toNat=(Q.freq.scale%6).toNat at H
  have hP:=Int.emod_nonneg P.freq.scale (by norm_num:(6:ℤ)≠0)
  have hQ:=Int.emod_nonneg Q.freq.scale (by norm_num:(6:ℤ)≠0)
  omega
lemma separationColor_index {ρ:TreeClass}{P Q:MultiTile ρ}(h:separationColor P=separationColor Q):
    P.freq.index%13=Q.freq.index%13:=by
  have H:=congrArg (fun p:Fin 6×Fin 13=>p.2.val) h
  change (P.freq.index%13).toNat=(Q.freq.index%13).toNat at H
  have hP:=Int.emod_nonneg P.freq.index (by norm_num:(13:ℤ)≠0)
  have hQ:=Int.emod_nonneg Q.freq.index (by norm_num:(13:ℤ)≠0)
  omega

/-- Literal frequency separation (15)-(16) is obtained by 78 fixed
classes, not a separate hypothesis on the original finite model. -/
theorem separated_color_fiber {ρ:TreeClass}(S:Finset (MultiTile ρ))(k:Fin 6×Fin 13):
    separated (S.filter (fun P=>separationColor P=k)):=by
  intro P hp Q hq
  have hcolor:separationColor P=separationColor Q:=(mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have hs:=separationColor_scale hcolor
  have hi:=separationColor_index hcolor
  constructor
  · intro hL
    have hlt:Q.freq.scale<P.freq.scale:=(zpow_lt_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp hL
    have hgap:Q.freq.scale+6≤P.freq.scale:=by omega
    have hh:(2:ℝ)^(Q.freq.scale+6)≤ (2:ℝ)^P.freq.scale:=
      (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr hgap
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),show (2:ℝ)^(6:ℤ)=64 by norm_num] at hh
    change Q.freq.len*64≤P.freq.len at hh
    linarith [P.freq.len_pos]
  · intro he hInter
    have hscale:P.freq.scale=Q.freq.scale:=le_antisymm
      ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp he.ge)
      ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp he.le) -- he is Q.len=P.len
    obtain ⟨x,hP,hQ⟩:=hInter
    change P.freq.center-12*P.freq.len/2≤x∧x<P.freq.center+12*P.freq.len/2 at hP
    change Q.freq.center-12*Q.freq.len/2≤x∧x<Q.freq.center+12*Q.freq.len/2 at hQ
    unfold Dyadic.center Dyadic.lo at hP hQ
    rw [he] at hQ
    have hL:=P.freq.len_pos
    have h1:(P.freq.index:ℝ)-(Q.freq.index:ℝ)<12:=by
      have H:=show (P.freq.index:ℝ)*P.freq.len-(Q.freq.index:ℝ)*P.freq.len<12*P.freq.len from by linarith [hP.1,hQ.2]
      exact (mul_lt_mul_right hL).mp (by rw [sub_mul];exact H)
    have h2:(Q.freq.index:ℝ)-(P.freq.index:ℝ)<12:=by
      have H:=show (Q.freq.index:ℝ)*P.freq.len-(P.freq.index:ℝ)*P.freq.len<12*P.freq.len from by linarith [hQ.1,hP.2]
      exact (mul_lt_mul_right hL).mp (by rw [sub_mul];exact H)
    have hpq:P.freq.index=Q.freq.index:=by
      have H1:P.freq.index-Q.freq.index<12:=by exact_mod_cast h1
      have H2:Q.freq.index-P.freq.index<12:=by exact_mod_cast h2
      omega
    exact congrArg₂ Dyadic.mk hscale hpq
end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFullFiniteModel -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- Same actual target as the proved separated finite model in
§§4–7, stated here solely as an explicit intermediate interface. -/
def ActualSeparatedModelL2 (q r:ℝ):Prop:=
  ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀N:ℕ,∀S:Finset (MultiTile ρ),∀M k:ℤ,
    separated S→ (∀P∈S,P.bounded M)→ (∀P∈S,k≤P.time.scale)→
    ∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    (∀x,∑i:Fin N,‖a i x‖^q≤1)→∀f:TimeL2,
    (∫⁻x,ENNReal.ofReal (‖tileOutput S ξ a (packetCoefficient f) x‖^2))≤ENNReal.ofReal (C^2*‖f‖^2)

def ActualFullModelL2 (q r:ℝ):Prop:=
  ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀N:ℕ,∀S:Finset (MultiTile ρ),∀M k:ℤ,
    (∀P∈S,P.bounded M)→ (∀P∈S,k≤P.time.scale)→
    ∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    (∀x,∑i:Fin N,‖a i x‖^q≤1)→∀f:TimeL2,
    (∫⁻x,ENNReal.ofReal (‖tileOutput S ξ a (packetCoefficient f) x‖^2))≤ENNReal.ofReal (C^2*‖f‖^2)

lemma color_model_output {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):
    tileOutput S ξ a c x=∑k:Fin 6×Fin 13,tileOutput (S.filter (fun P=>separationColor P=k)) ξ a c x:=by
  unfold tileOutput
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun P _=>mem_univ (separationColor P)) _

theorem full_model_from_separated {q r:ℝ}(h:ActualSeparatedModelL2 q r):ActualFullModelL2 q r:=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨78*C,by positivity,?_⟩
  intro ρ N S M k hM hk ξ a hξ ha hm hb f
  let G:=fun i:Fin 6×Fin 13=>S.filter (fun P=>separationColor P=i)
  let g:=fun i:Fin 6×Fin 13=>tileOutput (G i) ξ a (packetCoefficient f)
  have hG:∀i,G i⊆S:=fun i P hP=>(mem_filter.mp hP).1
  have hsep:∀i,separated (G i):=separated_color_fiber S
  have hE:∀i,(∫⁻x,ENNReal.ofReal (‖g i x‖^2))≤ENNReal.ofReal (C^2*‖f‖^2):=
    fun i=>H ρ N (G i) M k (hsep i) (fun P hP=>hM P (hG i hP)) (fun P hP=>hk P (hG i hP))
      ξ a hξ ha hm hb f
  have hpt:∀x,ENNReal.ofReal (‖tileOutput S ξ a (packetCoefficient f) x‖^2)≤
      ENNReal.ofReal 78*∑i:Fin 6×Fin 13,ENNReal.ofReal (‖g i x‖^2):=by
    intro x
    rw [color_model_output,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),
      ←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have H0:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ:Finset (Fin 6×Fin 13))
      (fun i=>g i x)) 2
    refine H0.trans ?_
    have H1:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin 6×Fin 13))
      (fun i=>‖g i x‖) (fun _=>1:Fin 6×Fin 13→ℝ)
    simpa [Fintype.card_prod,mul_comm] using H1
  refine (lintegral_mono hpt).trans ?_
  let F:Fin 6×Fin 13→ℝ→ℝ≥0∞:=fun i x=>ENNReal.ofReal (‖g i x‖^2)
  have hFm:∀i,Measurable (F i):=fun i=>ENNReal.measurable_ofReal.comp
    ((tileOutput_measurable (G i) ξ a (packetCoefficient f) hξ ha).norm.pow_const 2)
  change (∫⁻x,ENNReal.ofReal 78*∑i:Fin 6×Fin 13,F i x)≤_
  rw [lintegral_const_mul _ (f:=fun x=>∑i:Fin 6×Fin 13,F i x)
      (Finset.measurable_sum _ (fun i _=>hFm i)),
    lintegral_finset_sum _ (f:=F) (fun i _=>hFm i)]
  refine (mul_le_mul_left' (Finset.sum_le_sum (fun i _=>hE i)) _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp [Fintype.card_prod] <;> ring

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFiniteModelBounds -/


namespace PlanarFourier.OST
open Set Finset Filter MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

lemma finite_tiles_bounds {ρ:TreeClass}(S:Finset (MultiTile ρ)):
    ∃ M k:ℤ,(∀P∈S,P.bounded M)∧∀P∈S,k≤P.time.scale:=by
  by_cases hS:S.Nonempty
  · let b:=fun P:MultiTile ρ=>|P.time.lo|+|P.time.hi|+|P.freq.lo|+|P.freq.hi|
    obtain ⟨P,hP,hmax⟩:=Finset.exists_max_image S b hS
    obtain ⟨Q,hQ,hmin⟩:=Finset.exists_min_image S (fun P=>P.time.scale) hS
    obtain ⟨M,hM⟩:∃M:ℕ,b P<(2:ℝ)^M:=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).eventually_gt_atTop (b P)).exists
    refine ⟨M,Q.time.scale,?_,hmin⟩
    intro R hR
    have H:=hmax R hR
    unfold b at H hM
    unfold MultiTile.bounded Dyadic.bounded
    rw [zpow_natCast]
    exact ⟨⟨by linarith [neg_abs_le R.time.lo,abs_nonneg R.time.hi,abs_nonneg R.freq.lo,abs_nonneg R.freq.hi],
      by linarith [le_abs_self R.time.hi,abs_nonneg R.time.lo,abs_nonneg R.freq.lo,abs_nonneg R.freq.hi]⟩,
      ⟨by linarith [neg_abs_le R.freq.lo,abs_nonneg R.time.lo,abs_nonneg R.time.hi,abs_nonneg R.freq.hi],
      by linarith [le_abs_self R.freq.hi,abs_nonneg R.time.lo,abs_nonneg R.time.hi,abs_nonneg R.freq.lo]⟩⟩
  · exact ⟨0,0,fun P hp=>False.elim (hS ⟨P,hp⟩),fun P hp=>False.elim (hS ⟨P,hp⟩)⟩

theorem actual_full_model_any_finite {q r:ℝ}(h:ActualFullModelL2 q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀N:ℕ,∀S:Finset (MultiTile ρ),
    ∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
      (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
      (∀x,∑i:Fin N,‖a i x‖^q≤1)→∀f:TimeL2,
    (∫⁻x,ENNReal.ofReal (‖tileOutput S ξ a (packetCoefficient f) x‖^2))≤ENNReal.ofReal (C^2*‖f‖^2):=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨C,hC,?_⟩
  intro ρ N S ξ a hξ ha hm hb f
  obtain ⟨M,k,hM,hk⟩:=finite_tiles_bounds S
  exact H ρ N S M k hM hk ξ a hξ ha hm hb f

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTReflectedClass -/



namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma reflect_right_exact (I:Dyadic):I.reflect.right= !I.right:=by
  unfold Dyadic.reflect Dyadic.right
  have h0:=Int.emod_nonneg I.index (by norm_num:(2:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos I.index (by norm_num:0<(2:ℤ))
  by_cases H:I.index%2=1
  · simp [H];omega
  · simp [H];omega

lemma reflect_translate_exact (I:Dyadic)(k:ℤ):(I.translate k).reflect=I.reflect.translate (-k):=by
  change Dyadic.mk I.scale (-(I.index+k)-1)=Dyadic.mk I.scale (-I.index-1+ -k)
  exact congrArg (Dyadic.mk I.scale) (by ring)

lemma reflected_cell_member {I:Dyadic}{u:ℝ}(hu:OffDyadic u):
    -u∈I.reflect.cell↔u∈I.cell:=by
  have hLo:=hu I
  have hHi:u≠I.hi:=by
    have h:=hu (I.translate 1)
    rw [Dyadic.translate_lo] at h
    simpa [I.hi_eq_lo_add] using h
  unfold Dyadic.cell
  rw [Dyadic.reflect_lo,Dyadic.reflect_hi]
  constructor
  · intro h
    exact ⟨by linarith [h.2],lt_of_le_of_ne (by linarith [h.1]) hHi⟩
  · intro h
    refine ⟨by linarith [h.2],?_⟩
    have hLo':I.lo<u:=lt_of_le_of_ne h.1 (Ne.symm hLo)
    linarith

def normalizedFrequency (ρ:TreeClass)(I:Dyadic):Dyadic:=if classReflected ρ then I.reflect else I
lemma normalized_parity {ρ:TreeClass}{I:Dyadic}(h:I.right=rawRight ρ):
    (normalizedFrequency ρ I).right=classRight ρ:=by
  unfold normalizedFrequency classRight
  split_ifs <;> simp [h,reflect_right_exact]

def reflectedSchwartz (h:𝓢(ℝ,ℂ)):𝓢(ℝ,ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ:ℝ≃L[ℝ]ℝ) h

def classSpectrum (ρ:TreeClass)(h:𝓢(ℝ,ℂ)):𝓢(ℝ,ℂ):=if classReflected ρ then reflectedSchwartz h else h
def classPoint (ρ:TreeClass)(x:ℝ):ℝ:=if classReflected ρ then -x else x

def classCutoff {N:ℕ}(ρ:TreeClass)(ξ:Fin (N+1)→ℝ→ℝ)(i:Fin (N+1))(x:ℝ):ℝ:=
  if classReflected ρ then -ξ i.rev (-x) else ξ i x
def classDual {N:ℕ}(ρ:TreeClass)(a:Fin N→ℝ→ℂ)(i:Fin N)(x:ℝ):ℂ:=
  if classReflected ρ then a i.rev (-x) else a i x

lemma classCutoff_meas {N:ℕ}(ρ:TreeClass){ξ:Fin (N+1)→ℝ→ℝ}(hξ:∀i,Measurable (ξ i))(i:Fin (N+1)):
    Measurable (classCutoff ρ ξ i):=by unfold classCutoff;split_ifs <;> [exact (hξ _ |>.comp continuous_neg.measurable).neg;exact hξ _]
lemma classDual_meas {N:ℕ}(ρ:TreeClass){a:Fin N→ℝ→ℂ}(ha:∀i,Measurable (a i))(i:Fin N):
    Measurable (classDual ρ a i):=by unfold classDual;split_ifs <;> [exact (ha _).comp continuous_neg.measurable;exact ha _]
lemma classCutoff_strict {N:ℕ}(ρ:TreeClass){ξ:Fin (N+1)→ℝ→ℝ}(hξ:∀x,StrictMono (fun i=>ξ i x))(x:ℝ):
    StrictMono (fun i=>classCutoff ρ ξ i x):=by
  intro i j hij
  unfold classCutoff
  split_ifs
  · exact neg_lt_neg (hξ (-x) (show j.rev < i.rev from Fin.rev_lt_rev.mpr hij))
  · exact hξ x hij
lemma classDual_budget {N:ℕ}(ρ:TreeClass){a:Fin N→ℝ→ℂ}{q:ℝ}
    (ha:∀x,∑i:Fin N,‖a i x‖^q≤1)(x:ℝ):
    ∑i:Fin N,‖classDual ρ a i x‖^q≤1:=by
  unfold classDual
  split_ifs with h
  · simpa [Fin.revPerm] using (Eq.trans_le (Equiv.sum_comp Fin.revPerm (fun i:Fin N=>‖a i (-x)‖^q)) (ha (-x)))
  · exact ha x

lemma reflection_lower_upper {ρ:TreeClass}{I:Dyadic}{a b:ℝ}
    (ha:OffDyadic a)(hb:OffDyadic b)(hI:I.right=rawRight ρ):
    let J:=normalizedFrequency ρ I
    (classSelector ρ I a b)↔
    (if classReflected ρ then -b∈lowerSelector ρ J∧-a∈upperSelector ρ J
     else a∈lowerSelector ρ J∧b∈upperSelector ρ J):=by
  have ht:(classReflected ρ=true)↔rawType ρ=3:=by simp [classReflected]
  by_cases hc:classReflected ρ=true
  · have ht3:=ht.mp hc
    have hN:classN ρ=rawM ρ:=by simp [classN,hc]
    have hM:classM ρ=rawN ρ:=by simp [classM,hc]
    have hType:classType ρ=2:=by simp [classType,hc]
    simp [classSelector,ht3,hI,normalizedFrequency,hc,lowerSelector,upperSelector,hN,hM,hType]
    have hc1:(I.reflect.translate (-(rawN ρ:ℤ)-1))=(I.translate ((rawN ρ:ℤ)+1)).reflect:=by
      rw [reflect_translate_exact];congr 1;ring
    have hc2:(I.reflect.translate ((rawM ρ:ℤ)+1))=(I.translate (-(rawM ρ:ℤ)-1)).reflect:=by
      rw [reflect_translate_exact];congr 1;ring
    rw [hc1,hc2,reflected_cell_member hb,Dyadic.reflect_lo]
    have H:a≠ (I.translate (-(rawM ρ:ℤ)-1)).hi:=by
      have H:=ha ((I.translate (-(rawM ρ:ℤ)-1)).translate 1)
      rw [Dyadic.translate_lo] at H
      simpa [(I.translate (-(rawM ρ:ℤ)-1)).hi_eq_lo_add] using H
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,by linarith⟩
    · rintro ⟨h1,h2⟩
      exact ⟨lt_of_le_of_ne (by linarith) H,h1⟩
  · have hc':classReflected ρ=false:=Bool.eq_false_of_not_eq_true hc
    have ht3:rawType ρ≠3:=fun h=>hc (ht.mpr h)
    have hcases:rawType ρ=1∨rawType ρ=2∨rawType ρ=3:=by fin_cases ρ <;> decide
    rcases hcases with ht1|ht2|ht3'
    · simp [classSelector,hI,ht1,normalizedFrequency,hc',lowerSelector,upperSelector,classM,classN,classType]
    · simp [classSelector,hI,ht2,normalizedFrequency,hc',lowerSelector,upperSelector,classM,classN,classType]
    · exact False.elim (ht3 ht3')

lemma class_window_value {ρ:TreeClass}(h:𝓢(ℝ,ℂ))(I:Dyadic)(x:ℝ):
    freqCellValue (classSpectrum ρ h) ρ (normalizedFrequency ρ I) (classPoint ρ x)=
      PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ I u:ℂ)*h u) x:=by
  unfold classSpectrum normalizedFrequency classPoint
  split_ifs with hc
  · unfold freqCellValue PlanarFourier.lineInverse
    rw [←integral_neg_eq_self (fun u:ℝ=>PlanarFourier.cis2pi (u*(-x))*
      ((↑ (freqRoot ρ I.reflect u):ℂ)^2*reflectedSchwartz h u))]
    congr 1;funext u
    unfold freqRoot modelRoot rawClassWeight reflectedSchwartz
    rw [if_pos hc,Dyadic.reflect_len,Dyadic.reflect_center]
    have H:-((-u-(-I.center))/I.len)=(u-I.center)/I.len:=by ring
    simp [H] <;> ring_nf <;> simp
  · unfold freqCellValue PlanarFourier.lineInverse freqRoot modelRoot rawClassWeight
    congr 1;funext u
    simp only [if_neg hc,Complex.ofReal_pow]

lemma spectralInput_norm_class (ρ:TreeClass)(h:𝓢(ℝ,ℂ)):
    ‖spectralInput (classSpectrum ρ h)‖^2=‖spectralInput h‖^2:=by
  unfold classSpectrum
  split_ifs
  · unfold spectralInput
    rw [show ‖((SchwartzMap.fourierTransformCLE ℂ).symm (reflectedSchwartz h)).toLp 2 volume‖^2
        = ‖(reflectedSchwartz h).toLp 2 volume‖^2 from
      by simpa only [norm_sq_eq_re_inner (𝕜:=ℂ)] using congrArg Complex.re
          (real_inverse_inner (reflectedSchwartz h) (reflectedSchwartz h)),
      show ‖((SchwartzMap.fourierTransformCLE ℂ).symm h).toLp 2 volume‖^2
        = ‖h.toLp 2 volume‖^2 from
      by simpa only [norm_sq_eq_re_inner (𝕜:=ℂ)] using congrArg Complex.re (real_inverse_inner h h)]
    rw [realSchwartz_energy_inner,realSchwartz_energy_inner]
    change (∫x,‖h (-x)‖^2)=∫x,‖h x‖^2
    exact integral_neg_eq_self (fun x:ℝ=>‖h x‖^2) volume
  · rfl

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFiniteTimeModel -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

abbrev RawCell (ρ:TreeClass):= {I:Dyadic//I.right=rawRight ρ}
def rawFreqBase (ρ:TreeClass)(M:ℕ):Finset Dyadic:=
  (frequencyBox M).filter (fun I=>I.right=rawRight ρ)
def rawAttachToCell (ρ:TreeClass)(M:ℕ)(I:{I:Dyadic//I∈rawFreqBase ρ M}):RawCell ρ:=
  ⟨I.1,(Finset.mem_filter.mp (show I.1∈(frequencyBox M).filter
    (fun J=>J.right=rawRight ρ) from I.2)).2⟩
def rawFreqBox (ρ:TreeClass)(M:ℕ):Finset (RawCell ρ):=
  (rawFreqBase ρ M).attach.image (rawAttachToCell ρ M)
lemma rawFreqBox_mem {ρ:TreeClass}(M:ℕ)(I:RawCell ρ):I∈rawFreqBox ρ M↔I.1∈frequencyBox M:=by
  unfold rawFreqBox
  constructor
  · intro h
    obtain ⟨J,hJ,he⟩:=mem_image.mp h
    rw [←he]
    exact (Finset.mem_filter.mp (show J.1∈(frequencyBox M).filter
      (fun K=>K.right=rawRight ρ) from J.2)).1
  · intro h
    let J:{J:Dyadic//J∈rawFreqBase ρ M}:=⟨I.1,by
      unfold rawFreqBase
      exact Finset.mem_filter.mpr ⟨h,I.2⟩⟩
    exact mem_image.mpr ⟨J,mem_attach _ _,Subtype.ext rfl⟩

def timeIndexBox (K:ℕ):Finset ℤ:=Finset.Icc (-(K:ℤ)) (K:ℤ)
lemma timeIndexBox_tendsto:Tendsto timeIndexBox atTop atTop:=by
  apply tendsto_atTop.2
  intro F
  let m:=F.sup Int.natAbs
  refine eventually_atTop.mpr ⟨m,?_⟩
  intro K hK i hi
  have H : i.natAbs ≤ m := Finset.le_sup hi
  rw [timeIndexBox,Finset.mem_Icc]
  apply abs_le.mp
  rw [←Int.natCast_natAbs]
  exact_mod_cast H.trans hK

def realModelTile (ρ:TreeClass)(I:RawCell ρ)(k:ℤ):MultiTile ρ:=
  timePacket ρ (normalizedFrequency ρ I.1) (normalized_parity I.2) (-k)
lemma realModelTile_injective (ρ:TreeClass):Function.Injective (fun p:RawCell ρ×ℤ=>realModelTile ρ p.1 p.2):=by
  intro p q h
  have H:=congrArg (fun P:MultiTile ρ=>P.freq) h
  have H':normalizedFrequency ρ p.1.1=normalizedFrequency ρ q.1.1:=H
  have HI:p.1.1=q.1.1:=by
    unfold normalizedFrequency at H'
    split_ifs at H'
    · have hscale:=congrArg Dyadic.scale H'
      have hindex:=congrArg Dyadic.index H'
      change p.1.1.scale=q.1.1.scale at hscale
      change -p.1.1.index-1= -q.1.1.index-1 at hindex
      exact Dyadic.ext hscale (by omega)
    · exact H'
  have hk:p.2=q.2:=by
    have hh:=congrArg (fun P:MultiTile ρ=>P.time.index) h
    change -p.2= -q.2 at hh;omega
  exact Prod.ext (Subtype.ext HI) hk

def finiteModelTiles (ρ:TreeClass)(M K:ℕ):Finset (MultiTile ρ):=
  (rawFreqBox ρ M ×ˢ timeIndexBox K).image (fun p=>realModelTile ρ p.1 p.2)

def rawJumpFactor {N:ℕ}(ρ:TreeClass)(I:RawCell ρ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i:Fin N,if classSelector ρ I.1 (ξ i.castSucc x) (ξ i.succ x) then a i x else 0

lemma normalizedJump_actual {ρ:TreeClass}{N:ℕ}(I:RawCell ρ)(k:ℤ)
    {ξ:Fin (N+1)→ℝ→ℝ}(a:Fin N→ℝ→ℂ)(x:ℝ)
    (hOff:∀i,OffDyadic (ξ i x)):
    tileJumpFactor (realModelTile ρ I k) (classCutoff ρ ξ) (classDual ρ a) (classPoint ρ x)=rawJumpFactor ρ I ξ a x:=by
  unfold tileJumpFactor rawJumpFactor
  have hSel:∀i:Fin N,tileSelect (realModelTile ρ I k) (classCutoff ρ ξ) (classPoint ρ x) i =
      (classCutoff ρ ξ i.castSucc (classPoint ρ x)∈lowerSelector ρ (normalizedFrequency ρ I.1)∧
       classCutoff ρ ξ i.succ (classPoint ρ x)∈upperSelector ρ (normalizedFrequency ρ I.1)):=by
    intro i;rfl
  simp_rw [hSel]
  by_cases hc:classReflected ρ=true
  · simp [classCutoff,classDual,classPoint,hc,Fin.rev_castSucc,Fin.rev_succ]
    let f:=fun i:Fin N=>if classSelector ρ I.1 (ξ i.castSucc x) (ξ i.succ x) then a i x else 0
    have H:∀i:Fin N,(if (-ξ i.rev.succ x∈lowerSelector ρ (normalizedFrequency ρ I.1)∧
          -ξ i.rev.castSucc x∈upperSelector ρ (normalizedFrequency ρ I.1)) then a i.rev x else 0)=f i.rev:=by
      intro i
      have hh:=reflection_lower_upper (ρ:=ρ) (I:=I.1) (hOff i.rev.castSucc) (hOff i.rev.succ) I.2
      simpa [hc,f] using (if_congr hh.symm rfl rfl)
    simp_rw [H]
    exact Equiv.sum_comp Fin.revPerm f
  · have hc':classReflected ρ=false:=Bool.eq_false_of_not_eq_true hc
    simp [classCutoff,classDual,classPoint,hc']
    refine Finset.sum_congr rfl (fun i _=>?_ )
    have hh:=reflection_lower_upper (ρ:=ρ) (I:=I.1) (hOff i.castSucc) (hOff i.succ) I.2
    simpa [hc'] using if_congr hh.symm rfl rfl

lemma finite_model_time_limit (ρ:TreeClass)(M:ℕ)(h:𝓢(ℝ,ℂ))
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}(a:Fin N→ℝ→ℂ)(x:ℝ)
    (hOff:∀i,OffDyadic (ξ i x)):
    Tendsto (fun K:ℕ=>tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h))) (classPoint ρ x)) atTop
      (𝓝 (∑I∈rawFreqBox ρ M,
        PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ I.1 u:ℂ)*h u) x*rawJumpFactor ρ I ξ a x)):=by
  let H:=classSpectrum ρ h
  let y:=classPoint ρ x
  have hEq:∀K:ℕ,tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput H)) y=
        ∑I∈rawFreqBox ρ M,
          (∑k∈timeIndexBox K,packetCoefficient (spectralInput H) (realModelTile ρ I k)*
             tilePhysical (realModelTile ρ I k) y)*rawJumpFactor ρ I ξ a x:=by
    intro K
    unfold tileOutput finiteModelTiles
    rw [Finset.sum_image (fun _ _ _ _ h=>realModelTile_injective ρ h),Finset.sum_product]
    refine Finset.sum_congr rfl (fun I hI=>?_ )
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk=>?_ )
    rw [show y=classPoint ρ x from rfl,normalizedJump_actual I k a x hOff]
  change Tendsto (fun K:ℕ=>tileOutput (finiteModelTiles ρ M K)
    (classCutoff ρ ξ) (classDual ρ a) (packetCoefficient (spectralInput H)) y) atTop _
  simp_rw [hEq]
  apply tendsto_finset_sum
  intro I hI
  have Hsum:=packet_series_actual H ρ (normalizedFrequency ρ I.1) (normalized_parity I.2) y
  have Hlim:=Hsum.comp timeIndexBox_tendsto
  have H1:Tendsto (fun K:ℕ=>∑k∈timeIndexBox K,packetCoefficient (spectralInput H) (realModelTile ρ I k)*
             tilePhysical (realModelTile ρ I k) y) atTop (𝓝 (freqCellValue H ρ (normalizedFrequency ρ I.1) y)):=Hlim
  simpa [H,y,class_window_value] using H1.mul tendsto_const_nhds

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFiniteClassLimit -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000

lemma fatou_complex_sq {g:ℝ→ℂ}{f:ℕ→ℝ→ℂ}{C:ℝ≥0∞}
    (hm:∀n,Measurable (f n))(ht:∀x,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))
    (hC:∀n,(∫⁻x,ENNReal.ofReal (‖f n x‖^2))≤C):
    (∫⁻x,ENNReal.ofReal (‖g x‖^2))≤C:=by
  let F:=fun n x=>ENNReal.ofReal (‖f n x‖^2)
  have hlim:∀x,Tendsto (fun n=>F n x) atTop (𝓝 (ENNReal.ofReal (‖g x‖^2))):=
    fun x=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht x).norm.pow 2)
  have hFatou:=lintegral_liminf_le (μ:=(volume:Measure ℝ)) (f:=F)
    (fun n=>ENNReal.measurable_ofReal.comp ((hm n).norm.pow_const 2))
  have hEq:(∫⁻x,ENNReal.ofReal (‖g x‖^2))=∫⁻x,liminf (fun n=>F n x) atTop:=
    lintegral_congr (fun x=>(hlim x).liminf_eq.symm)
  rw [hEq]
  refine hFatou.trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  exact iSup_le (fun n=>iInf_le_of_le n (iInf_le_of_le (le_refl n) (hC n)))

def finiteClassValue (ρ:TreeClass)(M:ℕ)(h:𝓢(ℝ,ℂ))
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑I∈rawFreqBox ρ M,PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ I.1 u:ℂ)*h u) x*
    rawJumpFactor ρ I ξ a x

lemma finiteTimeModel_measurable (ρ:TreeClass)(M K:ℕ)(h:𝓢(ℝ,ℂ))
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    Measurable (fun x=>tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h))) (classPoint ρ x)):=by
  have H:=tileOutput_measurable (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h)))
      (classCutoff_meas ρ hξ) (classDual_meas ρ ha)
  exact H.comp (by unfold classPoint;split_ifs <;> fun_prop)

lemma finiteClassValue_measurable (ρ:TreeClass)(M:ℕ)(h:𝓢(ℝ,ℂ))
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))(hoff:∀x i,OffDyadic (ξ i x)):
    Measurable (finiteClassValue ρ M h ξ a):=by
  apply measurable_of_tendsto_metrizable
    (f:=fun K x=>tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h))) (classPoint ρ x))
    (fun K=>finiteTimeModel_measurable ρ M K h hξ ha)
  rw [tendsto_pi_nhds]
  exact fun x=>finite_model_time_limit ρ M h a x (hoff x)

theorem class_value_L2_from_full_model {q r:ℝ}(hmodel:ActualFullModelL2 q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀M:ℕ,∀h:𝓢(ℝ,ℂ),∀{N:ℕ}
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      (∀x i,OffDyadic (ξ i x))→
      (∫⁻x,ENNReal.ofReal (‖finiteClassValue ρ M h ξ a x‖^2))≤
        ENNReal.ofReal (C^2*‖spectralInput h‖^2):=by
  obtain ⟨C,hC,H⟩:=actual_full_model_any_finite hmodel
  refine ⟨C,hC,?_⟩
  intro ρ M h N ξ a hξ ha hm hb hoff
  let f:=fun K x=>tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h))) (classPoint ρ x)
  refine fatou_complex_sq (f:=f) (fun K=>finiteTimeModel_measurable ρ M K h hξ ha)
    (fun x=>finite_model_time_limit ρ M h a x (hoff x)) (fun K=>?_ )
  let g:=tileOutput (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h)))
  let E:ℝ→ℝ≥0∞:=fun y=>ENNReal.ofReal (‖g y‖^2)
  have hE:Measurable E:=ENNReal.measurable_ofReal.comp
    ((tileOutput_measurable (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
      (packetCoefficient (spectralInput (classSpectrum ρ h)))
      (classCutoff_meas ρ hξ) (classDual_meas ρ ha)).norm.pow_const 2)
  have he:(∫⁻x,ENNReal.ofReal (‖f K x‖^2))=∫⁻y,ENNReal.ofReal (‖tileOutput (finiteModelTiles ρ M K)
    (classCutoff ρ ξ) (classDual ρ a) (packetCoefficient (spectralInput (classSpectrum ρ h))) y‖^2):=by
    change (∫⁻x,E (classPoint ρ x))=∫⁻y,E y
    unfold classPoint
    split_ifs
    · exact (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp hE
    · rfl
  rw [he,←spectralInput_norm_class ρ h]
  exact H ρ N (finiteModelTiles ρ M K) (classCutoff ρ ξ) (classDual ρ a)
    (classCutoff_meas ρ hξ) (classDual_meas ρ ha) (classCutoff_strict ρ hm) (classDual_budget ρ hb)
    (spectralInput (classSpectrum ρ h))

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFrequencyModelAssembly -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

lemma sum_rawFreqBox {β:Type*}[AddCommMonoid β](ρ:TreeClass)(M:ℕ)(f:Dyadic→β):
    (∑I∈rawFreqBox ρ M,f I.1)=∑I∈frequencyBox M,if I.right=rawRight ρ then f I else 0:=by
  unfold rawFreqBox
  have hinj:Set.InjOn (rawAttachToCell ρ M) (↑(rawFreqBase ρ M).attach:
    Set {J:Dyadic//J∈rawFreqBase ρ M}):=by
    intro I _ J _ hij
    apply Subtype.ext
    exact congrArg (fun K:RawCell ρ=>K.1) hij
  rw [Finset.sum_image hinj]
  change (∑I∈(rawFreqBase ρ M).attach,f I.1)=_
  rw [Finset.sum_attach,rawFreqBase,Finset.sum_filter]

def rawJumpAny {N:ℕ}(ρ:TreeClass)(I:Dyadic)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i:Fin N,if classSelector ρ I (ξ i.castSucc x) (ξ i.succ x) then a i x else 0
lemma rawJumpAny_wrongParity {ρ:TreeClass}{I:Dyadic}(hn:I.right≠rawRight ρ)
    {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):
    rawJumpAny ρ I ξ a x=0:=by
  unfold rawJumpAny
  exact Finset.sum_eq_zero (fun i _=>if_neg (fun h=>hn h.1))
lemma rawClassWeight_le_one (ρ:TreeClass)(I:Dyadic)(u:ℝ):rawClassWeight ρ I u≤1:=by
  unfold rawClassWeight rawModelRoot
  rw [mul_pow]
  have Hsq {z:ℝ}(hz:|z|≤1):z^2≤1:=by
    rw [←sq_abs z]
    exact (pow_le_pow_left₀ (abs_nonneg z) hz 2).trans_eq (by norm_num)
  have H1:(edgeSin ((2:ℝ)^(-predecessorExponent ρ)*((u-I.center)/I.len+1/2)))^2≤1:=
    Hsq (edgeSin_abs_le _)
  have H2:(edgeCos ((u-I.center)/I.len-1/2))^2≤1:=
    Hsq (edgeCos_abs_le _)
  exact (mul_le_mul H1 H2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
lemma weightedRaw_integrable (ρ:TreeClass)(I:Dyadic)(h:𝓢(ℝ,ℂ))(x:ℝ):
    Integrable (fun u=>PlanarFourier.cis2pi (u*x)*(rawClassWeight ρ I u:ℂ)*h u) volume:=by
  refine h.integrable.norm.mono' (by
    have H:Continuous (rawClassWeight ρ I):= (rawModelRoot_smooth ρ).continuous.comp (by fun_prop) |>.pow 2
    exact (((cis_continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp H)).mul h.continuous).aestronglyMeasurable)
    (Eventually.of_forall (fun u=>?_ ))
  rw [norm_mul,norm_mul,PlanarFourier.cis2pi_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (rawClassWeight_le_one ρ I u)

def finiteAggregate (M:ℕ)(h:𝓢(ℝ,ℂ)){N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑ρ:TreeClass,finiteClassValue ρ M h ξ a x
def frequencyWindowDual (M:ℕ)(h:𝓢(ℝ,ℂ)){N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i:Fin N,a i x*PlanarFourier.lineInverse
    (fun u=>(truncatedWhitneyWeight (ξ i.castSucc x) (ξ i.succ x) M u:ℂ)*h u) x

lemma finite_aggregate_exact (M:ℕ)(h:𝓢(ℝ,ℂ)){N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):
    finiteAggregate M h ξ a x=frequencyWindowDual M h ξ a x:=by
  unfold finiteAggregate finiteClassValue
  have H:∀ρ:TreeClass,(∑I∈rawFreqBox ρ M,
      PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ I.1 u:ℂ)*h u) x*rawJumpFactor ρ I ξ a x)=
      ∑I∈frequencyBox M,PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ I u:ℂ)*h u) x*rawJumpAny ρ I ξ a x:=by
    intro ρ
    change (∑I∈rawFreqBox ρ M,(fun J:Dyadic=>PlanarFourier.lineInverse (fun u=>(rawClassWeight ρ J u:ℂ)*h u) x*
      rawJumpAny ρ J ξ a x) I.1)=_
    rw [sum_rawFreqBox ρ M (fun J:Dyadic=>PlanarFourier.lineInverse
      (fun u=>(rawClassWeight ρ J u:ℂ)*h u) x*rawJumpAny ρ J ξ a x)]
    refine Finset.sum_congr rfl (fun I _=>?_ )
    split_ifs with hI
    · rfl
    · rw [rawJumpAny_wrongParity hI,mul_zero]
  simp_rw [H,rawJumpAny,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs=>arg 2;ext I;rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold frequencyWindowDual
  refine Finset.sum_congr rfl (fun i _=>?_ )
  unfold PlanarFourier.lineInverse truncatedWhitneyWeight
  let U:=fun I ρ u=>PlanarFourier.cis2pi (u*x)*(rawClassWeight ρ I u:ℂ)*h u
  have hIt:∀I ρ,Integrable (U I ρ) volume:=fun I ρ=>weightedRaw_integrable ρ I h x
  have hInt:∀I ρ,Integrable (fun u=>if classSelector ρ I (ξ i.castSucc x) (ξ i.succ x) then U I ρ u else 0) volume:=by
    intro I ρ;split_ifs <;> [exact hIt I ρ;exact integrable_zero _ _ _]
  rw [←integral_const_mul]
  have hF: (fun u=>a i x*(PlanarFourier.cis2pi (u*x)*
      ((↑(∑I∈frequencyBox M,∑ρ:TreeClass,if classSelector ρ I (ξ i.castSucc x) (ξ i.succ x)
        then rawClassWeight ρ I u else 0):ℂ)*h u)))=
      fun u=>∑I∈frequencyBox M,∑ρ:TreeClass,
        if classSelector ρ I (ξ i.castSucc x) (ξ i.succ x) then a i x*U I ρ u else 0:=by
    funext u
    simp only [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun I _=>Finset.sum_congr rfl (fun ρ _=>?_ ))
    unfold U;split_ifs <;> simp <;> ring_nf <;> simp
  rw [hF,integral_finset_sum _ (fun I _=>integrable_finset_sum _ (fun ρ _=>by
    split_ifs <;> [exact (hIt I ρ).const_mul _;exact integrable_zero _ _ _]))]
  refine Finset.sum_congr rfl (fun I _=>?_ )
  rw [integral_finset_sum _ (fun ρ _=>by split_ifs <;> [exact (hIt I ρ).const_mul _;exact integrable_zero _ _ _])]
  refine Finset.sum_congr rfl (fun ρ _=>?_ )
  split_ifs <;> simp [U,integral_const_mul,mul_assoc,mul_left_comm,mul_comm]

def dualFourierOutput (h:𝓢(ℝ,ℂ)){N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):ℂ:=
  ∑i:Fin N,a i x*∫u in Ioo (ξ i.castSucc x) (ξ i.succ x),PlanarFourier.cis2pi (u*x)*h u

theorem actual_dual_offgrid_from_model {q r:ℝ}(hmodel:ActualFullModelL2 q r):
    ∃ C:ℝ,0<C∧∀h:𝓢(ℝ,ℂ),∀{N:ℕ}
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→(∀x,StrictMono (fun i=>ξ i x))→
      (∀x,∑i:Fin N,‖a i x‖^q≤1)→(∀x i,OffDyadic (ξ i x))→
      (∫⁻x,ENNReal.ofReal (‖dualFourierOutput h ξ a x‖^2))≤ENNReal.ofReal (C^2*‖spectralInput h‖^2):=by
  obtain ⟨C,hC,H⟩:=class_value_L2_from_full_model hmodel
  refine ⟨10*C,by positivity,?_⟩
  intro h N ξ a hξ ha hm hb hoff
  let F:=fun M=>finiteAggregate M h ξ a
  have hmF:∀M,Measurable (F M):=fun M=>Finset.measurable_sum _ (fun ρ _=>finiteClassValue_measurable ρ M h hξ ha hoff)
  have hlim:∀x,Tendsto (fun M=>F M x) atTop (𝓝 (dualFourierOutput h ξ a x)):=by
    intro x
    simp_rw [F,finite_aggregate_exact,frequencyWindowDual,dualFourierOutput]
    exact tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.mul (actual_frequency_limit h (hoff x _) (hoff x _) x))
  refine fatou_complex_sq hmF hlim (fun M=>?_ )
  have hpt:∀x,ENNReal.ofReal (‖F M x‖^2)≤
      ENNReal.ofReal 10*∑ρ:TreeClass,ENNReal.ofReal (‖finiteClassValue ρ M h ξ a x‖^2):=by
    intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold F finiteAggregate
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [mul_comm,TreeClass] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset TreeClass)
      (fun ρ=>‖finiteClassValue ρ M h ξ a x‖) (fun _=>1:TreeClass→ℝ)
  refine (lintegral_mono hpt).trans ?_
  let E:TreeClass→ℝ→ℝ≥0∞:=fun ρ x=>ENNReal.ofReal (‖finiteClassValue ρ M h ξ a x‖^2)
  have hEm:∀ρ,Measurable (E ρ):=fun ρ=>ENNReal.measurable_ofReal.comp
    ((finiteClassValue_measurable ρ M h hξ ha hoff).norm.pow_const 2)
  change (∫⁻x,ENNReal.ofReal 10*∑ρ:TreeClass,E ρ x)≤_
  rw [lintegral_const_mul _ (f:=fun x=>∑ρ:TreeClass,E ρ x)
      (Finset.measurable_sum _ (fun ρ _=>hEm ρ)),
    lintegral_finset_sum _ (f:=E) (fun ρ _=>hEm ρ)]
  refine (mul_le_mul_left' (Finset.sum_le_sum (fun ρ _=>H ρ M h ξ a hξ ha hm hb hoff)) _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp [TreeClass] <;> ring

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.offGridRound_offDyadic
#print axioms PlanarFourier.OST.roundedCutoffs_offDyadic
#print axioms PlanarFourier.OST.roundedCutoffs_measurable
#print axioms PlanarFourier.OST.roundedCutoffs_strict
#print axioms PlanarFourier.OST.roundedCutoffs_error
#print axioms PlanarFourier.OST.roundedCutoffs_tendsto
#print axioms PlanarFourier.OST.separationColor_scale
#print axioms PlanarFourier.OST.separationColor_index
#print axioms PlanarFourier.OST.separated_color_fiber
#print axioms PlanarFourier.OST.color_model_output
#print axioms PlanarFourier.OST.full_model_from_separated
#print axioms PlanarFourier.OST.finite_tiles_bounds
#print axioms PlanarFourier.OST.actual_full_model_any_finite
#print axioms PlanarFourier.OST.reflect_right_exact
#print axioms PlanarFourier.OST.reflect_translate_exact
#print axioms PlanarFourier.OST.reflected_cell_member
#print axioms PlanarFourier.OST.normalized_parity
#print axioms PlanarFourier.OST.classCutoff_meas
#print axioms PlanarFourier.OST.classDual_meas
#print axioms PlanarFourier.OST.classCutoff_strict
#print axioms PlanarFourier.OST.classDual_budget
#print axioms PlanarFourier.OST.reflection_lower_upper
#print axioms PlanarFourier.OST.class_window_value
#print axioms PlanarFourier.OST.spectralInput_norm_class
#print axioms PlanarFourier.OST.rawFreqBox_mem
#print axioms PlanarFourier.OST.timeIndexBox_tendsto
#print axioms PlanarFourier.OST.realModelTile_injective
#print axioms PlanarFourier.OST.normalizedJump_actual
#print axioms PlanarFourier.OST.finite_model_time_limit
#print axioms PlanarFourier.OST.fatou_complex_sq
#print axioms PlanarFourier.OST.finiteTimeModel_measurable
#print axioms PlanarFourier.OST.finiteClassValue_measurable
#print axioms PlanarFourier.OST.class_value_L2_from_full_model
#print axioms PlanarFourier.OST.sum_rawFreqBox
#print axioms PlanarFourier.OST.rawJumpAny_wrongParity
#print axioms PlanarFourier.OST.rawClassWeight_le_one
#print axioms PlanarFourier.OST.weightedRaw_integrable
#print axioms PlanarFourier.OST.finite_aggregate_exact
#print axioms PlanarFourier.OST.actual_dual_offgrid_from_model
