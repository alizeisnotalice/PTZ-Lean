import PlanarFourier.Grid
import R210.ActualFourierDerivative
import R210.ActualSpectrumConvolution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Finset.Nat
import PlanarFourier.SparseAveraging
import R493.FourierCore

/- Canonical consolidated source component: PlanarFourier.LocalFrequencyProduct -/


namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped Classical ENNReal FourierTransform SchwartzMap RealInnerProductSpace Topology
open Filter
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual L² physical multiplication by the compactly supported smooth
function used in the local Corollary. -/
def physicalSchwartzMul (χ:𝓢(E,ℂ))(U:ActualL2):ActualL2:=
  frequency (spectrumOfSchwartz χ).symbol U
lemma physicalSchwartzMul_ae (χ:𝓢(E,ℂ))(U:ActualL2):
    physicalSchwartzMul χ U=ᵐ[volume] fun x=>χ x*U x:=
  frequency_ae (spectrumOfSchwartz χ).symbol U
lemma physicalSchwartzMul_integrable (χ:𝓢(E,ℂ))(U:ActualL2):
    Integrable (physicalSchwartzMul χ U) volume:=by
  exact ((χ.memLp 2 volume).integrable_mul (Lp.memLp U)).congr (physicalSchwartzMul_ae χ U).symm

def chiFrequency (χ:𝓢(E,ℂ)):Spectrum:=spectrumOfSchwartz ((SchwartzMap.fourierTransformCLE ℂ) χ)
lemma chiFrequency_inverse (χ:𝓢(E,ℂ)):(chiFrequency χ).inverse=χ:=by
  unfold chiFrequency Spectrum.inverse spectrumOfSchwartz
  change 𝓕⁻ (⇑ (SchwartzMap.fourierTransformCLE ℂ χ))=⇑χ
  have he:(⇑((SchwartzMap.fourierTransformCLE ℂ).symm ((SchwartzMap.fourierTransformCLE ℂ) χ)):E→ℂ)=
      𝓕⁻ (⇑((SchwartzMap.fourierTransformCLE ℂ) χ)):=
    SchwartzMap.fourierTransformCLE_symm_apply (𝕜:=ℂ) ((SchwartzMap.fourierTransformCLE ℂ) χ)
  rw [←he,(SchwartzMap.fourierTransformCLE ℂ).symm_apply_apply]

lemma shiftedSpectrum_mem2 (a:Spectrum)(ξ:E):
    MemLp (fun z:E=>a (ξ-z)) 2 volume:=by
  apply ((a.reflectConj.translate ξ).mem2).mono
  · exact (a.meas.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards with z
    change ‖a (ξ-z)‖≤‖star (a (-(z-ξ)))‖
    rw [neg_sub,norm_star]
lemma product_frequency_integrable (a:Spectrum)(g:ActualL2)(ξ:E):
    Integrable (fun z:E=>a (ξ-z)*g z) volume:=
  (shiftedSpectrum_mem2 a ξ).integrable_mul (Lp.memLp g)

/-- Actual mixed L² Fourier product formula. The original physical
function need not be L¹, bounded, or compactly supported. The proof uses
a genuine Plancherel test with a reflected translated Schwartz spectrum. -/
theorem actual_mixed_fourier_product (χ:𝓢(E,ℂ))(U:ActualL2):
    FT (physicalSchwartzMul χ U)=ᵐ[volume]
      fun ξ:E=>∫z:E,chiFrequency χ (ξ-z)*FT U z :=by
  let P:=physicalSchwartzMul χ U
  have hP:Integrable (fun x:E=>χ x*U x) volume:=(χ.memLp 2 volume).integrable_mul (Lp.memLp U)
  have hL:MemLp (fun x:E=>χ x*U x) 2 volume:=(Lp.memLp P).ae_eq (physicalSchwartzMul_ae χ U)
  have he:hL.toLp (fun x:E=>χ x*U x)=P:=by
    apply Lp.ext
    exact hL.coeFn_toLp.trans (physicalSchwartzMul_ae χ U).symm
  have H:=R248.Actual.actualFourier_forward_ae hP hL
  rw [he] at H
  refine H.symm.trans (Eventually.of_forall ?_)
  intro ξ
  let a:=chiFrequency χ
  let t:=(a.reflectConj).translate ξ
  calc
    𝓕 (fun x:E=>χ x*U x) ξ=inner ℂ t.l2 U:=by
      rw [Real.fourierIntegral_eq',L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.inverse_ae] with x hx
      rw [RCLike.inner_apply,←hx,Spectrum.inverse_translate,Spectrum.inverse_reflectConj,chiFrequency_inverse]
      change Complex.exp (↑(-2*Real.pi*inner ℝ x ξ)*Complex.I)*(χ x*U x)=
          U x*star (Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I)*star (χ x))
      rw [star_mul,star_star,real_inner_comm x ξ]
      change _=U x*(χ x*(starRingEnd ℂ) (Complex.exp (↑(2*Real.pi*inner ℝ x ξ)*Complex.I)))
      rw [←Complex.exp_conj]
      have he:(starRingEnd ℂ) (↑ (2*Real.pi*inner ℝ x ξ)*Complex.I:ℂ)=
          ↑(-2*Real.pi*inner ℝ x ξ)*Complex.I:=by
        rw [map_mul,Complex.conj_ofReal,Complex.conj_I] <;> push_cast <;> ring
      rw [he];ring
    _=inner ℂ (FT t.l2) (FT U):=(FT.inner_map_map ..).symm
    _=_:=by
      rw [show FT t.l2=t.mem2.toLp t.fn from FT.apply_symm_apply _,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.mem2.coeFn_toLp] with z hz
      rw [hz,RCLike.inner_apply]
      change FT U z*star (star (a (-(z-ξ))))=_
      rw [star_star,neg_sub,mul_comm]

def diskCommutator (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ):ActualL2:=
  physicalSchwartzMul χ (T (diskSymbol n) U)-T (diskSymbol n) (physicalSchwartzMul χ U)

lemma diskCommutator_fourier (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ):
    FT (diskCommutator χ U n)=ᵐ[volume] fun ξ:E=>
      ∫z:E,chiFrequency χ (ξ-z)*(diskSymbol n z-diskSymbol n ξ)*FT U z:=by
  unfold diskCommutator
  rw [map_sub]
  have hTU:FT (T (diskSymbol n) U)=ᵐ[volume] fun z=>diskSymbol n z*FT U z:=by
    rw [T_fourier]
    exact frequency_ae _ _
  have hP:=actual_mixed_fourier_product χ U
  have hPT:=actual_mixed_fourier_product χ (T (diskSymbol n) U)
  have hTP:FT (T (diskSymbol n) (physicalSchwartzMul χ U))=ᵐ[volume]
      fun ξ=>diskSymbol n ξ*FT (physicalSchwartzMul χ U) ξ:=by
    rw [T_fourier];exact frequency_ae _ _
  filter_upwards [hP,hPT,hTP,Lp.coeFn_sub (FT (physicalSchwartzMul χ (T (diskSymbol n) U))) (FT (T (diskSymbol n) (physicalSchwartzMul χ U)))] with ξ h1 h2 h3 h4
  rw [h4]
  change FT (physicalSchwartzMul χ (T (diskSymbol n) U)) ξ-
    FT (T (diskSymbol n) (physicalSchwartzMul χ U)) ξ=_
  rw [h2,h3,h1]
  have hReplace:(∫z:E,chiFrequency χ (ξ-z)*FT (T (diskSymbol n) U) z)=
      ∫z:E,chiFrequency χ (ξ-z)*(diskSymbol n z*FT U z):=by
    apply integral_congr_ae
    filter_upwards [hTU] with z hz
    rw [hz]
  rw [hReplace,←integral_const_mul]
  have hFirst:Integrable (fun z:E=>chiFrequency χ (ξ-z)*(diskSymbol n z*FT U z)) volume:=by
    refine (product_frequency_integrable (chiFrequency χ) (FT (T (diskSymbol n) U)) ξ).congr ?_
    filter_upwards [hTU] with z hz
    change chiFrequency χ (ξ-z)*FT (T (diskSymbol n) U) z=
      chiFrequency χ (ξ-z)*(diskSymbol n z*FT U z)
    rw [hz]
  have hSecond:Integrable (fun z:E=>diskSymbol n ξ*(chiFrequency χ (ξ-z)*FT U z)) volume:=
    (product_frequency_integrable (chiFrequency χ) (FT U) ξ).const_mul _
  rw [←integral_sub hFirst hSecond]
  apply integral_congr_ae
  filter_upwards with z
  ring

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.LocalCommutatorCount -/



namespace PlanarFourier
open MeasureTheory Set Finset R210.Actual
open scoped Classical ENNReal BigOperators
noncomputable section

def cutoffDiff (n:ℕ)(z ξ:E):ℂ:=diskSymbol n z-diskSymbol n ξ
lemma cutoffDiff_norm (n:ℕ)(z ξ:E):
    ‖cutoffDiff n z ξ‖^2=if min ‖z‖ ‖ξ‖≤ (n:ℝ)∧ (n:ℝ)< max ‖z‖ ‖ξ‖ then 1 else 0:=by
  unfold cutoffDiff
  rw [diskSymbol_at,diskSymbol_at]
  rcases le_total ‖z‖ ‖ξ‖ with h|h
  · rw [min_eq_left h,max_eq_right h]
    by_cases hz:‖z‖≤ (n:ℝ)
    · by_cases hξ:‖ξ‖≤ (n:ℝ)
      · simp [hz,hξ,not_lt_of_ge hξ]
      · simp [hz,hξ,lt_of_not_ge hξ]
    · have hξ:¬‖ξ‖≤ (n:ℝ):=fun H=>hz (h.trans H)
      simp [hz,hξ]
  · rw [min_eq_right h,max_eq_left h]
    by_cases hξ:‖ξ‖≤ (n:ℝ)
    · by_cases hz:‖z‖≤ (n:ℝ)
      · simp [hξ,hz,not_lt_of_ge hz]
      · simp [hξ,hz,lt_of_not_ge hz]
    · have hz:¬‖z‖≤ (n:ℝ):=fun H=>hξ (h.trans H)
      simp [hz,hξ]
lemma count_nat_interval {a b:ℝ}(ha:0≤a)(hab:a≤b)(L:Finset ℕ):
    ((L.filter (fun n:ℕ=>a≤ (n:ℝ)∧ (n:ℝ)<b)).card:ℝ)≤1+b-a:=by
  let lo:ℕ:=Nat.ceil a
  let hi:ℕ:=Nat.floor b
  have hsub:L.filter (fun n:ℕ=>a≤ (n:ℝ)∧ (n:ℝ)<b)⊆Finset.Icc lo hi:=by
    intro n hn
    have H: a≤ (n:ℝ)∧ (n:ℝ)<b:=(Finset.mem_filter.mp hn).2
    have h1:lo≤n:=Nat.ceil_le.mpr H.1
    have h2:n≤hi:=Nat.le_floor H.2.le
    exact Finset.mem_Icc.mpr ⟨h1,h2⟩
  have H:((L.filter (fun n:ℕ=>a≤ (n:ℝ)∧ (n:ℝ)<b)).card:ℝ)≤((hi+1-lo:ℕ):ℝ):=by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Icc lo hi)
  by_cases h:lo≤hi+1
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at H
    have H1:a≤ (lo:ℝ):=Nat.le_ceil _
    have H2:(hi:ℝ)≤b:=Nat.floor_le (ha.trans hab)
    linarith
  · have hh:hi+1-lo=0:=Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [hh,Nat.cast_zero] at H
    linarith
lemma disk_difference_count (L:Finset ℕ)(z ξ:E):
    (∑n∈L,‖cutoffDiff n z ξ‖^2)≤1+‖z-ξ‖:=by
  simp_rw [cutoffDiff_norm]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine (count_nat_interval (a:=min ‖z‖ ‖ξ‖) (b:=max ‖z‖ ‖ξ‖)
    (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_max) L).trans ?_
  have H:=abs_norm_sub_norm_le z ξ
  rcases le_total ‖z‖ ‖ξ‖ with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)] at *
    linarith
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] at *
    linarith
lemma cutoffDiff_le_one (n:ℕ)(z ξ:E):‖cutoffDiff n z ξ‖≤1:=by
  have H:=cutoffDiff_norm n z ξ
  split at H <;> nlinarith [norm_nonneg (cutoffDiff n z ξ)]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.LocalCommutatorWeight -/


namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped Classical ENNReal FourierTransform SchwartzMap RealInnerProductSpace
open Filter
noncomputable section
set_option maxHeartbeats 2300000

def trueFourierRep (U:ActualL2):E→ℂ:=(Lp.aestronglyMeasurable (FT U)).mk (FT U)
lemma trueFourierRep_measurable (U:ActualL2):Measurable (trueFourierRep U):=
  (Lp.aestronglyMeasurable (FT U)).stronglyMeasurable_mk.measurable
lemma trueFourierRep_ae (U:ActualL2):trueFourierRep U=ᵐ[volume] FT U:=
  (Lp.aestronglyMeasurable (FT U)).ae_eq_mk.symm
lemma trueFourierRep_mem2 (U:ActualL2):MemLp (trueFourierRep U) 2 volume:=
  (Lp.memLp (FT U)).ae_eq (trueFourierRep_ae U).symm

def chiMass (χ:𝓢(E,ℂ)):ℝ≥0∞:=∫⁻z:E,ENNReal.ofReal ‖chiFrequency χ z‖
def chiMoment (χ:𝓢(E,ℂ)):ℝ≥0∞:=
  ∫⁻z:E,ENNReal.ofReal (‖chiFrequency χ z‖*(1+‖z‖))
lemma chiMass_ne_top (χ:𝓢(E,ℂ)):chiMass χ≠∞:=by
  unfold chiMass
  rw [←ofReal_integral_eq_lintegral_ofReal (chiFrequency χ).int.norm (Eventually.of_forall (fun _=>norm_nonneg _))]
  exact ENNReal.ofReal_ne_top
lemma chiMoment_ne_top (χ:𝓢(E,ℂ)):chiMoment χ≠∞:=by
  let h:=SchwartzMap.fourierTransformCLE ℂ χ
  have H:Integrable (fun z:E=>‖h z‖*(1+‖z‖)) volume:=by
    have H1:=h.integrable.norm.add (h.integrable_pow_mul volume 1)
    convert H1 using 1
    funext z
    simp
    ring
  change (∫⁻z:E,ENNReal.ofReal (‖h z‖*(1+‖z‖)))≠∞
  rw [←ofReal_integral_eq_lintegral_ofReal H (Eventually.of_forall (fun _=>by positivity))]
  exact ENNReal.ofReal_ne_top

lemma commutator_trueRep (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ):
    FT (diskCommutator χ U n)=ᵐ[volume] fun ξ:E=>
      ∫z:E,chiFrequency χ (ξ-z)*cutoffDiff n z ξ*trueFourierRep U z:=by
  refine (diskCommutator_fourier χ U n).trans (Eventually.of_forall ?_)
  intro ξ
  apply integral_congr_ae
  filter_upwards [trueFourierRep_ae U] with z hz
  rw [hz]
  rfl
lemma commutator_integrand_int (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ)(ξ:E):
    Integrable (fun z:E=>chiFrequency χ (ξ-z)*cutoffDiff n z ξ*trueFourierRep U z):=by
  let A:=fun z:E=>chiFrequency χ (ξ-z)
  let B:=fun z:E=>trueFourierRep U z
  have hP:Integrable (fun z:E=>A z*B z):=
    (shiftedSpectrum_mem2 (chiFrequency χ) ξ).integrable_mul (trueFourierRep_mem2 U)
  apply hP.norm.mono'
  · unfold cutoffDiff
    exact (((chiFrequency χ).meas.comp (show Measurable (fun z:E=>ξ-z) from by fun_prop)).mul
      ((diskSymbol n).meas.sub measurable_const)).mul (trueFourierRep_measurable U) |>.aestronglyMeasurable
  · filter_upwards with z
    simp only [norm_mul,A,B]
    have H:=cutoffDiff_le_one n z ξ
    calc _≤‖chiFrequency χ (ξ-z)‖*1*‖trueFourierRep U z‖:=by gcongr
         _=_:=by ring

def commutatorZWeight (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ)(z ξ:E):ℝ≥0∞:=
  ENNReal.ofReal ‖chiFrequency χ (ξ-z)‖*
  ENNReal.ofReal (‖cutoffDiff n z ξ‖^2)*
  ENNReal.ofReal (‖trueFourierRep U z‖^2)

lemma commutatorZWeight_joint (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ):
    Measurable (fun p:E×E=>commutatorZWeight χ U n p.2 p.1):=by
  unfold commutatorZWeight cutoffDiff
  exact (((chiFrequency χ).meas.comp (by fun_prop)).norm.ennreal_ofReal.mul
    ((((diskSymbol n).meas.comp measurable_snd).sub ((diskSymbol n).meas.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal).mul
      (((trueFourierRep_measurable U).comp measurable_snd).norm.pow_const 2).ennreal_ofReal

lemma commutator_weighted_CS (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ)(ξ:E):
    ENNReal.ofReal (‖∫z:E,chiFrequency χ (ξ-z)*cutoffDiff n z ξ*trueFourierRep U z‖^2)≤
      chiMass χ*(∫⁻z:E,commutatorZWeight χ U n z ξ):=by
  let a:E→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖chiFrequency χ (ξ-z)‖
  let u:E→ℝ≥0∞:=fun z=>eroot (a z)
  let d:E→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖cutoffDiff n z ξ‖
  let g:E→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖trueFourierRep U z‖
  let v:E→ℝ≥0∞:=fun z=>u z*d z*g z
  have ha:Measurable a:=((chiFrequency χ).meas.comp (by fun_prop)).norm.ennreal_ofReal
  have hu:Measurable u:=eroot_measurable.comp ha
  have hd:Measurable d:=(((diskSymbol n).meas.sub measurable_const).norm.ennreal_ofReal)
  have hg:Measurable g:=(trueFourierRep_measurable U).norm.ennreal_ofReal
  have hv:Measurable v:=(hu.mul hd).mul hg
  have he:∀z:E, u z*v z=ENNReal.ofReal ‖chiFrequency χ (ξ-z)*cutoffDiff n z ξ*trueFourierRep U z‖:=by
    intro z
    unfold v d g u
    rw [←mul_assoc,←mul_assoc,eroot_mul_self]
    unfold a
    rw [norm_mul,norm_mul,←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hU:∀z:E,u z^2=a z:=by intro z;unfold u;rw [pow_two,eroot_mul_self]
  have hV:∀z:E,v z^2=commutatorZWeight χ U n z ξ:=by
    intro z
    unfold v d g commutatorZWeight
    rw [mul_pow,mul_pow,hU,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_pow (norm_nonneg _)]
  have hCS:=lintegral_CS volume u v hu hv
  simp_rw [he,hU,hV] at hCS
  have hA:(∫⁻z:E,a z)=chiMass χ:=by
    unfold a chiMass
    exact lintegral_sub_left_eq_self (μ:=volume) (fun z:E=>ENNReal.ofReal ‖chiFrequency χ z‖) ξ
  rw [hA] at hCS
  have H:ENNReal.ofReal ‖∫z:E,chiFrequency χ (ξ-z)*cutoffDiff n z ξ*trueFourierRep U z‖≤
        eroot (chiMass χ)*eroot (∫⁻z:E,commutatorZWeight χ U n z ξ):=
    (ofReal_norm_integral_le (commutator_integrand_int χ U n ξ)).trans hCS
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  refine (pow_le_pow_left' H 2).trans_eq ?_
  rw [mul_pow,pow_two (eroot (chiMass χ)),eroot_mul_self,pow_two (eroot
    (∫⁻z:E,commutatorZWeight χ U n z ξ)),eroot_mul_self]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.LocalCommutatorGlobal -/

namespace PlanarFourier
open MeasureTheory Set Filter Finset Complex R210.Actual
open scoped Classical ENNReal FourierTransform SchwartzMap BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma commutator_l2_bound (χ:𝓢(E,ℂ))(U:ActualL2)(n:ℕ):
    energy volume (diskCommutator χ U n)≤chiMass χ*
      ∫⁻ξ:E,∫⁻z:E,commutatorZWeight χ U n z ξ:=by
  rw [←show energy volume (FT (diskCommutator χ U n))=energy volume (diskCommutator χ U n) from by
    rw [energy_l2,energy_l2,FT.norm_map]]
  unfold energy
  have hF:=commutator_trueRep χ U n
  rw [←lintegral_const_mul _ (commutatorZWeight_joint χ U n).lintegral_prod_right']
  apply lintegral_mono_ae
  filter_upwards [hF] with ξ hξ
  rw [hξ]
  exact commutator_weighted_CS χ U n ξ

lemma commutator_inner_count (χ:𝓢(E,ℂ))(U:ActualL2)(L:Finset ℕ)(ξ z:E):
    (∑n∈L,commutatorZWeight χ U n z ξ)≤
      ENNReal.ofReal (‖chiFrequency χ (ξ-z)‖*(1+‖ξ-z‖))*ENNReal.ofReal (‖trueFourierRep U z‖^2):=by
  unfold commutatorZWeight
  rw [←Finset.sum_mul,←Finset.mul_sum]
  have hsum:(∑n∈L,ENNReal.ofReal (‖cutoffDiff n z ξ‖^2))≤ENNReal.ofReal (1+‖ξ-z‖):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [norm_sub_rev] using disk_difference_count L z ξ)
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul_right' (mul_le_mul_left' hsum _) _

lemma finite_iterated_lintegral {X Y ι:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[SFinite ν](L:Finset ι)(F:ι→X×Y→ℝ≥0∞)
    (hF:∀i∈L,Measurable (F i)):
    (∑i∈L,∫⁻x,∫⁻y,F i (x,y) ∂ν ∂μ)=∫⁻x,∫⁻y,∑i∈L,F i (x,y) ∂ν ∂μ:=by
  have hI (x:X):(∫⁻y,∑i∈L,F i (x,y) ∂ν)=∑i∈L,∫⁻y,F i (x,y) ∂ν:=by
    exact lintegral_finset_sum _ (fun i hi=>(hF i hi).comp
      (show Measurable (fun y:Y=>(x,y)) from measurable_const.prodMk measurable_id))
  simp_rw [hI]
  exact (lintegral_finset_sum _ (fun i hi=>(hF i hi).lintegral_prod_right')).symm

lemma commutator_finite_sum (χ:𝓢(E,ℂ))(U:ActualL2)(L:Finset ℕ):
    (∑n∈L,energy volume (diskCommutator χ U n))≤chiMass χ*chiMoment χ*energy volume U:=by
  let W:E×E→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖chiFrequency χ (p.1-p.2)‖*(1+‖p.1-p.2‖))*
      ENNReal.ofReal (‖trueFourierRep U p.2‖^2)
  have hm:Measurable W:=by
    unfold W
    have hs:Measurable (fun p:E×E=>p.1-p.2):=measurable_fst.sub measurable_snd
    exact ((((chiFrequency χ).meas.comp hs).norm.mul
        (measurable_const.add hs.norm)).ennreal_ofReal).mul
        (((trueFourierRep_measurable U).comp measurable_snd).norm.pow_const 2).ennreal_ofReal
  calc
    _≤∑n∈L,chiMass χ*(∫⁻ξ:E,∫⁻z:E,commutatorZWeight χ U n z ξ):=Finset.sum_le_sum (fun n _=>commutator_l2_bound χ U n)
    _=chiMass χ*(∫⁻ξ:E,∫⁻z:E,∑n∈L,commutatorZWeight χ U n z ξ):=by
      rw [←Finset.mul_sum]
      exact congrArg (fun v:ℝ≥0∞=>chiMass χ*v)
        (finite_iterated_lintegral (volume:Measure E) (volume:Measure E) L
           (fun n p=>commutatorZWeight χ U n p.2 p.1)
           (fun n _=>commutatorZWeight_joint χ U n))
    _≤chiMass χ*(∫⁻ξ:E,∫⁻z:E,W (ξ,z)):=by
      apply mul_le_mul_left'
      apply lintegral_mono
      intro ξ
      exact lintegral_mono (fun z=>commutator_inner_count χ U L ξ z)
    _=chiMass χ*(∫⁻z:E,∫⁻ξ:E,W (ξ,z)):=by
      rw [←lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable]
    _=chiMass χ*chiMoment χ*energy volume U:=by
      have H:∀z:E,(∫⁻ξ:E,W (ξ,z))=chiMoment χ*ENNReal.ofReal (‖trueFourierRep U z‖^2):=by
        intro z
        have hs:Measurable (fun ξ:E=>ξ-z):=measurable_id.sub measurable_const
        have hm':Measurable (fun ξ:E=>ENNReal.ofReal (‖chiFrequency χ (ξ-z)‖*(1+‖ξ-z‖))):=
          (((chiFrequency χ).meas.comp hs).norm.mul (measurable_const.add hs.norm)).ennreal_ofReal
        change (∫⁻ξ:E,ENNReal.ofReal (‖chiFrequency χ (ξ-z)‖*(1+‖ξ-z‖))*
          ENNReal.ofReal (‖trueFourierRep U z‖^2))=_
        rw [lintegral_mul_const _ hm']
        unfold chiMoment
        exact congrArg (fun v:ℝ≥0∞=>v*ENNReal.ofReal (‖trueFourierRep U z‖^2))
          (lintegral_sub_right_eq_self (μ:=volume) (fun ξ:E=>ENNReal.ofReal (‖chiFrequency χ ξ‖*(1+‖ξ‖))) z)
      simp_rw [H]
      rw [lintegral_const_mul _ ((trueFourierRep_measurable U).norm.pow_const 2).ennreal_ofReal]
      have hE:energy volume (trueFourierRep U)=energy volume U:=by
        rw [energy_congr (trueFourierRep_ae U),energy_l2,energy_l2,FT.norm_map]
      change chiMass χ*(chiMoment χ*energy volume (trueFourierRep U))=_
      rw [hE]
      ac_rfl

lemma commutator_energy_summable (χ:𝓢(E,ℂ))(U:ActualL2):
    (∑'n,energy volume (diskCommutator χ U n))≠∞:=by
  have H:(∑'n,energy volume (diskCommutator χ U n))≤chiMass χ*chiMoment χ*energy volume U:=by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le (fun L=>commutator_finite_sum χ U L)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (chiMass_ne_top χ) (chiMoment_ne_top χ)) (by rw [energy_l2];exact ENNReal.ofReal_ne_top)) H

lemma T_zero_input (m:Symbol):T m 0=0:=by
  apply FT.injective
  rw [T_fourier,map_zero]
  apply Lp.ext
  filter_upwards [frequency_ae m (0:L2),Lp.coeFn_zero (α:=E) (E:=ℂ) (p:=2) (μ:=volume)] with x h1 h2
  rw [h1,h2]
  change m x*0=0
  simp
lemma physicalMul_zero_of_ae (χ:𝓢(E,ℂ))(U:ActualL2)
    (h:∀ᵐx∂ (volume:Measure E),χ x*U x=0):physicalSchwartzMul χ U=0:=by
  apply Lp.ext
  filter_upwards [physicalSchwartzMul_ae χ U,h,Lp.coeFn_zero (α:=E) (E:=ℂ) (p:=2) (μ:=volume)] with x h1 hx h0
  rw [h1,hx,h0]
  rfl

/-- The genuine localized integer remainder tends to zero almost everywhere.
This uses the full summed actual commutator energy, and no assumed Fourier
localization principle. -/
theorem localized_zero_integer (χ:𝓢(E,ℂ))(U:ActualL2)
    (h:∀ᵐx∂ (volume:Measure E),χ x*U x=0):
    ∀ᵐx∂ (volume:Measure E),Tendsto (fun n:ℕ=>χ x*S U n x) atTop (𝓝 0):=by
  let f:ℕ→E→ℂ:=fun n x=>χ x*S U n x
  have hf:∀n,Measurable (f n):=fun n=>χ.continuous.measurable.mul (S_continuous U n).measurable
  have hAE:∀n,f n=ᵐ[volume] diskCommutator χ U n:=by
    intro n
    unfold diskCommutator
    rw [physicalMul_zero_of_ae χ U h,T_zero_input,sub_zero]
    filter_upwards [S_ae U n,physicalSchwartzMul_ae χ (T (diskSymbol n) U)] with x h1 h2
    exact congrArg (fun z=>χ x*z) h1 |>.trans h2.symm
  have hBudget:∑'n,energy volume (f n)≠∞:=by
    simp_rw [energy_congr (hAE _)]
    exact commutator_energy_summable χ U
  exact ae_tendsto_zero_of_energy_budget f (fun n=>(hf n).aestronglyMeasurable) hBudget

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.physicalSchwartzMul_ae
#print axioms PlanarFourier.physicalSchwartzMul_integrable
#print axioms PlanarFourier.chiFrequency_inverse
#print axioms PlanarFourier.shiftedSpectrum_mem2
#print axioms PlanarFourier.product_frequency_integrable
#print axioms PlanarFourier.actual_mixed_fourier_product
#print axioms PlanarFourier.diskCommutator_fourier
#print axioms PlanarFourier.cutoffDiff_norm
#print axioms PlanarFourier.count_nat_interval
#print axioms PlanarFourier.disk_difference_count
#print axioms PlanarFourier.cutoffDiff_le_one
#print axioms PlanarFourier.trueFourierRep_measurable
#print axioms PlanarFourier.trueFourierRep_ae
#print axioms PlanarFourier.trueFourierRep_mem2
#print axioms PlanarFourier.chiMass_ne_top
#print axioms PlanarFourier.chiMoment_ne_top
#print axioms PlanarFourier.commutator_trueRep
#print axioms PlanarFourier.commutator_integrand_int
#print axioms PlanarFourier.commutatorZWeight_joint
#print axioms PlanarFourier.commutator_weighted_CS
#print axioms PlanarFourier.commutator_l2_bound
#print axioms PlanarFourier.commutator_inner_count
#print axioms PlanarFourier.finite_iterated_lintegral
#print axioms PlanarFourier.commutator_finite_sum
#print axioms PlanarFourier.commutator_energy_summable
#print axioms PlanarFourier.T_zero_input
#print axioms PlanarFourier.physicalMul_zero_of_ae
#print axioms PlanarFourier.localized_zero_integer
