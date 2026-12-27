import PlanarFourier.OSTWeightedPackets
import PlanarFourier.OSTFiniteGram
import PlanarFourier.OSTTimeWeightIntegral
import PlanarFourier.OSTRealSchwartzPairing
namespace PlanarFourier.OST
open Set MeasureTheory Finset Real Complex Filter
open scoped Classical BigOperators ENNReal SchwartzMap ComplexConjugate
noncomputable section

lemma orthogonal_bessel_of_uniform_norm {ι H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]
    (A:Finset ι)(v:ι→H)(f:H)(B:ℝ)(hB:0≤B)
    (hNorm:∀ i∈A,‖v i‖^2≤B)
    (hOrth:(A:Set ι).Pairwise (fun i j=>inner ℂ (v i) (v j)=0)):
    ∑ i∈A,‖inner ℂ (v i) f‖^2≤B*‖f‖^2:=by
  classical
  let c (i:ι):ℂ:=inner ℂ (v i) f
  let W:ℝ:=∑ i∈A,‖c i‖^2
  let y:H:=∑ i∈A,c i • v i
  have hy : ‖y‖^2≤B*W:=by
    refine (finite_synthesis_gram A v c).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show (∑ j∈A,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖)=‖c i‖^2*‖v i‖^2 from by
      rw [sum_eq_single_of_mem i hi (fun j hj hji=>by rw [hOrth hi hj hji.symm,norm_zero,mul_zero])]
      rw [←inner_self_re_eq_norm,inner_self_eq_norm_sq]
      ring]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hNorm i hi) (sq_nonneg _)
  have he:‖inner ℂ y f‖=W:=by
    have hh (z:ℂ):star z*z=((‖z‖^2:ℝ):ℂ):=by
      rw [mul_comm]
      simpa only [←Complex.sq_norm] using Complex.mul_conj z
    have hsum:inner ℂ y f=(W:ℂ):=by
      unfold y W
      rw [sum_inner,Complex.ofReal_sum]
      apply sum_congr rfl
      intro i hi
      rw [inner_smul_left]
      change star (c i)*c i=_
      exact hh _
    rw [hsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤W by unfold W;exact sum_nonneg (fun _ _=>sq_nonneg _))]
  have hw:0≤W:=sum_nonneg (fun _ _=>sq_nonneg _)
  have h1:W≤‖y‖*‖f‖:=by rw [←he];exact norm_inner_le_norm _ _
  have h2:W^2≤B*W*‖f‖^2:=(pow_le_pow_left₀ hw h1 2).trans (by
    rw [mul_pow];exact mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  change W≤B*‖f‖^2
  by_cases hz:W=0
  · rw [hz];positivity
  have hp:0<W:=lt_of_le_of_ne hw (Ne.symm hz)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h2]

lemma weightedVector_orthogonal {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:separated S)
    {P Q:MultiTile ρ}(hP:P∈S)(hQ:Q∈S)(hTime:P.time=Q.time)(hne:P≠Q):
    inner ℂ (weightedVector P) (weightedVector Q)=0:=by
  apply real_inverse_orthogonal (A:=packetBand P) (B:=packetBand Q)
  · apply Set.disjoint_left.mpr
    intro x hp hq
    have hf:=overlap_same_scale_freq_eq hS hP hQ (congrArg Dyadic.len hTime) ⟨x,hp,hq⟩
    exact hne (MultiTile.ext hTime hf)
  · exact fun x hx=>weightedFrequency_outside P hx
  · exact fun x hx=>weightedFrequency_outside Q hx

/-- The literal Lebesgue L² energy on the real time line. This
matches the planar project's generic energy definition by reduction;
it keeps the OST model independent of the heavy planar dependencies. -/
def timeEnergy (μ:Measure ℝ)(f:ℝ→ℂ):ℝ≥0∞:=∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂μ

lemma timeEnergy_congr {μ:Measure ℝ}{f g:ℝ→ℂ}(h:f=ᵐ[μ]g):timeEnergy μ f=timeEnergy μ g:=by
  unfold timeEnergy
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma timeL2_norm_sq_integral (f:TimeL2):‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2
    rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma timeL2_energy (f:TimeL2):timeEnergy volume f=ENNReal.ofReal (‖f‖^2):=by
  unfold timeEnergy
  have hInt:Integrable (fun x=>‖f x‖^2):=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>sq_nonneg _)),←timeL2_norm_sq_integral]

theorem uniform_weightedVector_norm:
    ∃ B:ℝ,0<B∧∀ ρ:TreeClass,∀ P:MultiTile ρ,‖weightedVector P‖^2≤B:=by
  obtain ⟨C,hC,h⟩:=uniform_weightedPacket_decay 4
  let B:=C^2*512+1
  refine ⟨B,by unfold B;positivity,fun ρ P=>?_⟩
  have hpoint (x:ℝ):ENNReal.ofReal (‖weightedSchwartz P x‖^2)≤
      ENNReal.ofReal (C^2)*timeWeight P.time 8 x:=by
    unfold timeWeight timeWeightReal
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (norm_nonneg _) (h ρ P x) 2).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt P.time.len_pos.le,←pow_mul,
      Real.rpow_neg (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) P.time.len_pos.le)),Real.rpow_natCast]
    norm_num only [show (4:ℕ)*2=8 by decide]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
  have he := lintegral_mono (μ:=(volume:Measure ℝ)) hpoint
  rw [lintegral_const_mul _ (timeWeight_measurable _ _)] at he
  have hb:=he.trans (mul_le_mul_left' (timeWeight8_integral P.time) _)
  have hnorm : (∫⁻ x,ENNReal.ofReal (‖weightedSchwartz P x‖^2))=ENNReal.ofReal (‖weightedVector P‖^2):=by
    change timeEnergy volume (weightedSchwartz P)=_
    have hAE : (fun x:ℝ=>weightedVector P x)=ᵐ[volume] (weightedSchwartz P:ℝ→ℂ) :=
      SchwartzMap.coeFn_toLp (weightedSchwartz P) 2 volume
    rw [←timeEnergy_congr hAE,timeL2_energy]
  have hprod:ENNReal.ofReal (C^2)*(512:ℝ≥0∞)=ENNReal.ofReal (C^2*512):=by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    norm_num
  rw [hnorm,hprod] at hb
  have hreal:‖weightedVector P‖^2≤C^2*512:=(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  unfold B
  linarith

def weightedInputFn (I:Dyadic)(f:TimeL2)(x:ℝ):ℂ:=smallWeight I x • f x

lemma weightedInput_memLp (I:Dyadic)(f:TimeL2):MemLp (weightedInputFn I f) 2 volume:=by
  have hf:=Lp.memLp f
  apply hf.of_le
  · exact ((by unfold smallWeight polyWeight;fun_prop : Measurable (smallWeight I)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
  · filter_upwards with x
    unfold weightedInputFn
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤smallWeight I x from inv_nonneg.mpr (polyWeight_pos _ _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (smallWeight_le I x)

def weightedInput (I:Dyadic)(f:TimeL2):TimeL2:=(weightedInput_memLp I f).toLp _

lemma packetCoeff_weighted {ρ:TreeClass}(P:MultiTile ρ)(f:TimeL2):
    packetCoefficient f P=inner ℂ (weightedVector P) (weightedInput P.time f):=by
  unfold packetCoefficient
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (tileSchwartz P) 2 volume,
    SchwartzMap.coeFn_toLp (weightedSchwartz P) 2 volume,
    MemLp.coeFn_toLp (weightedInput_memLp P.time f)] with x hp hq hf
  change inner ℂ (tileVector P x) (f x)=inner ℂ (weightedVector P x) (weightedInput P.time f x)
  unfold tileVector weightedVector weightedInput
  rw [hp,hq,hf,weightedSchwartz_formula]
  unfold weightedInputFn
  change inner ℂ (tilePhysical P x) (f x)=
    inner ℂ ((polyWeight P.time x:ℂ)•tilePhysical P x) ((smallWeight P.time x:ℂ)•f x)
  rw [inner_smul_left,inner_smul_right]
  change inner ℂ (tilePhysical P x) (f x)=
    conj (polyWeight P.time x:ℂ)*((smallWeight P.time x:ℂ)*inner ℂ (tilePhysical P x) (f x))
  rw [Complex.conj_ofReal]
  unfold smallWeight
  rw [Complex.ofReal_inv]
  have hn:(polyWeight P.time x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (polyWeight_pos P.time x).ne'
  field_simp [hn] <;> ring

theorem actual_same_time_weighted_bessel {ρ:TreeClass}(S:Finset (MultiTile ρ))(I:Dyadic)
    (hS:separated S)(hTime:∀ P∈S,P.time=I)(f:TimeL2)
    (B:ℝ)(hB:0<B)(hNorm:∀ ρ:TreeClass,∀ P:MultiTile ρ,‖weightedVector P‖^2≤B):
    ∑ P∈S,‖packetCoefficient f P‖^2≤B*‖weightedInput I f‖^2:=by
  have hOrth:(S:Set (MultiTile ρ)).Pairwise (fun P Q=>inner ℂ (weightedVector P) (weightedVector Q)=0):=by
    intro P hP Q hQ hne
    exact weightedVector_orthogonal hS hP hQ ((hTime P hP).trans (hTime Q hQ).symm) hne
  have he:=orthogonal_bessel_of_uniform_norm S weightedVector (weightedInput I f) B hB.le (fun P _=>hNorm ρ P) hOrth
  refine le_trans ?_ he
  apply sum_le_sum
  intro P hP
  rw [packetCoeff_weighted,hTime P hP]

end
end PlanarFourier.OST
