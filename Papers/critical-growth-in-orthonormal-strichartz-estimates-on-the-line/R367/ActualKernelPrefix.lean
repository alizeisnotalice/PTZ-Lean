import R367.ActualTensor
import R367.ActualKernelHS
import R367.ActualTail
import R367.Schatten
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000
universe u v

lemma hsBudget_ne_top {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)] (D : ℝ) :
    hsBudget (w:=w) D ≠ ⊤ := by
  unfold hsBudget
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (measure_ne_top _ _)

lemma blockBudget_ne_top {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)] (D : ℝ) (m : ℕ) :
    blockBound (w:=w) D m ≠ ⊤ := by
  unfold blockBound
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [div_eq_mul_inv]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)

lemma tailBudget_ne_top {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)] (D : ℝ) (m : ℕ) :
    tailBudget (w:=w) D m ≠ ⊤ := by
  unfold tailBudget
  apply ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (blockBudget_ne_top (w:=w) D m))
  rw [ENNReal.inv_ne_top]
  exact ne_of_gt (tsub_pos_of_lt tailRatio_lt_one)

def tailScalar : ℝ := ((1-tailRatio)⁻¹).toReal

lemma tailBudget_real_sq {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)] (D : ℝ) (m : ℕ) :
    (tailBudget (w:=w) D m).toReal ^ 2 =
      (D^2 * (Real.pi/2) * ((timeEnergy w) univ).toReal / (2:ℝ)^m) * tailScalar^2 := by
  unfold tailBudget tailScalar
  rw [ENNReal.toReal_mul,mul_pow,← ENNReal.toReal_rpow,← Real.rpow_natCast _ (2:ℕ),
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num only [Nat.cast_ofNat,one_div,inv_mul_cancel₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Real.rpow_one]
  unfold blockBound
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg D),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤Real.pi/2),ENNReal.toReal_div,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  ring

def prefixScalar : ℝ := (4*Real.pi + Real.pi*tailScalar^2)/Real.log 2

lemma prefixScalar_pos : 0 < prefixScalar := by
  unfold prefixScalar
  positivity

variable {X : Type u} [MeasurableSpace X] (σ : Measure X) [SFinite σ]
variable (T : X→ℝ) {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)]
variable (D : ℝ) (K : X×X→ℂ)

def kernelPair (g : X→ℂ) : ℂ := ∫ z, K z * (star (g z.1)*g z.2) ∂σ.prod σ

def lateKernel (m : ℕ) : X×X→ℂ := (pairSame (timeEnergy w) T m).indicator K

lemma unit_lp_energy (g : X→ℂ) (h2 : MemLp g 2 σ) (hn : ‖h2.toLp g‖=1) :
    (∫⁻ z,‖g z‖ₑ^2 ∂σ) = 1 := by
  have hfin := (lp_sq_mem_iff σ g h2.1).1 h2
  have h := lp_sq_norm σ g h2
  rw [hn,one_pow] at h
  rw [← ENNReal.ofReal_toReal hfin,← h,ENNReal.ofReal_one]

theorem late_pair_norm (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X,T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹)
    (g : X→ℂ) (hg : Measurable g) (h2 : MemLp g 2 σ) (hn : ‖h2.toLp g‖=1) (m : ℕ) :
    ‖kernelPair σ (lateKernel T (w:=w) K m) g‖ ≤ (tailBudget (w:=w) D m).toReal := by
  let μ := timeEnergy w
  have hgfin := (lp_sq_mem_iff σ g hg.aestronglyMeasurable).1 h2
  have h := tail_pairing_bound σ T D K hT hw hw0 hMarginal hK hdom g hg hgfin m
  rw [unit_lp_energy σ g h2 hn,mul_one] at h
  unfold kernelPair
  apply (norm_integral_le_lintegral_norm _).trans
  have he : (fun z:X×X=>ENNReal.ofReal ‖lateKernel T (w:=w) K m z * (star (g z.1)*g z.2)‖)
      = (pairSame μ T m).indicator (fun z=>‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ)) := by
    funext z
    by_cases hz : z∈pairSame μ T m <;> simp [lateKernel,hz,μ,ofReal_norm,enorm_mul,RCLike.enorm_conj,ENNReal.ofReal_mul,norm_nonneg] 
  rw [he,lintegral_indicator (same_measurable μ T hT m)]
  exact ENNReal.toReal_mono (tailBudget_ne_top (w:=w) D m) h

lemma kernel_pair_integrable (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X,T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹)
    (g : X→ℂ) (hg : Measurable g) (h2 : MemLp g 2 σ) :
    Integrable (fun z:X×X=>K z*(star (g z.1)*g z.2)) (σ.prod σ) := by
  have h := tail_pairing_bound σ T D K hT hw hw0 hMarginal hK hdom g hg
    ((lp_sq_mem_iff σ g hg.aestronglyMeasurable).1 h2) 0
  refine ⟨(show Measurable (fun z:X×X=>K z*(star (g z.1)*g z.2)) by fun_prop).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [enorm_mul]
  simp_rw [show ∀ z:ℂ,‖star z‖ₑ=‖z‖ₑ by intro z; rw [← ofReal_norm,norm_star,ofReal_norm]]
  rw [same_zero,Measure.restrict_univ] at h
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (tailBudget_ne_top (w:=w) D 0))
    (lt_top_iff_ne_top.2 ((lp_sq_mem_iff σ g h2.1).1 h2)))

lemma kernel_pair_split (hT : Measurable T) (g : X→ℂ)
    (hint : Integrable (fun z:X×X=>K z*(star (g z.1)*g z.2)) (σ.prod σ)) (m : ℕ) :
    kernelPair σ K g = kernelPair σ (earlyKernel T (w:=w) K m) g +
      kernelPair σ (lateKernel T (w:=w) K m) g := by
  let μ := timeEnergy w
  let S := pairSame μ T m
  let f := fun z:X×X=>K z*(star (g z.1)*g z.2)
  have he (s:Set (X×X)) : (fun z=> s.indicator K z * (star (g z.1)*g z.2)) = s.indicator f := by
    funext z; by_cases hz : z∈s <;> simp [hz,f]
  change (∫ z,f z ∂σ.prod σ) = _ 
  unfold kernelPair earlyKernel lateKernel
  rw [he,he,integral_indicator (same_measurable μ T hT m).compl,
    integral_indicator (same_measurable μ T hT m)]
  rw [add_comm,integral_add_compl (same_measurable μ T hT m) hint]

/-- The actual orthonormal pairing prefix square estimate on a product kernel,
without a supplied operator decomposition or imposed singular values. -/
theorem actual_kernel_prefix {ι:Type v} (s : Finset ι) (hs : 1≤s.card)
    (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X,T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹)
    (g : ι→X→ℂ) (hg : ∀ i,Measurable (g i)) (h2 : ∀ i,MemLp (g i) 2 σ)
    (ho : Orthonormal ℂ (fun i=>(h2 i).toLp (g i))) :
    ∑ i∈s, ‖kernelPair σ K (g i)‖^2 ≤ prefixScalar * D^2 *
      ((timeEnergy w) univ).toReal * Real.log (1+(s.card:ℝ)) := by
  let N := s.card
  let m := Nat.ceil (Real.log (1+(N:ℝ))/Real.log 2)
  let H := earlyKernel T (w:=w) K m
  let R := lateKernel T (w:=w) K m
  have hh := early_kernel_hs σ T D K hT hw hw0 hMarginal hK hdom m
  have hfin : (∫⁻ z,‖H z‖ₑ^2 ∂σ.prod σ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (hsBudget_ne_top (w:=w) D)) hh
  have hH : MemLp H 2 (σ.prod σ) := (lp_sq_mem_iff _ _ (earlyKernel_measurable T K hT hK m).aestronglyMeasurable).2 hfin
  have hb := actual_kernel_bessel σ s g hg h2 ho H hH
  have hb' : ∑ i∈s,‖kernelPair σ H (g i)‖^2 ≤ (m:ℝ)*D^2*Real.pi*((timeEnergy w) univ).toReal := by
    unfold kernelPair
    refine hb.trans ?_
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (hsBudget_ne_top (w:=w) D)) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,hsBudget,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg D),ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
    convert hreal using 1 <;> ring
  have hterm (i:ι) : ‖kernelPair σ K (g i)‖^2 ≤
      2*‖kernelPair σ H (g i)‖^2 + 2*(tailBudget (w:=w) D m).toReal^2 := by
    have hspl := kernel_pair_split σ T (w:=w) K hT (g i)
      (kernel_pair_integrable σ T D K hT hw hw0 hMarginal hK hdom (g i) (hg i) (h2 i)) m
    rw [hspl]
    have hR := late_pair_norm σ T D K hT hw hw0 hMarginal hK hdom (g i) (hg i) (h2 i) (ho.norm_eq_one i) m
    have hnn := norm_nonneg (kernelPair σ (earlyKernel T (w:=w) K m) (g i))
    have hle := norm_add_le (kernelPair σ (earlyKernel T (w:=w) K m) (g i))
      (kernelPair σ (lateKernel T (w:=w) K m) (g i))
    have hbound : ‖kernelPair σ (earlyKernel T (w:=w) K m) (g i)+kernelPair σ (lateKernel T (w:=w) K m) (g i)‖ ≤
      ‖kernelPair σ H (g i)‖ + (tailBudget (w:=w) D m).toReal := by linarith only [hle,hR]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    nlinarith only [hsq,sq_nonneg (‖kernelPair σ H (g i)‖-(tailBudget (w:=w) D m).toReal)]
  calc
    _ ≤ ∑ i∈s,(2*‖kernelPair σ H (g i)‖^2 + 2*(tailBudget (w:=w) D m).toReal^2) :=
      Finset.sum_le_sum fun i _=>hterm i
    _ = 2* (∑ i∈s,‖kernelPair σ H (g i)‖^2) + 2*(s.card:ℝ)*(tailBudget (w:=w) D m).toReal^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ 2*((m:ℝ)*D^2*Real.pi*((timeEnergy w) univ).toReal) +
        2*(s.card:ℝ)*(tailBudget (w:=w) D m).toReal^2 := by linarith [hb']
    _ ≤ _ := by
      rw [tailBudget_real_sq]
      have ⟨hp,hm⟩ := ceil_log2_bounds N
      change (1+(N:ℝ)) ≤ (2:ℝ)^m at hp
      change (m:ℝ) ≤ Real.log (1+(N:ℝ))/Real.log 2+1 at hm
      have hlog := log_two_le_log_one_add hs
      have hlogp : 0<Real.log 2 := Real.log_pos (by norm_num)
      have hm' : (m:ℝ) ≤ 2*Real.log (1+(N:ℝ))/Real.log 2 := by
        change (m:ℝ) ≤ _
        have hh : 1≤Real.log (1+(N:ℝ))/Real.log 2 := (one_le_div hlogp).2 hlog
        calc (m:ℝ) ≤ Real.log (1+(N:ℝ))/Real.log 2+1 := hm
          _ ≤ Real.log (1+(N:ℝ))/Real.log 2+Real.log (1+(N:ℝ))/Real.log 2 := add_le_add_left hh _
          _ = _ := by ring
      have hN : (N:ℝ)/(2:ℝ)^m ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      let E := D^2 * ((timeEnergy w) univ).toReal
      have hE : 0≤E := by positivity
      change 2*((m:ℝ)*D^2*Real.pi*((timeEnergy w) univ).toReal) + 2*(N:ℝ)*(D^2*(Real.pi/2)*((timeEnergy w) univ).toReal/(2:ℝ)^m*tailScalar^2) ≤ _
      calc
        _ = 2*(m:ℝ)*Real.pi*E + ((N:ℝ)/(2:ℝ)^m)*Real.pi*tailScalar^2*E := by
          dsimp [E]; ring
        _ ≤ 2*(2*Real.log (1+(N:ℝ))/Real.log 2)*Real.pi*E + 1*Real.pi*tailScalar^2*E := by
          gcongr
        _ ≤ 2*(2*Real.log (1+(N:ℝ))/Real.log 2)*Real.pi*E +
            (Real.log (1+(N:ℝ))/Real.log 2)*Real.pi*tailScalar^2*E := by
          gcongr
          exact (one_le_div hlogp).2 hlog
        _ = _ := by dsimp [prefixScalar,E,N]; ring

end
end R367
