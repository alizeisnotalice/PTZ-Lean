import AcuteSets.OuterMinorant
import AcuteSets.RationalBeta
import AcuteSets.GainMonotone
import AcuteSets.RatCertificate

noncomputable section
namespace AcuteSets
open Set MeasureTheory
attribute [local irreducible] Certificate.K Certificate.b Certificate.term Certificate.blockSum apertureBeta
set_option maxHeartbeats 500000

theorem certified_K_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) {b : ℚ} (hb : 0≤b) :
    (Certificate.K b:ℝ)≤outGainReal μ paperT paperH b+inGainReal μ paperT paperH b := by
  by_cases he : b=0
  · rw [he,Certificate.K,if_pos rfl,Rat.cast_zero]
    have h1 : 0≤outGainReal μ paperT paperH (0:ℝ) := by
      rw [←outGainReal_eq μ hμ (by norm_num [paperT]) (by norm_num [paperH]) (by norm_num)]
      positivity
    have h2 : 0≤ inGainReal μ paperT paperH (0:ℝ) := by
      rw [←inGainReal_eq μ (by norm_num [paperT]) (by norm_num [paperH]) (by norm_num)]
      positivity
    exact add_nonneg h1 h2
  · have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm he)
    have hi := interior_rational_minorant μ hμ hstop hb'
    have ho := exterior_rational_minorant μ hμ hstop hb'
    let a : ℚ := max 0 (b*(1-1/Certificate.P (Certificate.h/b) 12-Certificate.h))
    let o : ℚ := max 0 (b*(3819-3815*Certificate.mills (Certificate.q+Certificate.t/b))/10000)
    have hK : Certificate.K b=19*a/50+a*a/(5*Certificate.t)+o := by rw [Certificate.K,if_neg he]
    rw [hK]
    push_cast
    have ht : (Certificate.t:ℝ)=paperT := by norm_num [Certificate.t,paperT]
    rw [ht]
    exact (add_le_add hi ho).trans_eq (add_comm _ _)

theorem certified_floor_le (j : ℕ) : (Certificate.term j:ℝ)/(10^8:ℝ)≤(Certificate.K (Certificate.b ((j:ℚ)/2000)):ℝ) := by
  have hf := Int.floor_le (10^8*Certificate.K (Certificate.b ((j:ℚ)/2000)))
  change (Rat.floor (10^8*Certificate.K (Certificate.b ((j:ℚ)/2000))):ℚ)≤_ at hf
  rw [←Certificate.term] at hf
  have h : (Certificate.term j:ℝ)≤(10^8:ℝ)*(Certificate.K (Certificate.b ((j:ℚ)/2000)):ℝ) := by exact_mod_cast hf
  exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using h)

theorem gain_on_rectangle (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ)
    {j : ℕ} (hj0 : 1000≤j) (hj1 : j≤1998) {f : ℝ} (hf : f∈Icc ((j:ℝ)/2000) (((j+1:ℕ):ℝ)/2000)) :
    (Certificate.term j:ℝ)/(10^8:ℝ)≤gainIntegrand μ f := by
  let r : ℚ := (j:ℚ)/2000
  let b := Certificate.b r
  have hr0 : 0≤r := by dsimp [r];positivity
  have hr1 : r≤1 := by dsimp [r];apply (div_le_iff₀ (by norm_num)).mpr;exact_mod_cast (show j≤2000 by omega)
  have hbb : 0≤b := rational_beta_nonneg r
  have hb : 0≤(b:ℝ) := by exact_mod_cast hbb
  have hβ := rational_beta_le_aperture hr0 hr1
  have hcast : (r:ℝ)=(j:ℝ)/2000 := by dsimp [r];push_cast;rfl
  have hf0 : (1/2:ℝ)≤(r:ℝ) := by
    rw [hcast]
    have hj : (1000:ℝ)≤j := by exact_mod_cast hj0
    linarith
  have hf1 : f≤1 := by
    have hj : (((j+1:ℕ):ℝ))≤1999 := by exact_mod_cast (show j+1≤1999 by omega)
    linarith [hf.2]
  have hrf : (r:ℝ)≤f := by rw [hcast];exact hf.1
  have hβ' := apertureBeta_mono hf0 hrf hf1
  have hbc : (b:ℝ)≤apertureBeta f := hβ.trans hβ'
  have ht : 0<paperT := by norm_num [paperT]
  have hh : 0≤paperH := by norm_num [paperH]
  have ho := outGainReal_mono μ hμ ht hh hb hbc
  have hi := inGainReal_mono μ ht hh hb hbc
  exact (certified_floor_le j).trans ((certified_K_lower μ hμ hstop hbb).trans (add_le_add ho hi))

theorem gain_rectangle_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) {j : ℕ} (hj0 : 1000≤j) (hj1 : j≤1998) :
    (Certificate.term j:ℝ)/(2000*10^8:ℝ)≤∫ f in ((j:ℝ)/2000)..(((j+1:ℕ):ℝ)/2000),gainIntegrand μ f := by
  have hle : (j:ℝ)/2000≤((j+1:ℕ):ℝ)/2000 := by push_cast;linarith
  have h := intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _) (gainIntegrand_interval_integrable μ hμ hle)
    (fun f hf=>gain_on_rectangle μ hμ hstop hj0 hj1 hf)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  push_cast at h ⊢
  have he : ((j:ℝ)+1)/2000-(j:ℝ)/2000=1/2000 := by ring
  rw [he] at h
  convert h using 1 <;> ring

theorem blockSum_single (j : ℕ) : Certificate.blockSum j 1=Certificate.term j := by
  unfold Certificate.blockSum
  simp

/-- Exact sum of every original continuous rectangle, with no sampling
or replacing the integral by a finite model. -/
theorem all_gain_rectangles (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) (j n : ℕ) (hj0 : 1000≤j) (hj1 : j+n≤1999) :
    (Certificate.blockSum j n:ℝ)/(2000*10^8:ℝ)≤∫ f in ((j:ℝ)/2000)..(((j+n:ℕ):ℝ)/2000),gainIntegrand μ f := by
  induction n with
  | zero => rw [Certificate.blockSum];simp
  | succ n ih =>
    have h := ih (by omega)
    have hn : j+n≤1998 := by omega
    have hs := gain_rectangle_integral μ hμ hstop (show 1000≤j+n by omega) hn
    have hle : (j:ℝ)/2000≤((j+n:ℕ):ℝ)/2000 := by
      push_cast
      have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
      linarith
    have hle' : ((j+n:ℕ):ℝ)/2000≤((j+n+1:ℕ):ℝ)/2000 := by push_cast;linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (gainIntegrand_interval_integrable μ hμ hle) (gainIntegrand_interval_integrable μ hμ hle')
    rw [show j+n.succ=j+n+1 by omega,←hsplit,Certificate.blockSum_append,blockSum_single,Int.cast_add,add_div]
    exact add_le_add h hs

/-- Literal integral lower bound equal to the original 999-rectangle
integer sum, with all endpoints within the original mass interval. -/
theorem combinedGain_paper_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ) {ρ : ℝ} (hρ : (1999/2000:ℝ)≤ρ) :
    (135669931/100000000000:ℝ)≤combinedGain μ ρ paperT paperH := by
  have h := all_gain_rectangles μ hμ hstop 1000 999 (by norm_num) (by norm_num)
  rw [Certificate.original_total] at h
  norm_num at h
  change (135669931/100000000000:ℝ)≤∫ f in (1/2:ℝ)..ρ,gainIntegrand μ f
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (gainIntegrand_interval_integrable μ hμ (by norm_num : (1/2:ℝ)≤1999/2000)) (gainIntegrand_interval_integrable μ hμ hρ)
  rw [←hsplit]
  have hnon : 0≤∫ f in (1999/2000:ℝ)..ρ,gainIntegrand μ f := intervalIntegral.integral_nonneg hρ (fun _ _=>gainIntegrand_nonneg μ hμ _)
  linarith

end AcuteSets
