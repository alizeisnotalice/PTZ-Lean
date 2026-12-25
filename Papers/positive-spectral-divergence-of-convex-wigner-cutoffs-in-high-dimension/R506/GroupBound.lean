import R506.CapDeletion
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d k : ℕ}
local notation "V" => Phase d

attribute [local fun_prop] continuous_posProj continuous_freqProj

def pairDensity (p q z : V) : ℝ := (wigner (packet (posProj p) (freqProj p))
    (packet (posProj q) (freqProj q)) (posProj z) (freqProj z)).re

theorem density_cont (p q : V) : Continuous (pairDensity p q) := by
  unfold pairDensity; simp_rw [wigner_packets_re,packetPhase]
  fun_prop (disch := first | exact continuous_posProj | exact continuous_freqProj)

theorem density_symmetric (p q z : V) : pairDensity p q z = pairDensity q p z := by
  unfold pairDensity
  rw [wigner_packets_re,wigner_packets_re,add_comm (posProj q) (posProj p),
    add_comm (freqProj q) (freqProj p)]
  rw [show packetPhase (posProj q) (freqProj q) (posProj p) (freqProj p) (posProj z) (freqProj z) =
       -packetPhase (posProj p) (freqProj p) (posProj q) (freqProj q) (posProj z) (freqProj z) by
         simp only [packetPhase,inner_sub_left]; ring]
  rw [mul_neg,Real.cos_neg]

theorem density_diagonal (p z:V) : 0≤pairDensity p p z := wigner_diag_nonneg _ _ _ _

theorem density_neg_integral {R:ℝ} (hR:1≤R) {m u:V} (hu:‖u‖=1)
    (hv:capConstant k / R^(k+3) ≤ (volume (cap R (hscale R) u)).toReal)
    (hneg:∀ z∈cap R (hscale R) u, pairDensity 0 ((2:ℝ) • m) z ≤
      -(peak d * Real.exp (-2*Real.pi)/2)) :
    (∫ z in cap R (hscale R) u, pairDensity 0 ((2:ℝ) • m) z) ≤
      -(peak d * Real.exp (-2*Real.pi)/2) * (capConstant k / R^(k+3)) := by
  let C := cap R (hscale R) u
  have hB : C ⊆ Metric.closedBall 0 R := inter_subset_left
  have hin := (density_cont 0 ((2:ℝ) • m)).continuousOn.integrableOn_compact (μ := (volume:Measure V)) (isCompact_closedBall 0 R)
  have hf : volume C ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hB) measure_closedBall_lt_top)
  let a := -(peak d * Real.exp (-2*Real.pi)/2)
  have ha : a ≤ 0 := by dsimp [a]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg (peak_pos d).le (Real.exp_pos _).le) (by norm_num))
  have h1 : (∫ z in C, pairDensity 0 ((2:ℝ) • m) z) ≤ (∫ _ in C, a) :=
    setIntegral_mono_on (hin.mono_set hB) (integrableOn_const hf) (cap_measurable _ _ _) hneg
  rw [setIntegral_const,smul_eq_mul] at h1
  calc
    _ ≤ volume.real C * a := h1
    _ = a * (volume C).toReal := by rw [mul_comm]; rfl
    _ ≤ _ := mul_le_mul_of_nonpos_left hv ha

/-- Full group lower gain for the actual signed central-satellite cross integral;
the cardinality factor comes from countably additive volume of nonoverlapping caps. -/
theorem negative_group {ι κ : Type*} [Fintype ι] [Fintype κ] {R:ℝ} (hR:1≤R)
    (m:ι→V) (u:ι→κ→V) (hu:∀ i a, ‖u i a‖=1)
    (hd:∀ p q:ι×κ,p≠q → Disjoint (cap R (hscale R) (u p.1 p.2))
      (cap R (hscale R) (u q.1 q.2)))
    (hv:∀ i a, capConstant k / R^(k+3) ≤ (volume (cap R (hscale R) (u i a))).toReal)
    (hneg:∀ i a z, z ∈ cap R (hscale R) (u i a) → pairDensity 0 ((2:ℝ) • m i) z ≤
       -(peak d * Real.exp (-2*Real.pi)/2)) (i:ι) :
    (∫ z in capGroup R (hscale R) u i, pairDensity 0 ((2:ℝ) • m i) z) ≤
      (Fintype.card κ :ℝ)* (-(peak d * Real.exp (-2*Real.pi)/2) * (capConstant k / R^(k+3))) := by
  have hB := (density_cont 0 ((2:ℝ) • m i)).continuousOn.integrableOn_compact (μ := (volume:Measure V)) (isCompact_closedBall 0 R)
  rw [capGroup,integral_fintype_iUnion (fun _=>cap_measurable _ _ _)
    (fun a b hh=>hd (i,a) (i,b) (fun he=>hh (congrArg Prod.snd he)))
    (fun _=>hB.mono_set inter_subset_left)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _=> density_neg_integral hR (hu i a) (hv i a) (hneg i a))
end PTZ.R506
