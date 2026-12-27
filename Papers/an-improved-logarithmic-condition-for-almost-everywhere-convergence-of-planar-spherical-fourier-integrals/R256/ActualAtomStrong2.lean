import R256.ActualAtomAverage

/-! Exact critical strong L² for the original finite measurable-prefix
atom means of an arbitrary actual square-integrable Hilbert input. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_atom_strong2 (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:MemLp f 2 μ) :
    (∫ x,(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) N)^2 ∂μ)≤
      binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  let q:=actualAtomKernel μ p N a0
  let F:=actualAtomMean μ p f
  let G:=fun r=>(kernelTerminalVariation q N F r).toReal^2
  let K:=fun r=>‖F r‖^2
  let massR:=actualAtomMass μ p []
  have H := actual_kernel_strong2 q a0
    (actualAtomKernel_nonneg μ p N a0) (actualAtomKernel_sum μ p N hp hA a0) N F
  have H' := mul_le_mul_of_nonneg_left H (actualAtomMass_nonneg μ p [])
  change massR * kernelAverage q N [] G ≤ massR * (binaryCriticalD*kernelAverage q N [] K) at H'
  rw [show massR * (binaryCriticalD*kernelAverage q N [] K)=binaryCriticalD*(massR * kernelAverage q N [] K) by ring] at H'
  have hG := actualAtomKernel_integral_label μ p N hp hA a0 G
  have hK := actualAtomKernel_integral_label μ p N hp hA a0 K
  change massR * kernelAverage q N [] G=∫ x,G (p x) ∂μ at hG
  change massR * kernelAverage q N [] K=∫ x,K (p x) ∂μ at hK
  rw [hG,hK] at H'
  have hmass : ∀ᵐ x ∂μ,∀ k≤N,0 < actualAtomMass μ p ((p x).take k) := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk:k≤N
    · exact (actualAtom_prefix_mass_pos_ae μ p k (fun x=>by rw [hp]; exact hk)).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (hk h))
  have hf1 : Integrable f μ := (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
  have hpath : (fun x=>G (p x))=ᵐ[μ] fun x=>(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) N)^2 := by
    filter_upwards [hmass] with x hx
    have hm (k:ℕ) (hk:k≤N) : kernelNodeMean q N F ((p x).take k)=actualAtomMean μ p f ((p x).take k) := by
      apply actualAtomKernel_mean μ p N hp hA a0 f hf1 _ ?_ (hx k hk)
      exact (List.length_take_le _ _).trans hk
    dsimp [G,kernelTerminalVariation,finiteLuxReal]
    rw [discreteIntervalLux_congr_on orliczPsi _ _ (a:=0) (b:=N) (fun k hk=>hm k hk.2)]
  rw [integral_congr_ae hpath] at H'
  have hI := actualAtomMean_sq_integral_le μ p N (fun x=>(hp x).ge) hA f hf
  have htake (x:Ω) : (p x).take N=p x := List.take_of_length_le (hp x).le
  simp only [htake] at hI
  exact H'.trans (mul_le_mul_of_nonneg_left hI binaryCriticalD_nonneg)

end
end R256.Actual
