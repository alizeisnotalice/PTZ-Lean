import R256.ActualKernelDyadic
import R256.ActualDyadicKernelApprox
import R256.ActualFiniteLuxContinuity

/-! Critical strong L² for every finite stochastic transition tree,
including arbitrary real (not necessarily rational or dyadic)
probabilities and arbitrary terminal Hilbert vectors. -/
namespace R256.Actual
open Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem kernelAverage_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (n:ℕ) (w:List α) :
    Tendsto (fun j=>kernelAverage (Q j) n w (F j)) l (𝓝 (kernelAverage q n w f)) := by
  induction n generalizing w with
  |zero=>exact hF w
  |succ n ih=>
    simp only [kernelAverage]
    apply tendsto_finset_sum
    intro a ha
    exact (hQ w a).smul (ih (w++[a]))

theorem kernelNodeMean_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (N:ℕ) (w:List α) :
    Tendsto (fun j=>kernelNodeMean (Q j) N (F j) w) l (𝓝 (kernelNodeMean q N f w)) :=
  kernelAverage_tendsto Q q F f hQ hF (N-w.length) w

theorem kernelTerminalVariation_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (N:ℕ) (p:List α) :
    Tendsto (fun j=>(kernelTerminalVariation (Q j) N (F j) p).toReal) l
      (𝓝 (kernelTerminalVariation q N f p).toReal) :=
  finiteLuxReal_tendsto (fun j k=>kernelNodeMean (Q j) N (F j) (p.take k))
    (fun k=>kernelNodeMean q N f (p.take k)) N
    (fun k hk=>kernelNodeMean_tendsto Q q F f hQ hF N (p.take k))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_kernel_strong2 (q:List α→α→ℝ) (a0:α)
    (hq:∀ w a,0≤q w a) (hs:∀ w,∑ a:α,q w a=1)
    (N:ℕ) (F:List α→H) :
    kernelAverage q N [] (fun p=>(kernelTerminalVariation q N F p).toReal^2)≤
      binaryCriticalD*kernelAverage q N [] (fun p=>‖F p‖^2) := by
  obtain ⟨d,hd⟩ := actual_binary_kernel_approx q a0 hq hs
  let Q := fun L:ℕ=>binaryKernel (L+1) (d L)
  have hF (p:List α) : Tendsto (fun j:ℕ=>(kernelTerminalVariation (Q j) N F p).toReal^2)
      atTop (𝓝 ((kernelTerminalVariation q N F p).toReal^2)) :=
    (kernelTerminalVariation_tendsto Q q (fun _=>F) F hd (fun _=>tendsto_const_nhds) N p).pow 2
  have h1 := kernelAverage_tendsto Q q (fun j p=>(kernelTerminalVariation (Q j) N F p).toReal^2)
    (fun p=>(kernelTerminalVariation q N F p).toReal^2) hd hF N []
  have h2 := (tendsto_const_nhds (x:=binaryCriticalD)).mul
    (kernelAverage_tendsto Q q (fun (_:ℕ) p=>‖F p‖^2) (fun p=>‖F p‖^2) hd
      (fun p=>tendsto_const_nhds) N [])
  exact le_of_tendsto_of_tendsto' h1 h2 (fun L=>actual_kernel_dyadic_strong2 (L+1) (by omega) (d L) N F)

end
end R256.Actual
