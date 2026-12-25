import R17.LayercakeStrong
import R17.ActualMaxTail

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual strong L^p moment bound for the real representative of the
continuum aperture Hardy–Littlewood maximal operator on every
integrable measurable nonnegative real input, p>1. The proof uses the
genuine verified Vitali weak (1,1), actual high-part truncation and
the layer cake/Tonelli receiver. No abstract strong-type assumption. -/
theorem actual_maximal_strong_rpow {f:X d→ℝ} (hf:Measurable f)
    (hfi:Integrable f volume) (hfn:∀x,0≤f x)
    {α p:ℝ} (hα:0≤α) (hp:1<p) :
    (∫⁻x,ENNReal.ofReal ((maxReal α f x)^p) ∂volume)≤
      ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))*
        ∫⁻x,ENNReal.ofReal (f x^p) ∂volume := by
  have hm : Measurable (maxReal α f) :=
    (R136.posMax_measurable hα (fun z=>ENNReal.ofReal (f z))).ennreal_toReal
  exact strong_from_truncated_tail hf hm hfn (fun _=>ENNReal.toReal_nonneg)
    hp (by positivity) (fun t ht=>actualMax_tail_bound hf hfi hfn hα ht)

end
end R17
