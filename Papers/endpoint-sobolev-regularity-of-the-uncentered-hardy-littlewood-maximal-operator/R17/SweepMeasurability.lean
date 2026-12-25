import R17.SweptKernel
import R17.MovingTerm

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 800000
variable {d:ℕ}

theorem sweptKernel_measurable {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ)
    (ε:ℝ) (v:X d) (t:ℝ) :
    Measurable (fun y:X d=>sweptKernel f κ ε v y t) := by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 t)
  let F:X d×ℝ→ℝ:=fun p=>centerKernel f κ (ε*p.2) (p.1+p.2 • v)
  let M:X d×ℝ→ℝ×X d:=fun p=>(ε*p.2,p.1+p.2 • v)
  have hm : Continuous M := by dsimp [M];fun_prop
  have hF:Measurable F := (centerKernel_measurable_param hf hκ).comp hm.measurable
  have hsm : StronglyMeasurable F := hF.stronglyMeasurable
  have hInt : StronglyMeasurable (fun y:X d=>∫ l,F (y,l) ∂ν) :=
    hsm.integral_prod_right' (ν:=ν)
  exact hInt.measurable

variable [Nonempty (Fin d)]

theorem actualMovingTerm_measurable {f:X d→ℝ} (hf:Measurable f)
    (c w b:X d) (r ε t:ℝ) :
    Measurable (actualMovingTerm f c w b r ε t) := by
  unfold actualMovingTerm
  apply sweptKernel_measurable hf
  exact (ballDensity_measurable d r).comp (continuous_id.sub continuous_const).measurable

end
end R17
