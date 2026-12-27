import Mathlib.Analysis.Distribution.FourierSchwartz
namespace PlanarFourier
open MeasureTheory Complex
open scoped FourierTransform
noncomputable section
def cis2pi (u:ℝ):ℂ:=Complex.exp (↑(2*Real.pi*u)*Complex.I)

lemma cis2pi_norm (u:ℝ):‖cis2pi u‖=1:=by simp [cis2pi,Complex.norm_exp]
lemma cis2pi_add (u v:ℝ):cis2pi (u+v)=cis2pi u*cis2pi v:=by
  unfold cis2pi
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

def lineInverse (h:ℝ → ℂ)(t:ℝ):ℂ:=∫ s,cis2pi (s*t)*h s

end
end PlanarFourier
