import R506.Wigner
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
open scoped ContDiff InnerProductSpace
open Function
noncomputable section
namespace PTZ.R506
variable {d:ℕ}
local notation "V" => Spatial d

/-- Every smooth compactly supported Euclidean function gives an honest
SchwartzMap (including bounds at every derivative order). -/
def compactSchwartz (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (hk:HasCompactSupport f) : SchwartzMap V ℂ where
  toFun := f
  smooth' := hf
  decay' k n := by
    have hc : Continuous (fun x:V => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow _).mul ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)
    have hs : HasCompactSupport (fun x:V=> ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      ((hk.iteratedFDeriv (𝕜:=ℝ) n).norm).mul_left
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C,fun x=>(le_abs_self _).trans (hC x)⟩

theorem packet_smooth (a b:V) : ContDiff ℝ ∞ (packet a b) := by
  unfold packet
  have hn : ContDiff ℝ ∞ (fun t:V => ‖t-a‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hi : ContDiff ℝ ∞ (fun t:V => ⟪b,t-(1/2:ℝ) • a⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  simp_rw [← Complex.ofReal_pow]
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hn)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)).mul contDiff_const)).cexp

/-- Smooth cutoffs equal to one on larger and larger balls. -/
def truncateBump (n:ℕ) : ContDiffBump (0:V) where
  rIn := n+1
  rOut := n+2
  rIn_pos := by positivity
  rIn_lt_rOut := by push_cast; linarith

def truncateSchwartz (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (n:ℕ) : SchwartzMap V ℂ :=
  compactSchwartz (fun t=>(truncateBump (d:=d) n t:ℂ)*f t)
    ((Complex.ofRealCLM.contDiff.comp ((truncateBump (d:=d) n).contDiff)).mul hf)
    (((truncateBump (d:=d) n).hasCompactSupport.comp_left (by simp : (Complex.ofReal 0)=0)).mul_right)

@[simp] theorem truncateSchwartz_apply (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (n:ℕ) (x:V) :
    truncateSchwartz f hf n x = (truncateBump (d:=d) n x:ℂ)*f x := rfl
end PTZ.R506
