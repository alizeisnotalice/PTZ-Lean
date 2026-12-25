import R506.Mass
import Mathlib.MeasureTheory.Measure.OpenPos
open MeasureTheory Filter Set Complex
open scoped ComplexConjugate
noncomputable section
namespace PTZ.R506
variable {d : ℕ}
local notation "V" => Spatial d

theorem mass_smul_real (t:ℝ) (f:V→ℂ) : mass (fun x=>(t:ℂ)*f x) = t^2*mass f := by
  simp only [mass,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_const_mul]

theorem signed_smul_real (E:Set (Phase d)) (t:ℝ) (f:V→ℂ) :
    signedCutoff E (fun x=>(t:ℂ)*f x)=t^2*signedCutoff E f := by
  have h1 (x ξ:V) : wigner (fun z=>(t:ℂ)*f z) (fun z=>(t:ℂ)*f z) x ξ = (t^2:ℝ)*wigner f f x ξ := by
    unfold wigner; rw [← integral_const_mul]; apply integral_congr_ae
    filter_upwards with y
    rw [map_mul,Complex.conj_ofReal]; push_cast; ring
  simp only [signedCutoff,h1,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    integral_const_mul]
    
theorem signed_zero_of_zero_mass (f:V→ℂ) (hc:Continuous f) (hf:MemLp f 2 volume) (hz:mass f=0)
    (E:Set (Phase d)) : signedCutoff E f=0 := by
  have ht := (integral_eq_zero_iff_of_nonneg (f:=fun t=>‖f t‖^2) (fun _=>sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)).mp hz
  have he : (fun t:V=> ‖f t‖^2) = (0:V→ℝ) :=
    Measure.eq_of_ae_eq ht (hc.norm.pow _) continuous_const
  have hz' : f = fun _=>0 := by
    ext t
    have h : ‖f t‖^2=0 := congrFun he t
    simpa using h
  rw [hz']; simp [signedCutoff,wigner]

/-- Normalization inside the actual Schwartz space. No positivity or spectral
assumption is made beyond the tested strict integral gain. -/
theorem normalize_schwartz {E:Set (Phase d)} (f:SchwartzMap V ℂ) {a:ℝ} (ha:0≤a)
    (h : a*mass f < signedCutoff E f) :
    ∃ g : SchwartzMap V ℂ, mass g=1 ∧ a < signedCutoff E g := by
  have hm : 0 ≤ mass f := integral_nonneg fun x=>sq_nonneg _
  have hf : MemLp (f:V→ℂ) 2 volume := f.memLp 2 volume
  have hn : 0 < mass f := by
    apply lt_of_le_of_ne hm
    intro hc
    rw [signed_zero_of_zero_mass f f.continuous hf hc.symm E,← hc,mul_zero] at h
    exact lt_irrefl _ h
  let t := (Real.sqrt (mass f))⁻¹
  have ht : t^2*mass f=1 := by
    dsimp [t]; rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  refine ⟨t • f,?_,?_⟩
  · change mass (fun x=>(t:ℂ)*f x)=1
    rw [mass_smul_real,ht]
  · change a < signedCutoff E (fun x=>(t:ℂ)*f x)
    rw [signed_smul_real]
    have htp : 0<t^2 := by dsimp [t]; positivity
    calc
      _ = t^2*(a*mass f) := by linear_combination -a * ht
      _ < _ := mul_lt_mul_of_pos_left h htp
end PTZ.R506
