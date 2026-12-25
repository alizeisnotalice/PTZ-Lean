import R210.RadialBesselODE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def by0(s:ℝ):ℝ:=Real.sqrt s*bessel0 s
def bp0(s:ℝ):ℝ:=bessel0 s/(2*Real.sqrt s)-bk*(Real.sqrt s*bessel1 s)
def bEnergy(s:ℝ):ℝ:=(bp0 s)^2+bk^2*(by0 s)^2
def bFlux(s:ℝ):ℝ:=by0 s*bp0 s

lemma by0_deriv {s:ℝ}(hs:0<s):HasDerivAt by0 (bp0 s) s:=by
  convert (Real.hasDerivAt_sqrt hs.ne').mul (bessel0_deriv s) using 1
  unfold bp0
  ring

lemma bp0_deriv {s:ℝ}(hs:0<s):HasDerivAt bp0 (-(bk^2+1/(4*s^2))*by0 s) s:=by
  have hS:=Real.hasDerivAt_sqrt hs.ne'
  have hS0:Real.sqrt s≠0:=(Real.sqrt_pos.mpr hs).ne'
  have H1:HasDerivAt (fun x:ℝ=>bessel0 x/(2*Real.sqrt x))
      (((-bk*bessel1 s)*(2*Real.sqrt s)-bessel0 s*(2*(1/(2*Real.sqrt s))))/(2*Real.sqrt s)^2) s:=
    (bessel0_deriv s).div (hS.const_mul 2) (by positivity)
  have H2:HasDerivAt (fun x:ℝ=>bk*(Real.sqrt x*bessel1 x))
      (bk*((1/(2*Real.sqrt s))*bessel1 s+Real.sqrt s*(bk*bessel0 s-bessel1 s/s))) s:=
    (hS.mul (bessel1_deriv_ode hs)).const_mul bk
  convert H1.sub H2 using 1
  unfold by0
  field_simp [hs.ne',hS0]
  ring_nf
  rw [show (Real.sqrt s)^5=s^2*Real.sqrt s by rw [show (5:ℕ)=2*2+1 by norm_num,pow_add,pow_mul,Real.sq_sqrt hs.le,pow_one],
    show (Real.sqrt s)^3=s*Real.sqrt s by rw [show (3:ℕ)=2+1 by norm_num,pow_add,Real.sq_sqrt hs.le,pow_one]]
  ring

lemma bEnergy_deriv {s:ℝ}(hs:0<s):HasDerivAt bEnergy (-(by0 s*bp0 s)/(2*s^2)) s:=by
  have H:HasDerivAt (fun x=>bp0 x^2+bk^2*by0 x^2)
      (2*bp0 s*(-(bk^2+1/(4*s^2))*by0 s)+bk^2*(2*by0 s*bp0 s)) s:=by
    convert ((bp0_deriv hs).pow 2).add (((by0_deriv hs).pow 2).const_mul (bk^2)) using 1 <;> ring
  convert H using 1
  field_simp [hs.ne']
  ring

lemma bFlux_deriv {s:ℝ}(hs:0<s):HasDerivAt bFlux ((bp0 s)^2-(bk^2+1/(4*s^2))*(by0 s)^2) s:=by
  convert (by0_deriv hs).mul (bp0_deriv hs) using 1
  ring

lemma bEnergy_nonneg(s:ℝ):0≤bEnergy s:=by unfold bEnergy;positivity
lemma bFlux_bound(s:ℝ):|bFlux s|≤bEnergy s:=by
  unfold bEnergy bFlux
  rw [abs_mul]
  have hk:1≤bk^2:=one_le_pow₀ bk_one
  have H:|by0 s| * |bp0 s|≤((by0 s)^2+(bp0 s)^2)/2:=by
    nlinarith [sq_nonneg (|by0 s| - |bp0 s|),sq_abs (by0 s),sq_abs (bp0 s)]
  have H1:=mul_le_mul_of_nonneg_right hk (sq_nonneg (by0 s))
  nlinarith [sq_nonneg (bp0 s),sq_nonneg (by0 s)]

lemma bEnergy_deriv_two_sided {s:ℝ}(hs:0<s):
    -(bEnergy s/s^2)≤-(by0 s*bp0 s)/(2*s^2)∧
      -(by0 s*bp0 s)/(2*s^2)≤bEnergy s/s^2:=by
  have H:=bFlux_bound s
  have h1:=abs_le.mp H
  change -bEnergy s≤by0 s*bp0 s ∧ by0 s*bp0 s≤bEnergy s at h1
  constructor
  · apply (le_div_iff₀ (by positivity:0<2*s^2)).mpr
    have he:-(bEnergy s/s^2)*(2*s^2)= -2*bEnergy s:=by field_simp <;> ring
    rw [he]
    linarith [h1.2,bEnergy_nonneg s]
  · apply (div_le_iff₀ (by positivity:0<2*s^2)).mpr
    have he:bEnergy s/s^2*(2*s^2)=2*bEnergy s:=by field_simp <;> ring
    rw [he]
    linarith [h1.1,bEnergy_nonneg s]

lemma bEnergy_positive_some:∃s:ℝ,0<s∧s<1∧0<bEnergy s:=by
  have H:ContinuousAt bessel0 0:=bessel0_continuous.continuousAt
  have hT:Tendsto bessel0 (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←bessel0_zero];exact H.tendsto.mono_left nhdsWithin_le_nhds
  have hV:=hT.eventually (Ioi_mem_nhds (by norm_num:0<(1:ℝ)))
  have hU:Ioo (0:ℝ) 1∈𝓝[>] 0:=by
    rw [show Ioo (0:ℝ) 1=Iio 1∩Ioi 0 by ext x;simp [and_comm]]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:0<(1:ℝ)))) self_mem_nhdsWithin
  obtain ⟨s,hS,hU⟩:=(hV.and hU).exists
  have hs:0<s:=hU.1
  have hPos:0<bessel0 s:=hS
  refine ⟨s,hs,hU.2,?_⟩
  unfold bEnergy by0
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos bk_pos) (sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hs) hPos)))

lemma bEnergy_uniform:
    ∃m M:ℝ,0<m∧0<M∧∀s:ℝ,1≤s→m≤bEnergy s∧bEnergy s≤M:=by
  obtain ⟨s₀,hs₀,hs₀1,hE₀⟩:=bEnergy_positive_some
  let lo:=fun s:ℝ=>Real.exp (-s⁻¹)*bEnergy s
  let hi:=fun s:ℝ=>Real.exp s⁻¹*bEnergy s
  have loD:∀s:ℝ,0<s→HasDerivAt lo (Real.exp (-s⁻¹)*(bEnergy s/s^2-(by0 s*bp0 s)/(2*s^2))) s:=by
    intro s hs
    have H:HasDerivAt (fun s:ℝ=> -s⁻¹) ((s^2)⁻¹) s:=by simpa using (hasDerivAt_inv hs.ne').neg
    convert H.exp.mul (bEnergy_deriv hs) using 1 <;> simp only [lo,div_eq_mul_inv] <;> ring
  have hiD:∀s:ℝ,0<s→HasDerivAt hi (Real.exp s⁻¹*(-bEnergy s/s^2-(by0 s*bp0 s)/(2*s^2))) s:=by
    intro s hs
    convert (hasDerivAt_inv hs.ne').exp.mul (bEnergy_deriv hs) using 1 <;> simp only [hi,div_eq_mul_inv] <;> ring
  have hlo:MonotoneOn lo (Ioi 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact (fun s hs=>(loD s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (loD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsp:0<s:=interior_subset hs
      rw [(loD s hsp).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by
        have H:=(bEnergy_deriv_two_sided hsp).1
        simp only [neg_div] at H
        linarith)
  have hhi:AntitoneOn hi (Ioi 0):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact (fun s hs=>(hiD s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hiD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsp:0<s:=interior_subset hs
      rw [(hiD s hsp).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have H:=(bEnergy_deriv_two_sided hsp).2
        simp only [neg_div] at H
        rw [neg_div]
        linarith)
  refine ⟨lo s₀,hi s₀,by unfold lo;positivity,by unfold hi;positivity,?_⟩
  intro s hs
  have hp:0<s:=lt_of_lt_of_le zero_lt_one hs
  have h1:=hlo hs₀ hp (hs₀1.le.trans hs)
  have h2:=hhi hs₀ hp (hs₀1.le.trans hs)
  have he1:Real.exp (-s⁻¹)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
  have he2:1≤Real.exp s⁻¹:=Real.one_le_exp_iff.mpr (inv_nonneg.mpr hp.le)
  constructor
  · apply h1.trans
    unfold lo
    simpa using mul_le_mul_of_nonneg_right he1 (bEnergy_nonneg s)
  · apply le_trans _ h2
    unfold hi
    simpa using mul_le_mul_of_nonneg_right he2 (bEnergy_nonneg s)

end
end R210.Actual
