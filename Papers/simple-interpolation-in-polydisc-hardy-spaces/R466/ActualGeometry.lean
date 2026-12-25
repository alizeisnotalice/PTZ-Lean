import R466.ActualStrongMaximal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace R466
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

abbrev Torus1:=AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
def circlePoint (x:Torus1):ℂ := x.toCircle
theorem circlePoint_norm (x:Torus1):‖circlePoint x‖=1:=Circle.norm_coe _
theorem circlePoint_add (x y:Torus1):circlePoint (x+y)=circlePoint x*circlePoint y := by
  unfold circlePoint
  rw [AddCircle.toCircle_add,Circle.coe_mul]

theorem circle_volume (x:Torus1) (r:ℝ):volume (closedBall x r)=ENNReal.ofReal (min 1 (2*r)) :=
  AddCircle.volume_closedBall 1 r

theorem circle_volume_doubling (x:Torus1) (r:ℝ) (hr:0≤r):
    volume (closedBall x (4*r)) ≤ 4*volume (closedBall x r) := by
  simp only [circle_volume]
  rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h:2*r≤1
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by ring_nf; rfl)
  · rw [min_eq_left (le_of_not_ge h)]; exact (min_le_left _ _).trans (by norm_num)

def areaMeasure : Measure ℂ := (ENNReal.ofReal (1/Real.pi)) • volume

theorem area_volume (x:ℂ) (r:ℝ) (hr:0≤r):areaMeasure (closedBall x r)=ENNReal.ofReal (r^2) := by
  rw [areaMeasure,Measure.smul_apply,Complex.volume_closedBall,smul_eq_mul]
  rw [show (2:ℕ)=(2:ℕ) from rfl, ←ENNReal.ofReal_pow hr]
  rw [show (↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi by rw [ENNReal.coe_nnreal_eq];rfl]
  rw [mul_comm (ENNReal.ofReal (r^2)),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  rw [one_div_mul_cancel (ne_of_gt Real.pi_pos),ENNReal.ofReal_one,one_mul]

theorem area_volume_doubling (x:ℂ) (r:ℝ) (hr:0≤r):
    areaMeasure (closedBall x (4*r))=16*areaMeasure (closedBall x r) := by
  rw [area_volume x _ (by positivity),area_volume x r hr,show (16:ℝ≥0∞)=ENNReal.ofReal 16 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Unit-circle chord in the actual quotient metric, normalized circumference one. -/
theorem circle_chord_zero (x:Torus1):4*‖x‖≤‖1-circlePoint x‖ := by
  let e:=AddCircle.equivIco (1:ℝ) (-1/2)
  let t:ℝ:=(e x).val
  have ht:(t:Torus1)=x:=e.symm_apply_apply x
  have htI:(-1/2:ℝ)≤t ∧ t<1/2:=by
    have H: (e x).val∈Ico (-1/2:ℝ) ((-1/2:ℝ)+1):=(e x).2
    constructor
    · exact H.1
    · linarith [H.2]
  have habs:|t|≤1/2:=abs_le.mpr ⟨by linarith [htI.1],htI.2.le⟩
  have hnorm:‖x‖=|t|:=by
    rw [←ht,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using habs)]
  have hexp:circlePoint x=Complex.exp ((↑(2*Real.pi*t):ℂ)*Complex.I):=by
    rw [←ht,circlePoint,AddCircle.toCircle_apply_mk,Circle.coe_exp]
    congr 2
    ring
  have hsq:‖1-circlePoint x‖^2=2-2*Real.cos (2*Real.pi*t):=by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,circlePoint_norm,
      one_mul,Complex.conj_re,hexp,Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,norm_one]
    ring
  have Hcos:Real.cos (2*Real.pi*t)≤1-2/Real.pi^2*(2*Real.pi*t)^2:=Real.cos_le_one_sub_mul_cos_sq (by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left habs (show 0≤2*Real.pi by positivity)])
  have Hcos':Real.cos (2*Real.pi*t)≤1-8*t^2:=by
    calc
      _≤1-2/Real.pi^2*(2*Real.pi*t)^2:=Hcos
      _=_:=by field_simp [ne_of_gt Real.pi_pos];ring
  rw [hnorm]
  have Habs:|t|^2=t^2:=sq_abs t
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith

theorem circle_chord (x y:Torus1):4*dist x y≤‖circlePoint x-circlePoint y‖ := by
  -- multiply by the unit circle point at y.
  have hp:circlePoint x=circlePoint y*circlePoint (x-y):=by
    rw [←circlePoint_add]
    congr 1
    abel
  calc
    _=4*‖x-y‖:=by rw [dist_eq_norm]
    _≤‖1-circlePoint (x-y)‖:=circle_chord_zero _
    _=_:=by
      rw [hp,show circlePoint y*circlePoint (x-y)-circlePoint y=circlePoint y*(circlePoint (x-y)-1) by ring,norm_mul,circlePoint_norm,one_mul,norm_sub_rev]

theorem circle_angle_exists (z:ℂ):∃ θ:Torus1,z=(↑‖z‖:ℂ)*circlePoint θ := by
  by_cases hz:z=0
  · use 0
    simp [hz]
  · let w:Circle:=⟨z/(↑‖z‖:ℂ),by
      change z/(↑‖z‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)⟩
    let e:=AddCircle.homeomorphCircle (T:=(1:ℝ)) (by norm_num)
    use e.symm w
    have h: circlePoint (e.symm w)= (w:ℂ):=by
      unfold circlePoint
      rw [←AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ)≠0)]
      exact congrArg Subtype.val (e.apply_symm_apply w)
    rw [h]
    change z=↑‖z‖*(z/↑‖z‖)
    have hzn:(↑‖z‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hzn]

/-- Szegő denominator lower bound on the actual boundary. -/
theorem hardy_denominator (z:ℂ) (hz:‖z‖<1) (θ ξ:Torus1) (hθ:z=(↑‖z‖:ℂ)*circlePoint θ):
    (1-‖z‖+dist ξ θ)/2≤‖1-(starRingEnd ℂ) z*circlePoint ξ‖ := by
  let u:=circlePoint θ
  let v:=circlePoint ξ
  have hu:‖u‖=1:=circlePoint_norm _
  have hv:‖v‖=1:=circlePoint_norm _
  have hs:‖(starRingEnd ℂ) z*v‖=‖z‖:=by rw [norm_mul,Complex.norm_conj,hv,mul_one]
  have hh:1-‖z‖≤‖1-(starRingEnd ℂ) z*v‖:=by
    have H:=norm_le_insert' (1:ℂ) ((starRingEnd ℂ) z*v)
    rw [norm_one,hs] at H
    linarith
  have hc:‖1-(starRingEnd ℂ) z*v‖=‖u-(↑‖z‖:ℂ)*v‖:=by
    have H: u*(1-(starRingEnd ℂ) z*v)=u-(↑‖z‖:ℂ)*v:=by
      have hc':u*(starRingEnd ℂ) u=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
      calc
        _=u*(1-(starRingEnd ℂ) ((↑‖z‖:ℂ)*u)*v):=by rw [←hθ]
        _=u-(↑‖z‖:ℂ)*(u*(starRingEnd ℂ) u)*v:=by simp;ring
        _=_:=by rw [hc',mul_one]
    rw [←H,norm_mul,hu,one_mul]
  have hdiff:‖v-(↑‖z‖:ℂ)*v‖=1-‖z‖:=by
    rw [show v-(↑‖z‖:ℂ)*v=((1:ℂ)-↑‖z‖)*v by ring,norm_mul,hv,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have htri:‖v-u‖≤1-‖z‖+‖1-(starRingEnd ℂ) z*v‖:=by
    calc
      _≤‖v-(↑‖z‖:ℂ)*v‖+‖(↑‖z‖:ℂ)*v-u‖:=by simpa only [dist_eq_norm] using dist_triangle v ((↑‖z‖:ℂ)*v) u 
      _=_:=by rw [hdiff,norm_sub_rev _ u,←hc]
  have H:=circle_chord ξ θ
  change 4*dist ξ θ≤‖v-u‖ at H
  change _≤‖1-(starRingEnd ℂ) z*v‖
  linarith

/-- Exact disk identity and lower bound for the Bergman denominator. -/
theorem bergman_denominator_square (z w:ℂ):
    ‖1-(starRingEnd ℂ) z*w‖^2=‖w-z‖^2+(1-‖z‖^2)*(1-‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem bergman_denominator (z w:ℂ) (hz:‖z‖<1) (hw:‖w‖<1):
    (1-‖z‖+dist w z)/2 ≤ ‖1-(starRingEnd ℂ) z*w‖ := by
  let D:=‖1-(starRingEnd ℂ) z*w‖
  have hh:1-‖z‖≤D:=by
    have H:=norm_le_insert' (1:ℂ) ((starRingEnd ℂ) z*w)
    rw [norm_one,norm_mul,Complex.norm_conj] at H
    change 1-‖z‖≤D
    nlinarith [mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)]
  have hd:dist w z≤D:=by
    rw [dist_eq_norm]
    have H:=bergman_denominator_square z w
    have Hpos:0≤(1-‖z‖^2)*(1-‖w‖^2):=mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
    by_contra hh'
    have hlt:D<‖w-z‖:=lt_of_not_ge hh'
    have Hlt:=sq_lt_sq' (show -‖w-z‖<D by linarith [norm_nonneg (w-z),norm_nonneg (1-(starRingEnd ℂ) z*w)]) hlt
    change D^2=_ at H
    linarith
  change _≤D
  linarith
end
end R466
