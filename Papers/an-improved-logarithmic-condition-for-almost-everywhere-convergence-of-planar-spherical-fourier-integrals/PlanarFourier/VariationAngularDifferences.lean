import PlanarFourier.VariationSectorFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.VariationAngularSymbols -/
namespace PlanarFourier
open MeasureTheory Set Real Complex Metric
open scoped ENNReal Classical RealInnerProductSpace Topology BigOperators
noncomputable section

def radSquareCut (s:ℝ):ℝ:=
  Real.smoothTransition ((s-9/16)/(7/16))*Real.smoothTransition ((25/4-s)/(9/4))
def radialCut (r:ℝ):ℝ:=radSquareCut (r^2)*Real.smoothTransition (2*r)
def angleCutBump:ContDiffBump (0:ℝ):=⟨1/20,3/4,by norm_num,by norm_num⟩
def angleCut (t:ℝ):ℝ:=angleCutBump t

lemma radSquareCut_nonneg(s:ℝ):0≤radSquareCut s:=mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma radSquareCut_le_one(s:ℝ):radSquareCut s≤1:=by
  unfold radSquareCut
  nlinarith [mul_le_mul (Real.smoothTransition.le_one ((s-9/16)/(7/16)))
     (Real.smoothTransition.le_one ((25/4-s)/(9/4))) (Real.smoothTransition.nonneg _) (by norm_num:0≤(1:ℝ))]
lemma radSquareCut_zero_low_interior {s:ℝ}(h:s≤9/16):radSquareCut s=0:=by
  unfold radSquareCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
lemma radSquareCut_zero_high_interior {s:ℝ}(h:25/4≤s):radSquareCut s=0:=by
  unfold radSquareCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : (25/4-s)/(9/4)≤0),mul_zero]
lemma radSquareCut_zero_low {s:ℝ}(h:s≤1/4):radSquareCut s=0:=
  radSquareCut_zero_low_interior (by linarith)
lemma radSquareCut_zero_high {s:ℝ}(h:9≤s):radSquareCut s=0:=
  radSquareCut_zero_high_interior (by linarith)
lemma radSquareCut_one {s:ℝ}(h1:1≤s)(h4:s≤4):radSquareCut s=1:=by
  unfold radSquareCut
  rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith :1≤(25/4-s)/(9/4)),one_mul]
lemma radialCut_one {r:ℝ}(h1:1≤r)(h2:r≤2):radialCut r=1:=by
  have hsq1:1≤r^2:=by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2
  have hsq4:r^2≤4:=by
    have h:=pow_le_pow_left₀ (zero_le_one.trans h1) h2 2
    norm_num at h
    exact h
  unfold radialCut
  rw [radSquareCut_one hsq1 hsq4,Real.smoothTransition.one_of_one_le (by linarith),one_mul]
lemma radialCut_support_interior {r:ℝ}(h:radialCut r≠0):3/4<r∧r<5/2:=by
  have hr:0<r:=by
    by_contra! hn
    exact h (by unfold radialCut;rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero])
  have hR:radSquareCut (r^2)≠0:=fun hz=>h (by unfold radialCut;rw [hz,zero_mul])
  constructor
  · by_contra! hh
    apply hR
    apply radSquareCut_zero_low_interior
    have hsq:=pow_le_pow_left₀ hr.le hh 2
    norm_num at hsq
    exact hsq
  · by_contra! hh
    apply hR
    apply radSquareCut_zero_high_interior
    have hsq:=pow_le_pow_left₀ (by norm_num:0≤(5/2:ℝ)) hh 2
    norm_num at hsq
    exact hsq
lemma radialCut_support {r:ℝ}(h:radialCut r≠0):1/2<r∧r<3:=by
  have hh:=radialCut_support_interior h
  constructor <;> linarith [hh.1,hh.2]

lemma radSquareCut_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) radSquareCut:=by
  unfold radSquareCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun s:ℝ=>(s-9/16)/(7/16)))).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun s:ℝ=>(25/4-s)/(9/4))))

/-- Literal compact support strictly inside the open radial interval
specified in manuscript Lemma 2.3, not merely a nonzero-set bound. -/
theorem radialCut_original_support:
    ContDiff ℝ (↑(⊤:ℕ∞)) radialCut ∧ HasCompactSupport radialCut ∧
      tsupport radialCut ⊆ Ioo (1/2:ℝ) 3:=by
  refine ⟨?_,?_,?_⟩
  · unfold radialCut
    exact (radSquareCut_smooth.comp (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun r:ℝ=>r^2))).mul (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun r:ℝ=>2*r)))
  · apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (3/4:ℝ) (5/2)))
    intro r hr
    by_contra h
    have hh:=radialCut_support_interior h
    exact hr ⟨hh.1.le,hh.2.le⟩
  · have hc:tsupport radialCut ⊆ Icc (3/4:ℝ) (5/2):=closure_minimal
      (fun r hr=>by have hh:=radialCut_support_interior hr;exact ⟨hh.1.le,hh.2.le⟩) isClosed_Icc
    exact hc.trans (fun r hr=>by constructor <;> linarith [hr.1,hr.2])
lemma radialCut_norm_eq (r:ℝ)(hr:0≤r):radialCut r=radSquareCut (r^2):=by
  unfold radialCut
  by_cases h:r≤1/2
  · rw [radSquareCut_zero_low (show r^2≤1/4 by nlinarith),zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (by linarith [lt_of_not_ge h]),mul_one]

lemma angleCut_nonneg(t:ℝ):0≤angleCut t:=angleCutBump.nonneg
lemma angleCut_le_one(t:ℝ):angleCut t≤1:=angleCutBump.le_one
lemma angleCut_one {t:ℝ}(ht:|t|≤1/20):angleCut t=1:=
  angleCutBump.one_of_mem_closedBall (by change dist t 0≤1/20;simpa [Real.dist_eq] using ht)
lemma angleCut_original_one {t:ℝ}(ht:|t|≤Real.pi/100):angleCut t=1:=
  angleCut_one (ht.trans (by linarith [Real.pi_lt_four]))
lemma angleCut_support {t:ℝ}(ht:angleCut t≠0):|t|<1:=by
  have hh:t∈Function.support angleCutBump:=ht
  rw [angleCutBump.support_eq] at hh
  have hb:|t|<3/4:=by simpa [Metric.mem_ball,Real.dist_eq,angleCutBump] using hh
  linarith

/-- Literal compact support strictly inside (-1,1). -/
theorem angleCut_original_support:
    ContDiff ℝ (↑(⊤:ℕ∞)) angleCut ∧ HasCompactSupport angleCut ∧
      tsupport angleCut ⊆ Ioo (-1:ℝ) 1:=by
  refine ⟨angleCutBump.contDiff (n:=⊤),angleCutBump.hasCompactSupport,?_⟩
  change tsupport (angleCutBump:ℝ→ℝ) ⊆ Ioo (-1:ℝ) 1
  rw [angleCutBump.tsupport_eq]
  intro t ht
  have ht':|t|≤3/4:=by simpa [Metric.mem_closedBall,Real.dist_eq,angleCutBump] using ht
  have hh:=abs_le.mp ht'
  constructor <;> linarith [hh.1,hh.2]

def angleGate (s:ℝ):ℝ:=Real.smoothTransition (16*s-1)
def safeNormal (s:ℝ):ℝ:=1/8+angleGate s*(s-1/8)
def smoothLocalAngle (x:E):ℝ:=Real.arctan (x 0/safeNormal (x 1))
def angularBaseFactor (x:E):ℝ:=radSquareCut (‖x‖^2)*angleGate (x 1)
def angularBase (L:ℝ)(x:E):ℝ:=angularBaseFactor x*angleCut (L*smoothLocalAngle x)

lemma angleGate_nonzero {s:ℝ}(h:angleGate s≠0):1/16<s:=by
  by_contra! hh
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
lemma angleGate_one {s:ℝ}(h:1/8≤s):angleGate s=1:=by unfold angleGate;exact Real.smoothTransition.one_of_one_le (by linarith)

lemma safeNormal_pos(s:ℝ):0<safeNormal s:=by
  unfold safeNormal
  by_cases h:s≤1/16
  · have hz:angleGate s=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz,zero_mul,add_zero]
    norm_num
  · have hs:1/16<s:=lt_of_not_ge h
    have h0:0≤angleGate s:=Real.smoothTransition.nonneg _
    have h1:angleGate s≤1:=Real.smoothTransition.le_one _
    calc
      0<1/16:=by norm_num
      _≤1/8+angleGate s*(s-1/8):=by
        by_cases h':1/8≤s
        · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h')]
        · nlinarith [mul_le_mul_of_nonpos_right h1 (by linarith: s-1/8≤0),
          mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h')))]

lemma safeNormal_eq {s:ℝ}(h:1/8≤s):safeNormal s=s:=by unfold safeNormal;rw [angleGate_one h,one_mul];ring
lemma safeNormal_le {s:ℝ}(h:s≤1/8):safeNormal s≤1/8:=by
  unfold safeNormal
  have hg:0≤angleGate s:=Real.smoothTransition.nonneg _
  linarith [mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr h)]

lemma angleGate_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) angleGate:=by
  unfold angleGate
  exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun s:ℝ=>16*s-1))
lemma safeNormal_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) safeNormal:=by
  unfold safeNormal
  exact contDiff_const.add (angleGate_smooth.mul (by fun_prop))

lemma real_arg_arctan_eq (n t:ℝ)(hn:0<n):
    Complex.arg ⟨n,t⟩=Real.arctan (t/n):=by
  let z:ℂ:=⟨n,t⟩
  have hz:0<‖z‖:=norm_pos_iff.mpr (fun h=>by have :=congrArg Complex.re h;change n=0 at this;exact hn.ne' this)
  have hArg:|Complex.arg z|<Real.pi/2:=(Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hn)
  have htan:Real.tan (Complex.arg z)=t/n:=by
    rw [Real.tan_eq_sin_div_cos]
    have hc:=Complex.norm_mul_cos_arg z
    have hs:=Complex.norm_mul_sin_arg z
    change ‖z‖*Real.cos (Complex.arg z)=n at hc
    change ‖z‖*Real.sin (Complex.arg z)=t at hs
    have hcos:0<Real.cos (Complex.arg z):=Real.cos_pos_of_mem_Ioo (abs_lt.mp hArg)
    apply (div_eq_div_iff hcos.ne' hn.ne').2
    calc
      Real.sin (Complex.arg z)*n=Real.sin (Complex.arg z)*(‖z‖*Real.cos (Complex.arg z)):=
        congrArg (fun a=>Real.sin (Complex.arg z)*a) hc.symm
      _=(‖z‖*Real.sin (Complex.arg z))*Real.cos (Complex.arg z):=by ring
      _=t*Real.cos (Complex.arg z):=congrArg (fun a=>a*Real.cos (Complex.arg z)) hs
  rw [←htan,Real.arctan_tan (abs_lt.mp hArg).1 (abs_lt.mp hArg).2]

lemma tan_abs_le_two {x:ℝ}(hx:|x|≤1):|Real.tan x|≤2:=by
  have hsq:x^2≤1:=by have h:=pow_le_pow_left₀ (abs_nonneg x) hx 2;simpa [sq_abs] using h
  have hcos:(1/2:ℝ)≤Real.cos x:=by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  have hc:0<Real.cos x:=by linarith
  rw [Real.tan_eq_sin_div_cos,abs_div,abs_of_pos hc]
  exact (div_le_iff₀ hc).2 (by linarith [Real.abs_sin_le_one x])

lemma angularBase_norm_bound (L:ℝ)(x:E):0≤angularBase L x∧angularBase L x≤1:=by
  have hrad:=radSquareCut_nonneg (‖x‖^2)
  have hrad1:=radSquareCut_le_one (‖x‖^2)
  have hg:=Real.smoothTransition.nonneg (16*x 1-1)
  have hg1:=Real.smoothTransition.le_one (16*x 1-1)
  have ha:=angleCut_nonneg (L*smoothLocalAngle x)
  have ha1:=angleCut_le_one (L*smoothLocalAngle x)
  unfold angularBase angularBaseFactor angleGate
  exact ⟨mul_nonneg (mul_nonneg hrad hg) ha,
    (mul_le_mul (mul_le_mul hrad1 hg1 hg (by norm_num)) ha1 ha (by norm_num)).trans_eq (by norm_num)⟩

lemma angularBase_contDiff (L:ℝ):ContDiff ℝ (↑(⊤:ℕ∞)) (angularBase L):=by
  have hr:ContDiff ℝ (↑(⊤:ℕ∞)) radSquareCut:=radSquareCut_smooth
  have hg:ContDiff ℝ (↑(⊤:ℕ∞)) angleGate:=angleGate_smooth
  have hs:ContDiff ℝ (↑(⊤:ℕ∞)) safeNormal:=safeNormal_smooth
  have hangle:ContDiff ℝ (↑(⊤:ℕ∞)) smoothLocalAngle:=by
    unfold smoothLocalAngle
    apply Real.contDiff_arctan.comp
    exact ContDiff.div (by fun_prop) (hs.comp (by fun_prop)) (fun x=>(safeNormal_pos (x 1)).ne')
  have hm:ContDiff ℝ (↑(⊤:ℕ∞)) angularBaseFactor:=by
    unfold angularBaseFactor
    exact (hr.comp (contDiff_norm_sq ℝ)).mul (hg.comp (by fun_prop))
  unfold angularBase
  exact hm.mul ((angleCutBump.contDiff (n:=⊤)).comp (contDiff_const.mul hangle))

lemma angularBase_compact (L:ℝ):HasCompactSupport (angularBase L):=by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) 3)
  intro x hx
  have hnorm:3<‖x‖:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  unfold angularBase angularBaseFactor
  rw [radSquareCut_zero_high (by nlinarith [norm_nonneg x]),zero_mul,zero_mul]

/-- The globally smooth extension agrees exactly with the paper's
signed-argument symbol. On the only possible transition region,
the angle support forces tangential coordinate too small to be
on the radial annulus. -/
theorem angularBase_literal (L:ℝ)(hL:1≤L)(x:E):
    angularBase L x=radialCut ‖x‖*angleCut (L*Complex.arg ⟨x 1,x 0⟩):=by
  let z:ℂ:=⟨x 1,x 0⟩
  have hn:‖z‖=‖x‖:=by
    have h:=pointComplex_norm x
    have hs:‖z‖^2=‖pointComplex x‖^2:=by
      simp only [Complex.sq_norm,Complex.normSq_apply,z,pointComplex]
      ring
    nlinarith [norm_nonneg z,norm_nonneg (pointComplex x)]
  rw [radialCut_norm_eq _ (norm_nonneg x)]
  by_cases hrad:radSquareCut (‖x‖^2)=0
  · simp [angularBase,angularBaseFactor,hrad]
  · have hr1:1/2<‖x‖:=by
      by_contra! hh
      apply hrad
      apply radSquareCut_zero_low
      have hsq:=pow_le_pow_left₀ (norm_nonneg x) hh 2
      norm_num at hsq
      exact hsq
    by_cases h:1/8≤x 1
    · unfold angularBase angularBaseFactor smoothLocalAngle
      rw [angleGate_one h,safeNormal_eq h,real_arg_arctan_eq _ _ (by linarith),mul_one]
    · have hn':x 1<1/8:=lt_of_not_ge h
      have hLiteral:angleCut (L*Complex.arg z)=0:=by
        by_contra hz
        have ha:=angleCut_support hz
        rw [abs_mul,abs_of_nonneg (zero_le_one.trans hL)] at ha
        have ha':|Complex.arg z|<1:=by
          have hhh:=mul_le_mul_of_nonneg_right hL (abs_nonneg (Complex.arg z))
          linarith
        have hcos:1/2≤Real.cos (Complex.arg z):=by
          have hs:Complex.arg z^2≤1:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha'.le 2
          linarith [Real.one_sub_sq_div_two_le_cos (x:=Complex.arg z)]
        have hh:=Complex.norm_mul_cos_arg z
        rw [hn] at hh
        change ‖x‖*Real.cos (Complex.arg z)=x 1 at hh
        nlinarith [mul_le_mul_of_nonneg_left hcos (norm_nonneg x)]
      have hBase:angularBase L x=0:=by
        by_contra hb
        have hg:angleGate (x 1)≠0:=fun hz=>hb (by unfold angularBase angularBaseFactor;rw [hz,mul_zero,zero_mul])
        have hs:1/16<x 1:=angleGate_nonzero hg
        have ha:angleCut (L*smoothLocalAngle x)≠0:=fun hz=>hb (by unfold angularBase;rw [hz,mul_zero])
        have ha':|smoothLocalAngle x|<1:=by
          have hh:=angleCut_support ha
          rw [abs_mul,abs_of_nonneg (zero_le_one.trans hL)] at hh
          linarith [mul_le_mul_of_nonneg_right hL (abs_nonneg (smoothLocalAngle x))]
        have htan:=tan_abs_le_two ha'.le
        unfold smoothLocalAngle at htan
        rw [Real.tan_arctan,abs_div,abs_of_pos (safeNormal_pos _)] at htan
        have ht:|x 0|≤1/4:=by
          have hden:=safeNormal_le hn'.le
          have hh:|x 0|≤2*safeNormal (x 1):=(div_le_iff₀ (safeNormal_pos _)).1 htan
          linarith
        have hnorm:=plane_norm_pair (planeChart x)
        rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at hnorm
        have ht2: (x 0)^2≤(1/4:ℝ)^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
        have hs2:(x 1)^2≤(1/8:ℝ)^2:=pow_le_pow_left₀ (by linarith) hn'.le 2
        have hnr:(1/2:ℝ)^2<‖x‖^2:=by
          nlinarith only [mul_pos (sub_pos.mpr hr1) (add_pos_of_pos_of_nonneg (by norm_num:0<(1/2:ℝ)) (norm_nonneg x))]
        nlinarith only [hnorm,ht2,hs2,hnr]
      rw [hBase]
      change 0=radSquareCut (‖x‖^2)*angleCut (L*Complex.arg z)
      rw [hLiteral,mul_zero]

def angularProjectionSymbol (L θ:ℝ)(ξ:E):ℝ:=angularBase L (sectorFrame θ ξ)

lemma angularProjectionSymbol_contDiff (L θ:ℝ):
    ContDiff ℝ (↑(⊤:ℕ∞)) (angularProjectionSymbol L θ):=
  (angularBase_contDiff L).comp (sectorFrame θ).toContinuousLinearEquiv.contDiff

lemma angularProjectionSymbol_literal (L θ:ℝ)(hL:1≤L)(ξ:E):
    angularProjectionSymbol L θ ξ=radialCut ‖ξ‖*
      angleCut (L*Complex.arg ⟨frameFn θ ξ 1,frameFn θ ξ 0⟩):=by
  unfold angularProjectionSymbol
  rw [angularBase_literal L hL, (sectorFrame θ).norm_map]
  rfl

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationAngularOverlap -/
namespace PlanarFourier
open Set Finset MeasureTheory Real Complex
open scoped ENNReal Classical BigOperators
noncomputable section

lemma gridSide_ge_one (j:ℕ):1≤gridSide j:=by
  unfold gridSide
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa using one_le_pow₀ (by norm_num:(1:ℝ)≤2))
lemma sectorCount_real_upper (j:ℕ):(sectorCount j:ℝ)≤101*gridSide j:=by
  have h:=Nat.ceil_lt_add_one (show 0≤100*gridSide j from mul_nonneg (by norm_num) (gridSide_pos j).le)
  unfold sectorCount
  linarith [gridSide_ge_one j]

lemma centerAngle_range (j:ℕ)(k:Fin (sectorCount j)):
    0<centerAngle j k∧centerAngle j k<2*Real.pi:=by
  unfold centerAngle
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  have hk:(k:ℝ)+1/2<sectorCount j:=by
    have h:(k:ℝ)+1≤sectorCount j:=by exact_mod_cast Nat.succ_le_of_lt k.isLt
    linarith
  refine ⟨by positivity,(div_lt_iff₀ hN).2 ?_⟩
  nlinarith [mul_lt_mul_of_pos_left hk (by positivity:0<2*Real.pi)]

lemma frameComplex_polar (θ:ℝ)(ξ:E):
    (⟨frameFn θ ξ 1,frameFn θ ξ 0⟩:ℂ)=
      (‖ξ‖:ℂ)*(Real.cos (pointAngle ξ-θ)+Real.sin (pointAngle ξ-θ)*Complex.I):=by
  have hc:=Complex.norm_mul_cos_arg (pointComplex ξ)
  have hs:=Complex.norm_mul_sin_arg (pointComplex ξ)
  rw [pointComplex_norm,←pointAngle_cos] at hc
  rw [pointComplex_norm,←pointAngle_sin] at hs
  change ‖ξ‖*Real.cos (pointAngle ξ)=ξ 0 at hc
  change ‖ξ‖*Real.sin (pointAngle ξ)=ξ 1 at hs
  apply Complex.ext
  · simp only [frameFn_one,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,sub_zero,one_mul,mul_one]
    rw [Real.cos_sub]
    nlinarith only [congrArg (fun t:ℝ=>t*Real.cos θ) hc,congrArg (fun t:ℝ=>t*Real.sin θ) hs]
  · simp only [frameFn_zero,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,sub_zero,one_mul,mul_one]
    rw [Real.sin_sub]
    nlinarith only [congrArg (fun t:ℝ=>t*Real.sin θ) hc,congrArg (fun t:ℝ=>t*Real.cos θ) hs]

/-- Literal angular projection equals one on precisely the paper's
annular sector, not just a smaller sub-sector. -/
theorem angularProjection_sector_one {j:ℕ}{k:Fin (sectorCount j)}{ξ:E}(hξ:ξ∈annulus∩sector j k):
    angularProjectionSymbol (gridSide j) (centerAngle j k) ξ=1:=by
  let δ:=pointAngle ξ-centerAngle j k
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  have hL:=gridSide_pos j
  have hgap:=sector_angle_gap hξ.2
  have hgap':|δ|≤Real.pi/(100*gridSide j):=
    hgap.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (sectorCount_real_lower j))
  have hπ:|δ|<Real.pi:=by
    refine hgap'.trans_lt ?_
    apply (div_lt_iff₀ (by positivity:0<100*gridSide j)).2
    nlinarith [gridSide_ge_one j,Real.pi_pos]
  have hI:δ∈Ioc (-Real.pi) Real.pi:=let h:=abs_lt.mp hπ;⟨h.1,h.2.le⟩
  have hArg:Complex.arg (⟨frameFn (centerAngle j k) ξ 1,frameFn (centerAngle j k) ξ 0⟩:ℂ)=δ:=by
    rw [frameComplex_polar]
    simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_mul_cos_add_sin_mul_I (by linarith [hξ.1.1]:0<‖ξ‖) hI
  rw [angularProjectionSymbol_literal _ _ (gridSide_ge_one j),hArg,radialCut_one hξ.1.1.le hξ.1.2,
    angleCut_one]
  · norm_num
  · rw [abs_mul,abs_of_pos hL]
    refine (mul_le_mul_of_nonneg_left hgap' hL.le).trans ?_
    calc
      _=Real.pi/100:=by field_simp [hL.ne'];ring
      _≤_:=by linarith [Real.pi_lt_four]

lemma angularProjection_nonzero_angle {j:ℕ}{k:Fin (sectorCount j)}{ξ:E}
    (h:angularProjectionSymbol (gridSide j) (centerAngle j k) ξ≠0):
    ∃ n:ℤ,|n|≤1∧
      |pointAngle ξ-centerAngle j k+2*Real.pi*n|≤1/gridSide j:=by
  have hh:=angularProjectionSymbol_literal (gridSide j) (centerAngle j k) (gridSide_ge_one j) ξ
  let δ:=pointAngle ξ-centerAngle j k
  let z:ℂ:=⟨frameFn (centerAngle j k) ξ 1,frameFn (centerAngle j k) ξ 0⟩
  have hRad:radialCut ‖ξ‖≠0:=fun hz=>h (by rw [hh,hz,zero_mul])
  have hAng:angleCut (gridSide j*Complex.arg z)≠0:=fun hz=>h (by rw [hh];change _*angleCut (gridSide j*Complex.arg z)=0;rw [hz,mul_zero])
  have hξ:=radialCut_support hRad
  have hsmall:=angleCut_support hAng
  rw [abs_mul,abs_of_pos (gridSide_pos j)] at hsmall
  have hsmall':|Complex.arg z|≤1/gridSide j:=(le_div_iff₀ (gridSide_pos j)).2 (by linarith)
  have hsmall1:|Complex.arg z|≤1:=hsmall'.trans ((div_le_one (gridSide_pos j)).2 (gridSide_ge_one j))
  let n:ℤ:=⌊(Real.pi-δ)/(2*Real.pi)⌋
  have harg:Complex.arg z-δ=2*Real.pi*(⌊(Real.pi-δ)/(2*Real.pi)⌋:ℤ):=by
    unfold z δ
    rw [frameComplex_polar]
    simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_mul_cos_add_sin_mul_I_sub (by linarith [hξ.1]:0<‖ξ‖) (pointAngle ξ-centerAngle j k)
  change Complex.arg z-δ=2*Real.pi*(n:ℝ) at harg
  have hδ:|δ|<2*Real.pi:=by
    unfold δ
    have hp:=pointAngle_range ξ
    have hc:=centerAngle_range j k
    rw [abs_lt]
    constructor<;>linarith [hp.1,hp.2,hc.1,hc.2]
  have hN:|(n:ℝ)|<2:=by
    have h:|Complex.arg z-δ|≤|Complex.arg z|+|δ|:=by
      rw [sub_eq_add_neg,←abs_neg δ]
      exact abs_add _ _
    rw [harg,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_pos Real.pi_pos] at h
    by_contra hNot
    have hh:=mul_le_mul_of_nonneg_left (le_of_not_gt hNot) (by positivity:0≤2*Real.pi)
    nlinarith [Real.pi_gt_three]
  refine ⟨n,?_,?_⟩
  · obtain ⟨h1,h2⟩:=abs_lt.mp hN
    have hn1:-(2:ℤ)<n:=by exact_mod_cast h1
    have hn2:n<2:=by exact_mod_cast h2
    exact abs_le.mpr ⟨by omega,by omega⟩
  · change |δ+2*Real.pi*(n:ℝ)|≤1/gridSide j
    rw [show δ+2*Real.pi*(n:ℝ)=Complex.arg z by linarith]
    exact hsmall'

def shiftedArcFamily (j:ℕ)(ξ:E)(n:ℤ):Finset (Fin (sectorCount j)):=
  Finset.univ.filter (fun k=>|pointAngle ξ-centerAngle j k+2*Real.pi*n|≤1/gridSide j)

lemma shiftedArcFamily_card (j:ℕ)(ξ:E)(n:ℤ):(shiftedArcFamily j ξ n).card≤36:=by
  classical
  let U:=shiftedArcFamily j ξ n
  by_cases hU:U.Nonempty
  · obtain ⟨a,ha,hmin⟩:=U.exists_min_image Fin.val hU
    obtain ⟨b,hb,hmax⟩:=U.exists_max_image Fin.val hU
    have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
    have hL:=gridSide_pos j
    have ha':|pointAngle ξ-centerAngle j a+2*Real.pi*n|≤1/gridSide j:=(mem_filter.mp ha).2
    have hb':|pointAngle ξ-centerAngle j b+2*Real.pi*n|≤1/gridSide j:=(mem_filter.mp hb).2
    have hgap:centerAngle j b-centerAngle j a≤2/gridSide j:=by
      have h1:=abs_le.mp ha'
      have h2:=abs_le.mp hb'
      rw [show 2/gridSide j=1/gridSide j+1/gridSide j by ring]
      linarith only [h1.1,h1.2,h2.1,h2.2]
    have he:centerAngle j b-centerAngle j a=2*Real.pi*((b:ℝ)-(a:ℝ))/(sectorCount j:ℝ):=by unfold centerAngle;ring
    rw [he] at hgap
    have hdiff:(b:ℝ)-(a:ℝ)≤(sectorCount j:ℝ)/(Real.pi*gridSide j):=by
      apply (le_div_iff₀ (by positivity:0<Real.pi*gridSide j)).2
      have h1:2*Real.pi*((b:ℝ)-(a:ℝ))≤2/gridSide j*(sectorCount j:ℝ):=(div_le_iff₀ hN).1 hgap
      have h2:=mul_le_mul_of_nonneg_right h1 hL.le
      have he:2/gridSide j*(sectorCount j:ℝ)*gridSide j=2*(sectorCount j:ℝ):=by field_simp [hL.ne']
      rw [he] at h2
      linarith
    have hdiff':(b:ℝ)-(a:ℝ)<35:=by
      refine hdiff.trans_lt ?_
      apply (div_lt_iff₀ (by positivity:0<Real.pi*gridSide j)).2
      have hbound:=sectorCount_real_upper j
      nlinarith [mul_lt_mul_of_pos_right Real.pi_gt_three hL]
    have hab:b.val<a.val+35:=by exact_mod_cast (show (b:ℝ)<(a:ℝ)+35 by linarith)
    have hImage:U.image Fin.val⊆Finset.Icc a.val b.val:=by
      intro i hi
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
      exact Finset.mem_Icc.mpr ⟨hmin k hk,hmax k hk⟩
    have hc:U.card≤(Finset.Icc a.val b.val).card:=by
      rw [←Finset.card_image_of_injective U Fin.val_injective]
      exact Finset.card_le_card hImage
    rw [Nat.card_Icc] at hc
    change U.card≤36
    omega
  · have hz:U=∅:=not_nonempty_iff_eq_empty.mp hU
    change U.card≤36
    simp [hz]

/-- Uniform true overlap of the literal angular multiplier supports:
the exact mesh of central angles has at most 108 nonzero entries
at every frequency, including the wraparound sectors. -/
theorem actual_angular_overlap (j:ℕ)(ξ:E):
    (Finset.univ.filter (fun k:Fin (sectorCount j)=>
      angularProjectionSymbol (gridSide j) (centerAngle j k) ξ≠0)).card≤108:=by
  classical
  let U:=Finset.univ.filter (fun k:Fin (sectorCount j)=>angularProjectionSymbol (gridSide j) (centerAngle j k) ξ≠0)
  let V:=shiftedArcFamily j ξ (-1)∪shiftedArcFamily j ξ 0∪shiftedArcFamily j ξ 1
  have hUV:U⊆V:=by
    intro k hk
    obtain ⟨n,hn,hangle⟩:=angularProjection_nonzero_angle (mem_filter.mp hk).2
    have hn':n=(-1:ℤ)∨n=0∨n=1:=by obtain ⟨h1,h2⟩:=abs_le.mp hn;omega
    rcases hn' with rfl|rfl|rfl
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hangle⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hangle⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hangle⟩))
  have h:=Finset.card_le_card hUV
  have hV:V.card≤(shiftedArcFamily j ξ (-1)).card+
      (shiftedArcFamily j ξ 0).card+(shiftedArcFamily j ξ 1).card:=
    (Finset.card_union_le _ _).trans (add_le_add_right (Finset.card_union_le _ _) _)
  exact h.trans (hV.trans (by
    linarith [shiftedArcFamily_card j ξ (-1),shiftedArcFamily_card j ξ 0,shiftedArcFamily_card j ξ 1]))

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationSmoothDifferences -/
namespace PlanarFourier
open Set Metric Real
open scoped Classical Topology
noncomputable section

lemma angularBaseFactor_contDiff:ContDiff ℝ (↑(⊤:ℕ∞)) angularBaseFactor:=by
  have hr:ContDiff ℝ (↑(⊤:ℕ∞)) radSquareCut:=radSquareCut_smooth
  have hg:ContDiff ℝ (↑(⊤:ℕ∞)) angleGate:=angleGate_smooth
  unfold angularBaseFactor
  exact (hr.comp (contDiff_norm_sq ℝ)).mul (hg.comp (by fun_prop))
lemma smoothLocalAngle_contDiff:ContDiff ℝ (↑(⊤:ℕ∞)) smoothLocalAngle:=by
  have hs:ContDiff ℝ (↑(⊤:ℕ∞)) safeNormal:=safeNormal_smooth
  unfold smoothLocalAngle
  exact Real.contDiff_arctan.comp (ContDiff.div (by fun_prop) (hs.comp (by fun_prop)) (fun x=>(safeNormal_pos _).ne'))
lemma angularBaseFactor_bounds (x:E):0≤angularBaseFactor x∧angularBaseFactor x≤1:=by
  unfold angularBaseFactor angleGate
  exact ⟨mul_nonneg (radSquareCut_nonneg _) (smoothTransition.nonneg _),
    (mul_le_mul (radSquareCut_le_one _) (smoothTransition.le_one _) (smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

/-- On any fixed Euclidean closed ball, an actual smooth function
has a uniform first-difference and a quadratic second-difference
bound. The latter is proved by applying the mean value theorem
to the genuine first-difference function on two overlapping balls. -/
theorem smooth_ball_differences (f:E→ℝ)(hf:ContDiff ℝ (↑(⊤:ℕ∞)) f)(R:ℝ):
    ∃ C:ℝ,0<C∧∀ x h:E,x∈closedBall (0:E) R→x+h∈closedBall (0:E) R→
      x+h+h∈closedBall (0:E) R→
      |f (x+h)-f x|≤C*‖h‖∧
      |f (x+h+h)-f (x+h)|≤C*‖h‖∧
      |f (x+h+h)-2*f (x+h)+f x|≤C*‖h‖^2:=by
  have hdf:ContDiff ℝ (↑(⊤:ℕ∞)) (fderiv ℝ f):=hf.fderiv_right (by simp)
  have hddf:ContDiff ℝ (↑(⊤:ℕ∞)) (fderiv ℝ (fderiv ℝ f)):=hdf.fderiv_right (by simp)
  obtain ⟨A,hA⟩:= (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hdf.continuous.continuousOn
  have hcont:ContinuousOn (fderiv ℝ (fderiv ℝ f)) (closedBall (0:E) R):=hddf.continuous.continuousOn
  have hbEx:∃ B:ℝ,∀x∈closedBall (0:E) R,‖fderiv ℝ (fderiv ℝ f) x‖≤B:=
    IsCompact.exists_bound_of_continuousOn (E:=E →L[ℝ] (E→L[ℝ] ℝ)) (isCompact_closedBall (0:E) R) hcont
  obtain ⟨B,hB⟩:=hbEx
  let C:=1+|A|+|B|
  have hC:0<C:=by unfold C;positivity
  let U:=closedBall (0:E) R
  have hU:Convex ℝ U:=convex_closedBall _ _
  have hLip(x y:E)(hx:x∈U)(hy:y∈U):‖f y-f x‖≤C*‖y-x‖:=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>hf.differentiable (by simp) z)
      (fun z hz=>(hA z hz).trans (by unfold C;linarith [le_abs_self A,abs_nonneg B])) hU hx hy
  have hGrad(x y:E)(hx:x∈U)(hy:y∈U):‖fderiv ℝ f y-fderiv ℝ f x‖≤C*‖y-x‖:=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>hdf.differentiable (by simp) z)
      (fun z hz=>(hB z hz).trans (by unfold C;linarith [le_abs_self B,abs_nonneg A])) hU hx hy
  refine ⟨C,hC,fun x h hx hx1 hx2=>?_⟩
  have h1:=hLip x (x+h) hx hx1
  have h2:=hLip (x+h) (x+h+h) hx1 hx2
  rw [add_sub_cancel_left,Real.norm_eq_abs] at h1 h2
  refine ⟨h1,h2,?_⟩
  let V:=U∩(fun y:E=>y+h)⁻¹' U
  have hV:Convex ℝ V:=by
    intro a ha b hb c d hc hd hcd
    refine ⟨hU ha.1 hb.1 hc hd hcd,?_⟩
    have hh:=hU ha.2 hb.2 hc hd hcd
    change c•(a+h)+d•(b+h)∈U at hh
    have he:c•(a+h)+d•(b+h)=c•a+d•b+h:=by
      calc
        _=c•a+d•b+(c•h+d•h):=by simp only [smul_add];abel
        _=_:=by rw [←add_smul,hcd,one_smul]
    rw [he] at hh
    exact hh
  have hxV:x∈V:=⟨hx,hx1⟩
  have hx1V:x+h∈V:=⟨hx1,hx2⟩
  let d(y:E):ℝ:=f (y+h)-f y
  have hd(y:E):DifferentiableAt ℝ d y:=by unfold d;exact ((hf.differentiable (by simp) (y+h)).comp y ((differentiableAt_id).add_const h)).sub (hf.differentiable (by simp) y)
  have hder(y:E):fderiv ℝ d y=fderiv ℝ f (y+h)-fderiv ℝ f y:=by
    have hshift:HasFDerivAt (fun z:E=>z+h) (ContinuousLinearMap.id ℝ E) y:=by
      simpa only [id_eq] using (hasFDerivAt_id (𝕜:=ℝ) y).add_const h
    have hf1:HasFDerivAt f (fderiv ℝ f (y+h)) (y+h):=
      (hf.differentiable (by simp) (y+h)).hasFDerivAt
    have hf2:HasFDerivAt f (fderiv ℝ f y) y:=
      (hf.differentiable (by simp) y).hasFDerivAt
    have hcomp:=hf1.comp y hshift
    simpa only [d,Function.comp_def,ContinuousLinearMap.comp_id] using (hcomp.sub hf2).fderiv
  have hD(y:E)(hy:y∈V):‖fderiv ℝ d y‖≤C*‖h‖:=by
    rw [hder]
    have h:=hGrad y (y+h) hy.1 hy.2
    simpa only [add_sub_cancel_left] using h
  have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _=>hd y) hD hV hxV hx1V
  rw [Real.norm_eq_abs,add_sub_cancel_left] at hh
  simpa [d,show f (x+h+h)-f (x+h)-(f (x+h)-f x)=f (x+h+h)-2*f (x+h)+f x by ring,pow_two,mul_assoc] using hh

lemma angleCut_compact:HasCompactSupport angleCut:=angleCutBump.hasCompactSupport
lemma angleCut_contDiff:ContDiff ℝ (↑(⊤:ℕ∞)) angleCut:=angleCutBump.contDiff (n:=⊤)

/-- Global actual γ difference bound and linear Taylor remainder,
obtained from compactly supported genuine derivatives. -/
theorem angleCut_taylor_bound:
    ∃ C:ℝ,0<C∧∀ x y:ℝ,
      |angleCut y-angleCut x|≤C*|y-x|∧|deriv angleCut x|≤C∧
      |angleCut y-angleCut x-deriv angleCut x*(y-x)|≤C*|y-x|^2:=by
  have h0:ContDiff ℝ (↑(⊤:ℕ∞)+1) angleCut:=by simpa using angleCut_contDiff
  have hd:ContDiff ℝ (↑(⊤:ℕ∞)) (deriv angleCut):=h0.deriv'
  have h1:ContDiff ℝ (↑(⊤:ℕ∞)+1) (deriv angleCut):=by simpa using hd
  have hdd:ContDiff ℝ (↑(⊤:ℕ∞)) (deriv (deriv angleCut)):=h1.deriv' 
  obtain ⟨A,hA⟩:=angleCut_compact.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨B,hB⟩:=angleCut_compact.deriv.deriv.exists_bound_of_continuous hdd.continuous
  let C:=1+|A|+|B|
  have hC:0<C:=by unfold C;positivity
  have hDer(x:ℝ):‖deriv angleCut x‖≤C:=(hA x).trans (by unfold C;linarith [le_abs_self A,abs_nonneg B])
  have hGrad(x y:ℝ):‖deriv angleCut y-deriv angleCut x‖≤C*‖y-x‖:=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z _=>hd.differentiable (by simp) z)
      (fun z _=>(hB z).trans (by unfold C;linarith [le_abs_self B,abs_nonneg A]))
      (convex_univ) (mem_univ x) (mem_univ y)
  refine ⟨C,hC,fun x y=>?_⟩
  have hLip:=Convex.norm_image_sub_le_of_norm_deriv_le (fun z _=>angleCut_contDiff.differentiable (by simp) z)
    (fun z _=>hDer z) convex_univ (mem_univ x) (mem_univ y)
  refine ⟨by simpa only [Real.norm_eq_abs] using hLip,by simpa only [Real.norm_eq_abs] using hDer x,?_⟩
  let U:=Icc (min x y) (max x y)
  let f(z:ℝ):ℝ:=angleCut z-deriv angleCut x*z
  have ha:x∈U:=⟨min_le_left _ _,le_max_left _ _⟩
  have hb:y∈U:=⟨min_le_right _ _,le_max_right _ _⟩
  have hdF(z:ℝ):HasDerivAt f (deriv angleCut z-deriv angleCut x) z:=by
    unfold f
    convert ((angleCut_contDiff.differentiable (by simp) z).hasDerivAt).sub ((hasDerivAt_id z).const_mul (deriv angleCut x)) using 1 <;> simp
  have hD(z:ℝ)(hz:z∈U):‖deriv f z‖≤C*|y-x|:=by
    rw [(hdF z).deriv]
    have h:=hGrad x z
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change |z-x|≤|y-x|
    rw [abs_le]
    change z∈Icc (min x y) (max x y) at hz
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor<;>linarith [hz.1,hz.2]
    · rw [min_eq_right h,max_eq_left h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor<;>linarith [hz.1,hz.2]
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le (fun z _=>(hdF z).differentiableAt) hD (convex_Icc _ _) ha hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  unfold f at h
  convert h using 1 <;> ring

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationAngularDifferences -/
namespace PlanarFourier
open Set Metric Real
open scoped Classical Topology BigOperators
noncomputable section

def firstDiff (f:E→ℝ)(x h:E):ℝ:=f (x+h)-f x
def secondDiff (f:E→ℝ)(x h:E):ℝ:=f (x+h+h)-2*f (x+h)+f x

lemma angularBase_nonzero_radius {L:ℝ}{x:E}(h:angularBase L x≠0):‖x‖<3:=by
  by_contra! hh
  have hz:radSquareCut (‖x‖^2)=0:=radSquareCut_zero_high (by nlinarith [norm_nonneg x])
  exact h (by unfold angularBase angularBaseFactor;rw [hz,zero_mul,zero_mul])

/-- Actual finite differences of the scaled angular multiplier,
with explicit L and L² growth. Taylor is applied only to genuine
smooth scalar functions; all base derivatives are bounded on a
fixed Euclidean ball, independently of sector number. -/
theorem actual_angular_base_differences:
    ∃ C:ℝ,0<C∧∀L:ℝ,1≤L→∀x h:E,‖h‖≤1→
      |firstDiff (angularBase L) x h|≤C*L*‖h‖∧
      |secondDiff (angularBase L) x h|≤C*L^2*‖h‖^2:=by
  obtain ⟨A,hA,HA⟩:=smooth_ball_differences angularBaseFactor angularBaseFactor_contDiff 5
  obtain ⟨B,hB,HB⟩:=smooth_ball_differences smoothLocalAngle smoothLocalAngle_contDiff 5
  obtain ⟨G,hG,HG⟩:=angleCut_taylor_bound
  let C:=1+A+G*B+G*(2*B^2+B)+2*A*G*B+A
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun L hL x h hh=>?_⟩
  have hLp:0<L:=zero_lt_one.trans_le hL
  have hh0:0≤‖h‖:=norm_nonneg _
  let a:=angularBaseFactor
  let b:=smoothLocalAngle
  let z0:=L*b x
  let z1:=L*b (x+h)
  let z2:=L*b (x+h+h)
  let g0:=angleCut z0
  let g1:=angleCut z1
  let g2:=angleCut z2
  by_cases hzero:angularBase L x=0∧angularBase L (x+h)=0∧angularBase L (x+h+h)=0
  · unfold firstDiff secondDiff
    rw [hzero.1,hzero.2.1,hzero.2.2]
    simp
    exact ⟨by positivity,by positivity⟩
  · have hsome:angularBase L x≠0∨angularBase L (x+h)≠0∨angularBase L (x+h+h)≠0:=by tauto
    have hnorm₁:‖x+h‖≤‖x‖+‖h‖:=norm_add_le _ _
    have hnorm₂:‖x+h+h‖≤‖x+h‖+‖h‖:=norm_add_le _ _
    have hnorm₃:‖x‖≤‖x+h‖+‖h‖:=by
      have h':=norm_add_le (x+h) (-h)
      simpa using h'
    have hnorm₄:‖x+h‖≤‖x+h+h‖+‖h‖:=by
      have h':=norm_add_le (x+h+h) (-h)
      simpa using h'
    have hx:‖x‖≤5∧‖x+h‖≤5∧‖x+h+h‖≤5:=by
      rcases hsome with hn|hn|hn
      · have hr:=angularBase_nonzero_radius hn
        exact ⟨by linarith,by linarith,by linarith⟩
      · have hr:=angularBase_nonzero_radius hn
        exact ⟨by linarith,by linarith,by linarith⟩
      · have hr:=angularBase_nonzero_radius hn
        exact ⟨by linarith,by linarith,by linarith⟩
    have hx0:x∈closedBall (0:E) 5:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
    have hx1:x+h∈closedBall (0:E) 5:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx.2.1
    have hx2:x+h+h∈closedBall (0:E) 5:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx.2.2
    have hAd:=HA x h hx0 hx1 hx2
    have hBd:=HB x h hx0 hx1 hx2
    have hz10:|z1-z0|≤L*B*‖h‖:=by
      unfold z1 z0 b
      rw [←mul_sub,abs_mul,abs_of_pos hLp]
      exact (mul_le_mul_of_nonneg_left hBd.1 hLp.le).trans_eq (by ring)
    have hz21:|z2-z1|≤L*B*‖h‖:=by
      unfold z2 z1 b
      rw [←mul_sub,abs_mul,abs_of_pos hLp]
      exact (mul_le_mul_of_nonneg_left hBd.2.1 hLp.le).trans_eq (by ring)
    have hz2:|z2-2*z1+z0|≤L*B*‖h‖^2:=by
      unfold z2 z1 z0 b
      rw [show L*smoothLocalAngle (x+h+h)-2*(L*smoothLocalAngle (x+h))+L*smoothLocalAngle x=
        L*(smoothLocalAngle (x+h+h)-2*smoothLocalAngle (x+h)+smoothLocalAngle x) by ring,abs_mul,abs_of_pos hLp]
      exact (mul_le_mul_of_nonneg_left hBd.2.2 hLp.le).trans_eq (by ring)
    have hg10:|g1-g0|≤G*L*B*‖h‖:=by
      exact ((HG z0 z1).1.trans (mul_le_mul_of_nonneg_left hz10 hG.le)).trans_eq (by ring)
    have hg2:|g2-2*g1+g0|≤G*(2*B^2+B)*L^2*‖h‖^2:=by
      let e2:=g2-g1-deriv angleCut z1*(z2-z1)
      let e0:=g0-g1-deriv angleCut z1*(z0-z1)
      have he:g2-2*g1+g0=e2+e0+deriv angleCut z1*(z2-2*z1+z0):=by unfold e2 e0;ring
      have h2:|e2|≤G*(L*B*‖h‖)^2:=(HG z1 z2).2.2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz21 2) hG.le)
      have h0:|e0|≤G*(L*B*‖h‖)^2:=by
        refine (HG z1 z0).2.2.trans ?_
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz10 2) hG.le
      have hder:|deriv angleCut z1*(z2-2*z1+z0)|≤G*(L*B*‖h‖^2):=by
        rw [abs_mul]
        exact mul_le_mul (HG z1 z1).2.1 hz2 (abs_nonneg _) hG.le
      rw [he]
      refine ((abs_add _ _).trans (add_le_add_right (abs_add _ _) _)).trans
        ((add_le_add (add_le_add h2 h0) hder).trans ?_)
      have hhL:L≤L^2:=by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hhL (by positivity:G*B*‖h‖^2≥0)]
    have ha0:=angularBaseFactor_bounds x
    have ha1:=angularBaseFactor_bounds (x+h)
    have ha2:=angularBaseFactor_bounds (x+h+h)
    have hg0:|g0|≤1:=by unfold g0;rw [abs_of_nonneg (angleCut_nonneg _)];exact angleCut_le_one _
    have ha1abs:|a (x+h)|≤1:=by rw [abs_of_nonneg ha1.1];exact ha1.2
    have ha2abs:|a (x+h+h)|≤1:=by rw [abs_of_nonneg ha2.1];exact ha2.2
    have hFirst: |a (x+h)*g1-a x*g0|≤(G*L*B+A)*‖h‖:=by
      rw [show a (x+h)*g1-a x*g0=a (x+h)*(g1-g0)+(a (x+h)-a x)*g0 by ring]
      refine (abs_add _ _).trans ?_
      rw [abs_mul,abs_mul]
      have h1:=mul_le_mul ha1abs hg10 (abs_nonneg _) (by norm_num:0≤(1:ℝ))
      have h2:=mul_le_mul hAd.1 hg0 (abs_nonneg _) (by positivity:A*‖h‖≥0)
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hSecond: |a (x+h+h)*g2-2*(a (x+h)*g1)+a x*g0|≤
       (G*(2*B^2+B)*L^2+2*A*G*L*B+A)*‖h‖^2:=by
      rw [show a (x+h+h)*g2-2*(a (x+h)*g1)+a x*g0=
        a (x+h+h)*(g2-2*g1+g0)+2*(a (x+h+h)-a (x+h))*(g1-g0)+
          (a (x+h+h)-2*a (x+h)+a x)*g0 by ring]
      refine ((abs_add _ _).trans (add_le_add_right (abs_add _ _) _)).trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have h1:=mul_le_mul ha2abs hg2 (abs_nonneg _) (by norm_num:0≤(1:ℝ))
      have h2:=mul_le_mul (mul_le_mul_of_nonneg_left hAd.2.1 (by norm_num:0≤(2:ℝ))) hg10
        (abs_nonneg _) (by positivity:0≤2*(A*‖h‖))
      have h3:=mul_le_mul hAd.2.2 hg0 (abs_nonneg _) (by positivity:A*‖h‖^2≥0)
      exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    constructor
    · change |a (x+h)*g1-a x*g0|≤C*L*‖h‖
      refine hFirst.trans (mul_le_mul_of_nonneg_right ?_ hh0)
      have hA':A≤A*L:=le_mul_of_one_le_right hA.le hL
      have hsum:G*B+A≤C:=by
        unfold C
        nlinarith [mul_nonneg hG.le (by positivity:0≤2*B^2+B),mul_nonneg (by positivity:0≤2*A*G) hB.le]
      calc
        _≤(G*B+A)*L:=by nlinarith only [hA']
        _≤_:=mul_le_mul_of_nonneg_right hsum hLp.le
    · change |a (x+h+h)*g2-2*(a (x+h)*g1)+a x*g0|≤C*L^2*‖h‖^2
      refine hSecond.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have hsq:1≤L^2:=by nlinarith
      have hL2:L≤L^2:=by nlinarith
      have hsum:G*(2*B^2+B)+2*A*G*B+A≤C:=by unfold C;nlinarith [mul_nonneg hG.le hB.le]
      calc
        _≤(G*(2*B^2+B)+2*A*G*B+A)*L^2:=by
          nlinarith only [mul_le_mul_of_nonneg_left hsq hA.le,mul_le_mul_of_nonneg_left hL2 (by positivity:2*A*G*B≥0)]
        _≤_:=mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- The same difference bounds for every actual rotated multiplier.
The rotation is a genuine linear isometry, so no angular constants
are introduced. -/
theorem actual_angular_projection_differences:
    ∃ C:ℝ,0<C∧∀L θ:ℝ,1≤L→∀x h:E,‖h‖≤1→
      |firstDiff (angularProjectionSymbol L θ) x h|≤C*L*‖h‖∧
      |secondDiff (angularProjectionSymbol L θ) x h|≤C*L^2*‖h‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_angular_base_differences
  refine ⟨C,hC,fun L θ hL x h hh=>?_⟩
  have hh':‖sectorFrame θ h‖≤1:=by simpa using hh
  simpa only [firstDiff,secondDiff,angularProjectionSymbol,map_add,(sectorFrame θ).norm_map] using
    H L hL (sectorFrame θ x) (sectorFrame θ h) hh'

end
end PlanarFourier

