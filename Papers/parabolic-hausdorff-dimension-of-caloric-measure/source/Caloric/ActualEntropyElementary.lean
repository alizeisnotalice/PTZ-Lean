import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Exact, rational, outward enclosures for the appendix. The analytic
validity is proved independently of any finite numerical computation. -/
namespace Caloric.Actual
open Set Real Finset
open scoped BigOperators

def certQ : ℚ := 10^12

def certDown (x : ℚ) : ℚ := (⌊certQ*x⌋:ℤ)/certQ
def certUp (x : ℚ) : ℚ := certDown x+1/certQ

lemma certQ_pos : 0<certQ := by norm_num [certQ]

lemma certDown_le (x : ℚ) : certDown x≤x := by
  unfold certDown
  apply (div_le_iff₀ certQ_pos).2
  simpa [mul_comm] using (Int.floor_le (certQ*x))

lemma le_certUp (x : ℚ) : x≤certUp x := by
  have h := Int.lt_floor_add_one (certQ*x)
  unfold certUp certDown
  rw [←add_div]
  apply (le_div_iff₀ certQ_pos).2
  simpa [mul_comm] using h.le

def certPiLo : ℚ := 314159265358979323846/10^20
def certPiHi : ℚ := 314159265358979323847/10^20

lemma certPiLo_pos : 0<certPiLo := by norm_num [certPiLo]
lemma certPiLo_le : (certPiLo:ℝ)≤π := by
  norm_num [certPiLo] <;> linarith [Real.pi_gt_d20]
lemma certPiHi_ge : π≤(certPiHi:ℝ) := by
  norm_num [certPiHi] <;> linarith [Real.pi_lt_d20]
lemma certPiHi_pos : 0<certPiHi := by norm_num [certPiHi]

def certSqrtIndex (x : ℚ) : ℕ := Nat.sqrt (⌊certQ^2*x⌋:ℤ).toNat
def certSqrtLo (x : ℚ) : ℚ := (certSqrtIndex x:ℚ)/certQ
def certSqrtHi (x : ℚ) : ℚ := ((certSqrtIndex x:ℚ)+1)/certQ

lemma certSqrtLo_nonneg (x : ℚ) : 0≤certSqrtLo x := by
  unfold certSqrtLo;exact div_nonneg (by positivity) certQ_pos.le

lemma certSqrtHi_pos (x : ℚ) : 0<certSqrtHi x := by
  unfold certSqrtHi;exact div_pos (by positivity) certQ_pos

lemma certSqrtIndex_sq (x : ℚ) (hx : 0≤x) :
    (certSqrtIndex x:ℚ)^2≤certQ^2*x ∧
      certQ^2*x<((certSqrtIndex x:ℚ)+1)^2 := by
  let y := certQ^2*x
  have hy : 0≤y := mul_nonneg (sq_nonneg _) hx
  have hn : 0≤⌊y⌋ := Int.floor_nonneg.2 hy
  let n := (⌊y⌋:ℤ).toNat
  have hcast : (n:ℚ)=(⌊y⌋:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hl : ((Nat.sqrt n:ℕ):ℚ)^2≤(n:ℚ) := by
    exact_mod_cast Nat.sqrt_le' n
  have hlt : y<(n:ℚ)+1 := by rw [hcast];exact Int.lt_floor_add_one y
  have hn2 : n+1≤(Nat.sqrt n+1)^2 := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n)
  have hn3 : (n:ℚ)+1≤((Nat.sqrt n:ℚ)+1)^2 := by exact_mod_cast hn2
  change ((Nat.sqrt n:ℕ):ℚ)^2≤y ∧ y<((Nat.sqrt n:ℚ)+1)^2
  have hnle : (n:ℚ)≤y := by rw [hcast];exact Int.floor_le y
  exact ⟨hl.trans hnle,hlt.trans_le hn3⟩

lemma certSqrt_encloses (x : ℚ) (hx : 0≤x) :
    (certSqrtLo x:ℝ)≤√(x:ℝ) ∧ √(x:ℝ)≤(certSqrtHi x:ℝ) := by
  obtain ⟨hl,hu⟩ := certSqrtIndex_sq x hx
  have hQ : (0:ℝ)<certQ := by exact_mod_cast certQ_pos
  have hl' : (certSqrtIndex x:ℝ)^2≤(certQ:ℝ)^2*(x:ℝ) := by exact_mod_cast hl
  have hu' : (certQ:ℝ)^2*(x:ℝ)<((certSqrtIndex x:ℝ)+1)^2 := by exact_mod_cast hu
  have hx' : (0:ℝ)≤x := by exact_mod_cast hx
  have hL : ((certSqrtIndex x:ℝ)/(certQ:ℝ))^2≤(x:ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hQ)).2 (by simpa [mul_comm] using hl')
  have hU : (x:ℝ)≤(((certSqrtIndex x:ℝ)+1)/(certQ:ℝ))^2 := by
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hQ)).2 (by simpa [mul_comm] using hu'.le)
  unfold certSqrtLo certSqrtHi
  push_cast
  exact ⟨by nlinarith [sq_sqrt hx',sqrt_nonneg (x:ℝ)],by
    have hnn : 0≤((certSqrtIndex x:ℝ)+1)/(certQ:ℝ) := by positivity
    nlinarith [sq_sqrt hx',sqrt_nonneg (x:ℝ)]⟩

noncomputable def atanPolyR (x : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range (2*N),(-1:ℝ)^i*x^(2*i+1)/(2*i+1:ℕ)

def atanPolyQ (x : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ range (2*N),(-1:ℚ)^i*x^(2*i+1)/(2*i+1:ℕ)

lemma atanPoly_cast (x : ℚ) (N : ℕ) :
    (atanPolyQ x N:ℝ)=atanPolyR (x:ℝ) N := by
  unfold atanPolyQ atanPolyR;push_cast;rfl

lemma atanPoly_hasDerivAt (x : ℝ) (N : ℕ) :
    HasDerivAt (fun u=>atanPolyR u N)
      ((1-x^(4*N))/(1+x^2)) x := by
  have hsum : HasDerivAt (fun u=>∑ i ∈ range (2*N),(-1:ℝ)^i*u^(2*i+1)/(2*i+1:ℕ))
      (∑ i ∈ range (2*N),(-x^2)^i) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    have h := ((hasDerivAt_pow (2*i+1) x).const_mul ((-1:ℝ)^i)).div_const
        ((2*i+1:ℕ):ℝ)
    convert h using 1
    simp only [Nat.add_sub_cancel]
    have hDen : (((2*i+1:ℕ):ℝ))≠0 := by positivity
    symm
    apply (div_eq_iff hDen).2
    have hxpow : (-x^2)^i=(-1)^i*x^(2*i) := by
      rw [show -x^2=(-1)*x^2 by ring,mul_pow,←pow_mul]
    rw [hxpow]
    ring
  have hD : (0:ℝ)<1+x^2 := by positivity
  have hPow : (-x^2)^(2*N)=x^(4*N) := by
    rw [pow_mul,show (-x^2)^2=x^4 by ring,←pow_mul]
  have he : (∑ i ∈ range (2*N),(-x^2)^i)=(1-x^(4*N))/(1+x^2) := by
    apply (eq_div_iff hD.ne').2
    have hh := geom_sum_mul_neg (-x^2) (2*N)
    rw [show (1-(-x^2))=1+x^2 by ring,hPow] at hh
    exact hh
  unfold atanPolyR
  rw [←he]
  exact hsum

lemma atanPoly_bounds (N : ℕ) {x : ℝ} (hx : 0≤x) :
    atanPolyR x N≤arctan x ∧
      arctan x≤atanPolyR x N+x^(4*N+1)/(4*N+1:ℕ) := by
  let F (y : ℝ) := arctan y-atanPolyR y N
  let G (y : ℝ) := y^(4*N+1)/(4*N+1:ℕ)-F y
  have hF (y : ℝ) : HasDerivAt F (y^(4*N)/(1+y^2)) y := by
    have h := (Real.hasDerivAt_arctan y).sub (atanPoly_hasDerivAt y N)
    convert h using 1 <;> field_simp [show (1+y^2:ℝ)≠0 by positivity] <;> ring
  have hG (y : ℝ) : HasDerivAt G (y^(4*N)-y^(4*N)/(1+y^2)) y := by
    have h := ((hasDerivAt_pow (4*N+1) y).div_const ((4*N+1:ℕ):ℝ)).sub (hF y)
    convert h using 1 <;> simp <;> field_simp [show ((4*N+1:ℕ):ℝ)≠0 by positivity]
  have hmF : MonotoneOn F (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun y hy=>(hF y).continuousAt.continuousWithinAt
    · exact fun y hy=>(hF y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hF y).deriv]
      have hy' : 0≤y := (interior_subset hy).1
      positivity
  have hmG : MonotoneOn G (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun y hy=>(hG y).continuousAt.continuousWithinAt
    · exact fun y hy=>(hG y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hG y).deriv]
      have hy' : 0≤y := (interior_subset hy).1
      have hD : 0<1+y^2 := by positivity
      apply sub_nonneg.2
      apply (div_le_iff₀ hD).2
      have hn : 0≤y^(4*N) := pow_nonneg hy' _
      nlinarith [mul_nonneg hn (sq_nonneg y)]
  have hZ : atanPolyR 0 N=0 := by
    unfold atanPolyR
    apply sum_eq_zero
    intro i hi
    simp [zero_pow (show 2*i+1≠0 by omega)]
  have hF0 : F 0=0 := by simp [F,hZ]
  have hG0 : G 0=0 := by simp [G,hF0,zero_pow (show 4*N+1≠0 by omega)]
  have hf0 := hmF ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  have hg0 := hmG ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  rw [hF0] at hf0
  rw [hG0] at hg0
  change 0≤arctan x-atanPolyR x N at hf0
  change 0≤x^(4*N+1)/(4*N+1:ℕ)-(arctan x-atanPolyR x N) at hg0
  constructor <;> linarith

def atanSmallLo (x : ℚ) : ℚ := atanPolyQ x 8
def atanSmallHi (x : ℚ) : ℚ := atanPolyQ x 8+x^33/33

lemma atanSmall_bounds {x : ℚ} (hx : 0≤x) :
    (atanSmallLo x:ℝ)≤arctan (x:ℝ) ∧
      arctan (x:ℝ)≤(atanSmallHi x:ℝ) := by
  have h := atanPoly_bounds 8 (show (0:ℝ)≤x by exact_mod_cast hx)
  unfold atanSmallLo atanSmallHi
  push_cast
  rw [atanPoly_cast]
  norm_num at h ⊢
  exact h

lemma arctan_reduce_one {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    arctan x=π/4-arctan ((1-x)/(1+x)) := by
  let y := (1-x)/(1+x)
  have hD : 0<1+x := by linarith
  have hxy : x*y<1 := by
    unfold y
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hD).2
    nlinarith [sq_nonneg x]
  have hEq : (x+y)/(1-x*y)=1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hxy.ne.symm)).2
    unfold y
    field_simp [hD.ne'] <;> ring
  have h := Real.arctan_add hxy
  rw [hEq,Real.arctan_one] at h
  unfold y at h
  linarith

def atanUnitLo (x : ℚ) : ℚ :=
  if x≤1/2 then atanSmallLo x else certPiLo/4-atanSmallHi ((1-x)/(1+x))
def atanUnitHi (x : ℚ) : ℚ :=
  if x≤1/2 then atanSmallHi x else certPiHi/4-atanSmallLo ((1-x)/(1+x))

lemma atanUnit_bounds {x : ℚ} (hx : 0≤x) (h1 : x≤1) :
    (atanUnitLo x:ℝ)≤arctan (x:ℝ) ∧ arctan (x:ℝ)≤(atanUnitHi x:ℝ) := by
  by_cases h : x≤1/2
  · unfold atanUnitLo atanUnitHi
    rw [if_pos h,if_pos h]
    exact atanSmall_bounds hx
  · unfold atanUnitLo atanUnitHi
    rw [if_neg h,if_neg h]
    have hY : 0≤(1-x)/(1+x) := div_nonneg (sub_nonneg.2 h1) (by linarith)
    obtain ⟨hl,hu⟩ := atanSmall_bounds hY
    push_cast at hl hu ⊢
    rw [arctan_reduce_one (show (0:ℝ)≤x by exact_mod_cast hx)
      (show (x:ℝ)≤1 by exact_mod_cast h1)]
    exact ⟨by linarith [certPiLo_le],by linarith [certPiHi_ge]⟩

def atanCertLo (x : ℚ) : ℚ :=
  if x≤1 then atanUnitLo x else certPiLo/2-atanUnitHi x⁻¹
def atanCertHi (x : ℚ) : ℚ :=
  if x≤1 then atanUnitHi x else certPiHi/2-atanUnitLo x⁻¹

theorem atanCert_bounds {x : ℚ} (hx : 0≤x) :
    (atanCertLo x:ℝ)≤arctan (x:ℝ) ∧ arctan (x:ℝ)≤(atanCertHi x:ℝ) := by
  by_cases h : x≤1
  · simpa [atanCertLo,atanCertHi,h] using atanUnit_bounds hx h
  · unfold atanCertLo atanCertHi
    rw [if_neg h,if_neg h]
    obtain ⟨hl,hu⟩ := atanUnit_bounds (inv_nonneg.2 hx)
      (by exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h)))
    push_cast at hl hu ⊢
    have hp : (0:ℝ)<x := by exact_mod_cast (zero_lt_one.trans (lt_of_not_ge h))
    have he := Real.arctan_inv_of_pos hp
    exact ⟨by linarith [certPiLo_le],by linarith [certPiHi_ge]⟩

def logPolyQ (u : ℚ) : ℚ :=
  2*∑ i ∈ range 16,u^(2*i+1)/(2*i+1:ℕ)

def logUnitLo (z : ℚ) : ℚ := logPolyQ ((z-1)/(z+1))
def logUnitHi (z : ℚ) : ℚ :=
  let u := (z-1)/(z+1)
  logPolyQ u+2*u^33/(1-u^2)

lemma logUnit_bounds {z : ℚ} (hz : 1≤z) :
    (logUnitLo z:ℝ)≤log z ∧ log z≤(logUnitHi z:ℝ) := by
  let x : ℝ := z
  let u := (x-1)/(x+1)
  have hx : 1≤x := by unfold x;exact_mod_cast hz
  have hD : 0<x+1 := by linarith
  have hu0 : 0≤u := div_nonneg (sub_nonneg.2 hx) hD.le
  have hu1 : u<1 := (div_lt_iff₀ hD).2 (by linarith)
  have he : (1+u)/(1-u)=x := by
    unfold u
    field_simp [hD.ne',show (1-(x-1)/(x+1))≠0 by
      change 1-u≠0;linarith] <;> ring
  have hl := Real.sum_range_le_log_div hu0 hu1 16
  have hh := Real.log_div_le_sum_range_add hu0 hu1 16
  rw [he] at hl hh
  unfold logUnitLo logUnitHi logPolyQ
  push_cast
  change 2*(∑ i ∈ range 16,u^(2*i+1)/(2*(i:ℝ)+1))≤log x ∧
    log x≤2*(∑ i ∈ range 16,u^(2*i+1)/(2*(i:ℝ)+1))+2*u^33/(1-u^2)
  constructor
  · linarith
  · have hh' : log x≤2*((∑ i ∈ range 16,u^(2*i+1)/(2*(i:ℝ)+1))+u^33/(1-u^2)) := by
      norm_num only [show (2*16+1:ℕ)=33 by decide] at hh
      linarith
    exact hh'.trans_eq (by ring)
  
def logScale (x : ℚ) : ℤ :=
  let k : ℤ := (x.num.natAbs.log2:ℤ)-(x.den.log2:ℤ)
  if x/(2:ℚ)^k<1 then k-1 else k

def logScaled (x : ℚ) : ℚ := x/(2:ℚ)^logScale x

def logCertOK (x : ℚ) : Prop := 0<x ∧ 1≤logScaled x ∧ logScaled x≤2
instance (x : ℚ) : Decidable (logCertOK x) := by unfold logCertOK;infer_instance

def log2Lo : ℚ := logUnitLo 2
def log2Hi : ℚ := logUnitHi 2

def logCertLo (x : ℚ) : ℚ :=
  let k := logScale x
  let v := if 0≤k then log2Lo else log2Hi
  certDown ((k:ℚ)*v+logUnitLo (logScaled x))

def logCertHi (x : ℚ) : ℚ :=
  let k := logScale x
  let v := if 0≤k then log2Hi else log2Lo
  certUp ((k:ℚ)*v+logUnitHi (logScaled x))

lemma logCert_bounds {x : ℚ} (hx : logCertOK x) :
    (logCertLo x:ℝ)≤log x ∧ log x≤(logCertHi x:ℝ) := by
  obtain ⟨hx,hz,hz'⟩ := hx
  let k := logScale x
  let z := logScaled x
  have hk : (0:ℝ)<(2:ℝ)^k := zpow_pos (by norm_num) _
  have hz0 : (0:ℝ)<z := by exact_mod_cast (zero_lt_one.trans_le hz)
  have hprod : (x:ℝ)=(2:ℝ)^k*(z:ℝ) := by
    unfold z logScaled k
    push_cast
    field_simp [zpow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
  have hlog : log (x:ℝ)=(k:ℝ)*log 2+log z := by
    rw [hprod,Real.log_mul hk.ne' hz0.ne',Real.log_zpow]
  obtain ⟨hl,hu⟩ := logUnit_bounds hz
  obtain ⟨hl2,hu2⟩ := logUnit_bounds (z:=2) (by norm_num)
  have hdl : (logCertLo x:ℝ)≤
      (k:ℝ)*(if 0≤k then (log2Lo:ℝ) else (log2Hi:ℝ))+(logUnitLo z:ℝ) := by
    have h := certDown_le ((k:ℚ)*(if 0≤k then log2Lo else log2Hi)+logUnitLo z)
    unfold logCertLo
    change (certDown ((k:ℚ)*(if 0≤k then log2Lo else log2Hi)+logUnitLo z):ℝ)≤_
    by_cases hK:0≤k
    · simp only [if_pos hK] at h ⊢
      exact_mod_cast h
    · simp only [if_neg hK] at h ⊢
      exact_mod_cast h
  have hdu : (k:ℝ)*(if 0≤k then (log2Hi:ℝ) else (log2Lo:ℝ))+(logUnitHi z:ℝ)≤
      (logCertHi x:ℝ) := by
    have h := le_certUp ((k:ℚ)*(if 0≤k then log2Hi else log2Lo)+logUnitHi z)
    unfold logCertHi
    change _≤(certUp ((k:ℚ)*(if 0≤k then log2Hi else log2Lo)+logUnitHi z):ℝ)
    by_cases hK:0≤k
    · simp only [if_pos hK] at h ⊢
      exact_mod_cast h
    · simp only [if_neg hK] at h ⊢
      exact_mod_cast h
  unfold log2Lo log2Hi at hdl hdu
  push_cast at hl2 hu2
  rw [hlog]
  by_cases h : 0≤k
  · rw [if_pos h] at hdl hdu
    have hk0 : (0:ℝ)≤k := by exact_mod_cast h
    constructor
    · exact hdl.trans (add_le_add (mul_le_mul_of_nonneg_left hl2 hk0) hl)
    · exact (add_le_add (mul_le_mul_of_nonneg_left hu2 hk0) hu).trans hdu
  · rw [if_neg h] at hdl hdu
    have hk0 : (k:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    constructor
    · exact hdl.trans (add_le_add (mul_le_mul_of_nonpos_left hu2 hk0) hl)
    · exact (add_le_add (mul_le_mul_of_nonpos_left hl2 hk0) hu).trans hdu

end Caloric.Actual
