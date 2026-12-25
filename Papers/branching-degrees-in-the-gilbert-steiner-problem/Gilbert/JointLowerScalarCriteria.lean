import Gilbert.JointLowerSize
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
def gapRatio (c:ℝ):ℝ := (Real.sqrt c)⁻¹-1
def denseXi (c L₀:ℝ):ℝ := gapRatio c/(16*Real.exp L₀)
def denseB (L₀:ℝ):ℝ := Real.sqrt (2*L₀)
def denseShift (n L₀:ℝ) (s:ℕ):ℝ :=
  let t:=Real.sqrt (2*min L₀ (Real.log (n/s)))
  max 0 (t-t⁻¹)
lemma gap_pos {c:ℝ}(hc:0<c)(c1:c<1):0<gapRatio c:=by
  apply sub_pos.mpr
  rw [one_lt_inv₀ (Real.sqrt_pos.mpr hc)]
  nlinarith only [Real.sq_sqrt hc.le,Real.sqrt_nonneg c,c1]
lemma xi_pos {c L₀:ℝ}(hc:0<c)(c1:c<1):0<denseXi c L₀:=div_pos (gap_pos hc c1) (by positivity)
lemma denseShift_bound {L₀ n:ℝ} (L0:0≤L₀) (s:ℕ) : |denseShift n L₀ s|≤denseB L₀:=by
  let t:=Real.sqrt (2*min L₀ (Real.log (n/s)))
  have pt:0≤t:=Real.sqrt_nonneg _
  have tu:t≤denseB L₀:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  change |max 0 (t-t⁻¹)|≤denseB L₀
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le (Real.sqrt_nonneg _);exact (sub_le_self _ (inv_nonneg.mpr pt)).trans tu
/-- Pointwise dense receiver with the correct oversampling normalization.
The exponential envelope is evaluated against the post-deletion denominator n,
whereas the common empirical bound uses all 2m original vectors. -/
theorem dense_scalar {q k m M s:ℕ}{c p L₀:ℝ} (hq:0<q) (hk:0<k) (hs:0<s)(hsk:s≤k)
    (c0:0<c)(c1:c<1)(p1:p<1)
    (power:(2*(k:ℝ))^(2*(1-p))-1≤c*(1-p)*(q:ℝ))
    (Lmax:Real.log ((2*(k:ℝ))/s)≤L₀) (ovs:(m:ℝ)/k≤1+gapRatio c/4) (two:(m:ℝ)/k≤2)
    (mesh:2*(q:ℝ)/M≤denseXi c L₀) :
    ∃ t:ℝ,0<t ∧ 0≤denseShift (2*(k:ℝ)) L₀ s ∧ 0≤lambda (2*(k:ℝ)) p s ∧
    (s:ℝ)*denseShift (2*(k:ℝ)) L₀ s+2*(m:ℝ)*(Real.exp (t^2/2-t*denseShift (2*(k:ℝ)) L₀ s)/(Real.exp 1*t)+denseXi c L₀+2*(q:ℝ)/M)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s) := by
  let n:=2*(k:ℝ);let L:=Real.log (n/s);let t:=Real.sqrt (2*L);let b:=denseShift n L₀ s;let ρ:=(m:ℝ)/k;let g:=gapRatio c;let ξ:=denseXi c L₀
  have qp:(0:ℝ)<q:=Nat.cast_pos.mpr hq
  have sp:(0:ℝ)<s:=Nat.cast_pos.mpr hs
  have kp:(0:ℝ)<k:=Nat.cast_pos.mpr hk
  have k1:(1:ℝ)≤k:=by exact_mod_cast hk
  have sk:(s:ℝ)≤k:=by exact_mod_cast hsk
  have np:0<n:=by dsimp only [n];positivity
  have n1:1<n:=by dsimp only [n];linarith
  have sN: (s:ℝ)≤n:=by dsimp only [n];linarith
  have Lp:1/2≤L:=by
    have h: (2:ℝ)≤n/s:=(le_div_iff₀ sp).mpr (by dsimp only [n];linarith only [sk])
    exact (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans (Real.log_le_log (by norm_num) h)
  have tpos:0<t:=Real.sqrt_pos.mpr (by linarith)
  have tsq:t^2=2*L:=Real.sq_sqrt (by linarith)
  have t1:1≤t:=by nlinarith only [Lp,tsq,tpos]
  have invt:t⁻¹≤1:=(inv_le_one₀ tpos).mpr t1
  have bb: b=t-t⁻¹:=by change max 0 (_-_) = _; rw [min_eq_right Lmax];exact max_eq_right (by linarith only [invt,t1])
  have cut:=lambda_log_lower n1 p1 sp sN qp c0 power
  have ul:0≤lambda n p s:=(div_nonneg (by linarith only [mul_nonneg sp.le (show 0≤L by linarith)]) (mul_nonneg c0.le qp.le) : 0≤2*(s:ℝ)*L/(c*q)).trans cut
  have g0:0<g:=gap_pos c0 c1
  have ξp:0<ξ:=xi_pos c0 c1
  have R0:0≤ρ:=div_nonneg (Nat.cast_nonneg m) kp.le
  have R1:ρ-1≤g/4:=by linarith only [ovs]
  have R2:ρ≤2:=two
  have data:Real.exp (t^2/2-t*b)/(Real.exp 1*t)=((s:ℝ)/n)/t:=by
    have ti:t*t⁻¹=1:=mul_inv_cancel₀ tpos.ne'
    have z:t^2/2-t*b=1+(-L):=by rw [bb]; nlinarith only [tsq,ti]
    rw [z,Real.exp_add,Real.exp_neg,Real.exp_log (div_pos np sp)];field_simp [tpos.ne',np.ne',sp.ne',(Real.exp_pos 1).ne'] <;> ring
  have rat: n/(s:ℝ)≤Real.exp L₀:=by calc
    _=Real.exp L:= (Real.exp_log (div_pos np sp)).symm
    _≤_:=Real.exp_le_exp.mpr Lmax
  have gdef: 4*Real.exp L₀*ξ=g/4:=by dsimp only [ξ,denseXi,g];field_simp [(Real.exp_pos L₀).ne'] <;> ring
  have ratio:ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M) ≤g/4:=by
    rw [←gdef]
    calc
      _≤(2*Real.exp L₀)*(2*ξ):=mul_le_mul (mul_le_mul R2 rat (div_nonneg np.le sp.le) (by norm_num)) (by linarith only [mesh]) (by positivity) (by positivity)
      _ = _:=by ring
  have excess:(ρ-1)/t≤g/4:=by
    apply (div_le_iff₀ tpos).mpr
    exact R1.trans (by simpa using mul_le_mul_of_nonneg_left t1 (show 0≤g/4 by positivity))
  have main: b+ ρ/t+ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M)≤t/Real.sqrt c:=by
    have S:t*g≥g:=by simpa using mul_le_mul_of_nonneg_right t1 g0.le
    have U: t/Real.sqrt c = t+t*g:=by dsimp only [g,gapRatio];rw [div_eq_mul_inv];ring
    rw [bb,U];rw [sub_div,one_div] at excess;linarith only [excess,ratio,S,g0]
  have Rw:(s:ℝ)*(b+ρ/t+ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M)) = (s:ℝ)*b+2*(m:ℝ)*(((s:ℝ)/n)/t+ξ+2*(q:ℝ)/M):=by dsimp only [ρ,n];field_simp [kp.ne',sp.ne',tpos.ne'] <;> ring
  have maxb : (s:ℝ)*(t/Real.sqrt c)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda n p s):=by
    have bound:2*(s:ℝ)*L≤lambda n p s*(c*q):=(div_le_iff₀ (mul_pos c0 qp)).mp cut
    have Cq: (2*(s:ℝ)*L)*(s:ℝ)≤(lambda n p s*(c*q))*s:=mul_le_mul_of_nonneg_right bound sp.le
    apply (Real.le_sqrt (by positivity) (mul_nonneg (mul_nonneg qp.le sp.le) ul)).mpr
    rw [mul_pow,div_pow,Real.sq_sqrt c0.le,tsq]
    apply le_of_mul_le_mul_right (a:=c) _ c0
    calc
      _ = 2*(s:ℝ)*L*s := by field_simp [c0.ne'] <;> ring
      _ ≤ _ := Cq
      _ = _ := by ring
  refine ⟨t,tpos,le_max_left _ _,ul,?_⟩
  change (s:ℝ)*b+2*(m:ℝ)*(Real.exp (t^2/2-t*b)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) ≤ _
  rw [data,←Rw];exact (mul_le_mul_of_nonneg_left main sp.le).trans maxb
end GS.JointLower
