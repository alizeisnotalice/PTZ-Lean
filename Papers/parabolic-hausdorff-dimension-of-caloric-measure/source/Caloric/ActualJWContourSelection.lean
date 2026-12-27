import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/-! Exact uniform scalar choice of the two physical branch
parameters for the actual Jones--Wolff level contours. A fixed
dyadic shell count N≥1 suffices for every finite disk in the
minimum mesh. In the circular branch we leave a fixed logarithmic
annulus of width 4, retain the actual local m/r gradient scale, and
make the far Cauchy contribution ≤m/4. The complementary branch
takes the genuine boundary disk and has m/r=O(MN).
Source-only. -/
noncomputable section
namespace Caloric.Actual
open Real

def jwContourConstant:ℝ:=16*Real.exp 4

theorem jwContourConstant_pos:0<jwContourConstant:=by
  unfold jwContourConstant; positivity

theorem jwContourConstant_ge_one:1≤jwContourConstant:=by
  unfold jwContourConstant
  have h:=Real.one_le_exp (by norm_num:0≤(4:ℝ))
  linarith

theorem jw_contour_scalar_selection {m ℓ r M:ℝ}(hm:0<m)
    (hℓ:0<ℓ)(hr:0<r)(hM:0<M)(N:ℕ)(hN:0<N)
    (hmℓ:m≤M*ℓ):
    let α:=m/(jwContourConstant*M*(N:ℝ))
    let L:=Real.exp 4*α
    0<α∧α<L∧L≤ℓ/2∧4≤Real.log L-Real.log α∧
    (4*M*(N:ℝ))*L≤m/4∧
    (2*r≤α→m/(α-r)+4*M*(N:ℝ)≤
      (2*jwContourConstant+4)*M*(N:ℝ))∧
    (α<2*r→m/r≤2*jwContourConstant*M*(N:ℝ)):=by
  dsimp
  let d:=jwContourConstant*M*(N:ℝ)
  let α:=m/d
  let L:=Real.exp 4*α
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hN1:1≤(N:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have hd:0<d:=by unfold d;positivity [jwContourConstant_pos]
  have hα:0<α:=div_pos hm hd
  have hExp:1<Real.exp 4:=by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hL:α<L:=by unfold L;nlinarith [mul_lt_mul_of_pos_right hExp hα]
  have hαd:α*d=m:=div_mul_cancel₀ _ hd.ne'
  have hLL: L=m/(16*M*(N:ℝ)):=by
    unfold L α d jwContourConstant
    field_simp [hM.ne',hNr.ne',(Real.exp_pos 4).ne']
    <;> ring
  have hLm: L≤ℓ/2:=by
    rw [hLL]
    apply (div_le_iff₀ (by positivity:0<16*M*(N:ℝ))).mpr
    have h1:M*ℓ≤M*ℓ*(N:ℝ):=by
      simpa using mul_le_mul_of_nonneg_left hN1 (mul_nonneg hM.le hℓ.le)
    nlinarith
  have hLog:Real.log L-Real.log α=4:=by
    unfold L
    rw [Real.log_mul (Real.exp_pos 4).ne' hα.ne',Real.log_exp]
    ring
  have hBudget:(4*M*(N:ℝ))*L=m/4:=by
    rw [hLL]
    field_simp [hM.ne',hNr.ne']
    <;> ring
  refine ⟨hα,hL,hLm,hLog.ge,hBudget.le,?_,?_⟩
  · intro h
    have hDen:0<α-r:=by linarith
    have hMα:m/α=d:=by
      apply (div_eq_iff hα.ne').mpr
      linarith only [hαd,mul_comm d α]
    have hMain:m/(α-r)≤2*d:=by
      apply (div_le_iff₀ hDen).mpr
      have h1:=mul_le_mul_of_nonneg_left (show α≤2*(α-r) by linarith) hd.le
      nlinarith [hαd,h1]
    unfold d at hMain
    nlinarith
  · intro h
    apply (div_le_iff₀ hr).mpr
    have h1:=mul_le_mul_of_nonneg_right h.le hd.le
    unfold d at hαd h1
    nlinarith [hαd,h1]

/-- A true small-mass Type II disk cannot land in the nonboundary
branch; its mass/radius ratio is ≤ρ^δ≤1, while the denominator of
the selected contour scale is at least one. -/
theorem jw_typeII_boundary_selected {m r M ρ δ:ℝ}
    (hm:0<m)(hr:0<r)(hM:1≤M)(N:ℕ)(hN:0<N)
    (hρ:0<ρ)(hρ1:ρ≤1)(hδ:0<δ)(hType:m≤r*ρ^δ):
    m/(jwContourConstant*M*(N:ℝ))<2*r∧m/r≤ρ^δ:=by
  have hNr:1≤(N:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have hd:1≤jwContourConstant*M*(N:ℝ):=by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le jwContourConstant_ge_one hM) hNr
  have hPow:ρ^δ≤1:=Real.rpow_le_one hρ.le hρ1 hδ.le
  have hrho:0≤ρ^δ:=Real.rpow_nonneg hρ.le _
  constructor
  · apply (div_lt_iff₀ (by linarith:0<jwContourConstant*M*(N:ℝ))).mpr
    have hmr:m≤r:=hType.trans (by simpa using mul_le_mul_of_nonneg_left hPow hr.le)
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hd)]
  · exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hType)

#print axioms jw_contour_scalar_selection
#print axioms jw_typeII_boundary_selected
end Caloric.Actual
