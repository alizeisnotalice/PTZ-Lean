import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Quantitative local logarithmic absorption ratios. The small
Poisson distortion error e=O(1/R) beats the shrinkage in normalized
capacity uniformly over every old Robin constant γ≥γ₀>0, even
when γ is unbounded. Both ratios used by the actual two-circle
comparator follow from the true local Green/Robin bounds; no
global harmonic measure claim is a premise. Source-only. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped Topology
namespace Caloric.Actual
open Filter

theorem jw_local_absorption_ratio
    {α e γ₀ γ L ε c pK pB:ℝ}
    (hα:0<α)(hα1:α≤1)
    (he:0≤e)(heα:e≤α/4)(he1:e≤1)
    (hγ₀:0<γ₀)(hγ:γ₀≤γ)(hL:0≤L)
    (hε:0<ε)(hε1:ε≤1)(hc:0≤c)(hcD:c≤L+γ₀)
    (heD:e≤(L+γ₀)/2)
    (hSmall:8*e*(L+γ₀+1)≤(α/2)*ε*γ₀)
    (hKlo:(α-e)/(L+γ+e)≤pK)
    (hKhi:pK≤(α+e)/(L+γ-e))
    (hBlo:(α-e)/(L+(1+ε)*γ+c+e)≤pB)
    (hBhi:pB≤(α+e)/(L+(1+ε)*γ+c-e)):
    0<(α-e)/(L+γ+e)∧(1+e)*pB≤(1-e)*pK∧pK/16≤pB:=by
  let D:=L+γ
  let DB:=L+(1+ε)*γ+c
  have hD:0<D:=by unfold D;linarith
  have hDbEq:DB=D+ε*γ+c:=by unfold DB D;ring
  have hγpos:0<γ:=hγ₀.trans_le hγ
  have hAdd:0≤ε*γ+c:=add_nonneg (mul_nonneg hε.le hγpos.le) hc
  have hDDB:D≤DB:=by rw [hDbEq];linarith
  have hDe:0<D-e:=by unfold D;linarith
  have hDpe:0<D+e:=by linarith
  have hDBme:0<DB-e:=by linarith
  have hDBpe:0<DB+e:=by linarith
  have hAme:0<α-e:=by linarith
  have hApe:0≤α+e:=by linarith
  have hQ:0≤1-e:=sub_nonneg.mpr he1
  have hEγ:0≤ε*γ:=mul_nonneg hε.le hγpos.le
  have hSmallD:8*e*(D+1)≤(α/2)*ε*γ:=by
    have hγfac:(D+1)*γ₀≤(L+γ₀+1)*γ:=by
      unfold D
      nlinarith [mul_nonneg (by linarith:0≤L+1) (sub_nonneg.mpr hγ)]
    have h1:=mul_le_mul_of_nonneg_left hγfac (by positivity:0≤8*e)
    have h2:=mul_le_mul_of_nonneg_right hSmall hγpos.le
    apply le_of_mul_le_mul_right _ hγ₀
    nlinarith [h1,h2]
  have hErr:5*e*D+(2*α+e)*e≤(α/2)*ε*γ:=by
    have h1:0≤e*D:=mul_nonneg he hD.le
    have h2:(2*α+e)*e≤3*e:=mul_le_mul_of_nonneg_right (by linarith) he
    nlinarith [hSmallD,h1,h2]
  have hGain:(α/2)*ε*γ≤(α-2*e)*(ε*γ+c):=by
    have h1:α/2≤α-2*e:=by linarith
    have h2:=mul_le_mul_of_nonneg_right h1 hEγ
    have h3:=mul_nonneg (by linarith:0≤α-2*e) hc
    nlinarith
  have hCrossAux:(α+3*e)*(D+e)≤(α-2*e)*(DB-e):=by
    rw [hDbEq]
    nlinarith [hGain,hErr]
  have hUp:(1+e)*(α+e)≤α+3*e:=by
    nlinarith [mul_le_mul_of_nonneg_right hα1 he,
      mul_le_mul_of_nonneg_right he1 he]
  have hLo:α-2*e≤(1-e)*(α-e):=by
    nlinarith [mul_le_mul_of_nonneg_right hα1 he,sq_nonneg e]
  have hCross:(1+e)*(α+e)*(D+e)≤(1-e)*(α-e)*(DB-e):=
    (mul_le_mul_of_nonneg_right hUp hDpe.le).trans
      (hCrossAux.trans (mul_le_mul_of_nonneg_right hLo hDBme.le))
  have hFrac:(1+e)*((α+e)/(DB-e))≤(1-e)*((α-e)/(D+e)):=by
    rw [←mul_div_assoc,←mul_div_assoc]
    exact (div_le_div_iff₀ hDBme hDpe).mpr hCross
  have hKlo':(α-e)/(D+e)≤pK:=hKlo
  have hKhi':pK≤(α+e)/(D-e):=hKhi
  have hBlo':(α-e)/(DB+e)≤pB:=hBlo
  have hBhi':pB≤(α+e)/(DB-e):=hBhi
  have hMain:(1+e)*pB≤(1-e)*pK:=calc
    _≤(1+e)*((α+e)/(DB-e)):=mul_le_mul_of_nonneg_left hBhi' (by linarith)
    _≤(1-e)*((α-e)/(D+e)):=hFrac
    _≤_:=mul_le_mul_of_nonneg_left hKlo' hQ
  have hDbDen:DB+e≤7*(D-e):=by
    have h1:ε*γ≤γ:=by nlinarith [mul_le_mul_of_nonneg_right hε1 hγpos.le]
    have h2:γ≤D:=by unfold D;linarith
    have h3:c≤D:=by unfold D;linarith
    have h4:e≤D/2:=by unfold D;linarith
    rw [hDbEq]
    nlinarith
  have hNum:α+e≤2*(α-e):=by linarith
  have hCross2:(α+e)*(DB+e)≤16*(α-e)*(D-e):=by
    calc
      _≤(2*(α-e))*(7*(D-e)):=mul_le_mul hNum hDbDen hDBpe.le
        (mul_nonneg (by norm_num) hAme.le)
      _=14*(α-e)*(D-e):=by ring
      _≤_:=by nlinarith [mul_nonneg hAme.le hDe.le]
  have hFrac2:(α+e)/(D-e)≤16*((α-e)/(DB+e)):=by
    rw [←mul_div_assoc]
    exact (div_le_div_iff₀ hDe hDBpe).mpr hCross2
  refine ⟨div_pos hAme hDpe,hMain,?_⟩
  have hh:pK≤16*pB:=hKhi'.trans (hFrac2.trans
    (mul_le_mul_of_nonneg_left hBlo' (by norm_num)))
  exact (div_le_iff₀ (by norm_num:0<(16:ℝ))).mpr (by nlinarith)

/-- Logarithmic denominator losses are dominated by an inverse
radius error: a uniform large radius exists for each fixed
positive shrinkage exponent and positive lower Robin bound. -/
theorem jw_ratio_error_eventually {A α ε γ₀:ℝ}
    (hA:0≤A)(hα:0<α)(hε:0<ε)(hγ₀:0<γ₀):
    ∀ᶠ R:ℝ in atTop,
      0<R∧8*(A/R)*(Real.log R+γ₀+1)≤(α/2)*ε*γ₀:=by
  have hLog:Tendsto (fun R:ℝ=>Real.log R/R) atTop (𝓝 0):=
    by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hInv:Tendsto (fun R:ℝ=>1/R) atTop (𝓝 0):=by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0))
  have hAux:Tendsto (fun R:ℝ=>(8*A)*(Real.log R/R+(γ₀+1)*(1/R))) atTop (𝓝 0):=by
    have H:= (hLog.add (hInv.const_mul (γ₀+1))).const_mul (8*A)
    simpa using H
  have hT:Tendsto (fun R:ℝ=>8*(A/R)*(Real.log R+γ₀+1)) atTop (𝓝 0):=by
    apply (tendsto_congr' ?_).mpr hAux
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    field_simp
    <;> ring
  have hPos:0<(α/2)*ε*γ₀:=by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hT.eventually (Iio_mem_nhds hPos)] with R hR hBound
  exact ⟨hR,hBound.le⟩

#print axioms jw_local_absorption_ratio
#print axioms jw_ratio_error_eventually
end Caloric.Actual
