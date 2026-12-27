import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Jones--Wolff §2 (2.1), and the two explicitly separate Type I /
Type II sums on p.143. These are exact finite-sum and real-power
consequences of genuine mass, length, capacity/content, and flux
inputs. The existence and numerical properties of the modified
domain, Green level curves and actual harmonic masses must be proved
separately; this file does not posit them as a final theorem.
Source-only candidate. -/
noncomputable section
open scoped BigOperators
namespace Caloric.Actual

theorem jw_heavy_lengths_le {I:Type*} (S:Finset I) (ℓ w:I→ℝ)
    {M c:ℝ}(hM:0<M)(hc:0<c)
    (hHeavy:∀i∈S,c*M*ℓ i≤w i)
    (hMass:∑i∈S,w i≤1):
    ∑i∈S,ℓ i≤1/(c*M) := by
  apply (le_div_iff₀ (mul_pos hc hM)).mpr
  rw [mul_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum hHeavy).trans hMass

theorem jw_heavy_enlarged_power_cost {I:Type*} (S:Finset I) (ℓ w:I→ℝ)
    {M c B s:ℝ}(hM:0<M)(hc:0<c)(hB:0≤B)(hs:1≤s)
    (hℓ:∀i∈S,0≤ℓ i∧ℓ i≤1)
    (hHeavy:∀i∈S,c*M*ℓ i≤w i)
    (hMass:∑i∈S,w i≤1):
    ∑i∈S,(B*ℓ i)^s≤B^s/(c*M):=by
  calc
    _=∑i∈S,B^s*(ℓ i)^s:=Finset.sum_congr rfl (fun i hi=>Real.mul_rpow hB (hℓ i hi).1)
    _≤∑i∈S,B^s*ℓ i:=Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (hℓ i hi).1 (hℓ i hi).2 (by norm_num:0≤(1:ℝ)) hs)
      (Real.rpow_nonneg hB _))
    _=B^s*(∑i∈S,ℓ i):=by rw [Finset.mul_sum]
    _≤B^s*(1/(c*M)):=mul_le_mul_of_nonneg_left
      (jw_heavy_lengths_le S ℓ w hM hc hHeavy hMass) (Real.rpow_nonneg hB _)
    _=_:=by ring

/-- Type I: r_i≤ρ and w_i≥r_i ρ^{ε/2} imply the actual sum of
the original pre-replacement capacity-content bounds is at most
C ρ^{ε/2}. -/
theorem jw_typeI_content_cost {I:Type*} (S:Finset I) (r w cost:I→ℝ)
    {ρ ε C:ℝ} (hρ:0<ρ) (hε:0<ε) (hC:0≤C)
    (hr:∀i∈S,0≤r i∧r i≤ρ)
    (hI:∀i∈S,r i*ρ^(ε/2)≤w i)
    (hCost:∀i∈S,cost i≤C*(r i)^(1+ε))
    (hMass:∑i∈S,w i≤1):
    ∑i∈S,cost i≤C*ρ^(ε/2):=by
  have hρp:0≤ρ^(ε/2):=Real.rpow_nonneg hρ.le _
  have hTerm (i:I)(hi:i∈S):cost i≤C*ρ^(ε/2)*w i:=by
    have h1:(r i)^(1+ε)≤r i*ρ^ε:=by
      rw [Real.rpow_add_of_nonneg (hr i hi).1 (by norm_num) hε.le,Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hr i hi).1 (hr i hi).2 hε.le) (hr i hi).1
    have hρeq : ρ^ε=ρ^(ε/2)*ρ^(ε/2):=by
      rw [←Real.rpow_add hρ]
      congr 1
      ring
    calc
      _≤C*(r i)^(1+ε):=hCost i hi
      _≤C*(r i*ρ^ε):=mul_le_mul_of_nonneg_left h1 hC
      _=(C*ρ^(ε/2))*(r i*ρ^(ε/2)):=by rw [hρeq];ring
      _≤_:=mul_le_mul_of_nonneg_left (hI i hi) (mul_nonneg hC hρp)
  calc
    _≤∑i∈S,C*ρ^(ε/2)*w i:=Finset.sum_le_sum hTerm
    _=C*ρ^(ε/2)*(∑i∈S,w i):=by rw [Finset.mul_sum]
    _≤C*ρ^(ε/2)*1:=mul_le_mul_of_nonneg_left hMass (mul_nonneg hC hρp)
    _=_:=mul_one _

/-- Actual scalar logarithmic lower bound if a positive local
gradient is at most ρ^{ε/2}; used in flux integration on Type II. -/
theorem jw_typeII_log_lower {ρ ε g:ℝ}
    (hρ:0<ρ)(hρ1:ρ<1)(hε:0<ε)(hg:0<g)(hBound:g≤ρ^(ε/2)):
    (ε/2)*Real.log (1/ρ)≤Real.log (1/g):=by
  have h:=Real.log_le_log hg hBound
  rw [Real.log_rpow hρ] at h
  rw [one_div,one_div,Real.log_inv,Real.log_inv]
  linarith

/-- Type II summed flux inequality, with no loss in the log-log
over log ratio. The lower bound for each actual flux contribution
is exactly the result of integrating the preceding logarithmic
pointwise inequality against positive inward normal flux. -/
theorem jw_typeII_mass_cost {I:Type*}(S:Finset I)(w flux:I→ℝ)
    {ρ ε D:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(hε:0<ε)
    (hF:∀i∈S,(ε/2)*Real.log (1/ρ)*w i≤flux i)
    (hTotal:∑i∈S,flux i≤D):
    ∑i∈S,w i≤2*D/(ε*Real.log (1/ρ)):=by
  have hLog:0<Real.log (1/ρ):=Real.log_pos ((lt_div_iff₀ hρ).mpr (by linarith))
  have hPos:0<ε*Real.log (1/ρ):=mul_pos hε hLog
  apply (le_div_iff₀ hPos).mpr
  have H:((ε/2)*Real.log (1/ρ))*(∑i∈S,w i)≤D:=by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hF).trans hTotal
  nlinarith

#print axioms jw_heavy_enlarged_power_cost
#print axioms jw_typeI_content_cost
#print axioms jw_typeII_log_lower
#print axioms jw_typeII_mass_cost
end Caloric.Actual
