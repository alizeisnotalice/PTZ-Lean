import AcuteSets.ActualSlices
import AcuteSets.RatAnalytic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace AcuteSets
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

/-- A real open violation of a continuous lower bound has positive
Lebesgue measure, hence an a.e. bound extends to every center. -/
theorem continuous_ge_of_ae {F : ℝ→ℝ} (hF : Continuous F) {a : ℝ}
    (h : ∀ᵐ x ∂volume, a≤F x) : ∀ x, a≤F x := by
  have hc : IsClosed {x | a≤F x} := isClosed_le continuous_const hF
  have hae : {x | a≤F x}=ᵐ[(volume : Measure ℝ)] univ := by
    filter_upwards [h] with x hx
    apply propext
    change (a≤F x)↔True
    exact iff_true_intro hx
  have he := (hc.ae_eq_univ_iff_eq (μ:=(volume:Measure ℝ))).mp hae
  intro x
  have hx : x∈{x | a≤F x} := by rw [he]; exact mem_univ _
  exact hx

/-- Exact finite tangent-envelope transfer. The two hypotheses are
separate geometric/analytic lemmas still to be derived from actual slices:
(a.e. true translated slice packing, and the scalar density tangent
minorant). No finite-discrete substitution is made for the real c variable. -/
theorem spread_tangent_transfer {ι : Type*} (H : Finset ι) (p : ι→ℝ)
    {g : ℝ→ℝ} {G α z k : ℝ} (hG : 0<G) (hk : 0≤k)
    (hpack : ∀ᵐ v ∂(volume : Measure ℝ), k*(∑ i∈H,g (v-p i))≤G/2)
    (htan : ∀ x : ℝ, G*Real.exp (-z)*(1+z-α*|x|)≤g x) :
    ∀ c : ℝ, α*k*(∑ i∈H,|p i-c|) ≥ (1+z)*(k*H.card)-Real.exp z/2 := by
  have hE : 0<G*Real.exp (-z) := mul_pos hG (Real.exp_pos _)
  have hsurv : ∀ᵐ v ∂volume,
      (1+z)*(k*H.card)-Real.exp z/2 ≤ α*k*(∑ i∈H,|p i-v|) := by
    filter_upwards [hpack] with v hv
    have hs : ∑ i∈H, G*Real.exp (-z)*(1+z-α*|v-p i|) ≤ ∑ i∈H,g (v-p i) :=
      Finset.sum_le_sum fun i _=>htan (v-p i)
    rw [←Finset.mul_sum] at hs
    have hm := (mul_le_mul_of_nonneg_left hs hk).trans hv
    have hre : Real.exp (-z)*Real.exp z=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have hfac : G*Real.exp (-z)*(Real.exp z/2)=G/2 := by
      calc
        _ = G*(Real.exp (-z)*Real.exp z)/2 := by ring
        _ = _ := by rw [hre,mul_one]
    have ht : G*Real.exp (-z)*(k*(∑ i∈H,(1+z-α*|v-p i|))) ≤
        G*Real.exp (-z)*(Real.exp z/2) := by
      rw [hfac]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hm
    have hh := le_of_mul_le_mul_left ht hE
    have hsum : (∑ i∈H,(1+z-α*|v-p i|))=(H.card:ℝ)*(1+z)-α*(∑ i∈H,|p i-v|) := by
      simp_rw [abs_sub_comm v]
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rw [hsum] at hh
    nlinarith
  have hcont : Continuous (fun v : ℝ => α*k*(∑ i∈H, |p i-v|)) := by
    apply continuous_const.mul
    exact continuous_finset_sum _ fun i _=>(continuous_const.sub continuous_id).abs
  exact continuous_ge_of_ae hcont hsurv

/-- The three displayed constants L(f) in the actual paper follow
from the three tangent tests and the exact analytic exp bounds. -/
theorem spread_three_tangents {f x : ℝ}
    (h0 : f-1/2≤x) (h1 : (1+1/5)*f-Real.exp (1/5)/2≤x)
    (h2 : (1+2/5)*f-Real.exp (2/5)/2≤x) :
    max (max (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500)≤x := by
  apply max_le (max_le h0 ?_) ?_
  · linarith [Certificate.exp_one_fifth]
  · linarith [Certificate.exp_two_fifths]

end AcuteSets
