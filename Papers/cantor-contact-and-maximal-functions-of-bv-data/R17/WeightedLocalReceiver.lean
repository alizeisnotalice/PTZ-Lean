import R17.TotalErrorCharge
import R17.GridNeighborhood
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace R17
open MeasureTheory Set Finset
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {E:Type*} [MeasurableSpace E] (μ:Measure E)

/-- A single honest receiver can charge the unweighted cancellation
budget at the capped weight, but charge each neighboring mass at its
own local supremum. The infimum is just a common bound on the receiver,
not an additional selection hypothesis. -/
theorem weightedLocalReceiver {I:Type*} {S:Finset I} {Q:Set E} (hQ:MeasurableSet Q)
    {U w:E→ℝ≥0∞} {C D B:ℝ≥0∞} (hB:B ≠ ⊤)
    (a ψ:I→ℝ≥0∞)
    (hcost:(∫⁻x in Q,U x ∂μ) ≤ C*(D+∑q∈S,a q))
    (hw:∀ᵐx∂μ.restrict Q,w x ≤ B ∧ ∀q∈S,w x ≤ ψ q):
    (∫⁻x in Q,w x*U x ∂μ) ≤ C*(B*D+∑q∈S,ψ q*a q):=by
  let T:=min B (sInf (ψ '' (S:Set I)))
  have hTB:T ≤ B:=min_le_left _ _
  have hT:T ≠ ⊤:=ne_top_of_le_ne_top hB hTB
  have hTq:∀q∈S,T ≤ ψ q:=fun q hq=>(min_le_right _ _).trans (sInf_le ⟨q,hq,rfl⟩)
  have HW:∀ᵐx∂μ.restrict Q,w x ≤ T:=hw.mono (fun x hx=>le_min hx.1
    (le_sInf (by rintro _ ⟨q,hq,rfl⟩;exact hx.2 q hq)))
  calc
    _ ≤ ∫⁻x in Q,T*U x ∂μ:=lintegral_mono_ae (HW.mono (fun x hx=>mul_le_mul_right' hx _))
    _=T*(∫⁻x in Q,U x ∂μ):=lintegral_const_mul' T U hT
    _ ≤ T*(C*(D+∑q∈S,a q)):=mul_le_mul_left' hcost _
    _=C*(T*D+∑q∈S,T*a q):=by rw [←mul_sum,←mul_add];ac_rfl
    _ ≤ _:=mul_le_mul_left' (add_le_add (mul_le_mul_right' hTB _)
      (sum_le_sum fun q hq=>mul_le_mul_right' (hTq q hq) _)) _

/-- Exact finite measurable cover integration with no disjointness
assumption. The integrand need only vanish off the actual cover a.e. -/
theorem lintegral_finiteCover {I:Type*} (S:Finset I) (Q:I→Set E)
    (hQ:∀i∈S,MeasurableSet (Q i)) {f:E→ℝ≥0∞} (hf:Measurable f)
    (hcov:∀ᵐx∂μ,f x ≠ 0→∃i∈S,x∈Q i):
    (∫⁻x,f x ∂μ) ≤ ∑i∈S,∫⁻x in Q i,f x ∂μ:=by
  have H:∀ᵐx∂μ,f x ≤ ∑i∈S,(Q i).indicator f x:=hcov.mono (fun x hx=>by
    by_cases h:f x=0
    · simp [h]
    · obtain ⟨i,hi,hx'⟩:=hx h
      exact (le_of_eq (indicator_of_mem hx' f).symm).trans (single_le_sum (f:=fun j=>(Q j).indicator f x) (fun _ _=>zero_le _) hi))
  refine (lintegral_mono_ae H).trans_eq ?_
  rw [lintegral_finset_sum _ (fun i hi=>hf.indicator (hQ i hi))]
  apply sum_congr rfl
  intro i hi
  exact lintegral_indicator (hQ i hi) f

variable {d M:ℕ}

/-- Every source neighbor charge is counted at most the exact finite
integer-grid overlap, independently of the padded box size. -/
theorem gridNeighborhood_mass_sum (L:ℕ) (a:LatticeIndex d M→ℝ≥0∞):
    (∑p:LatticeIndex d M,∑q∈gridNeighborhood L p,a q) ≤ ((2*L+1)^d:ℕ)*(∑q,a q):=by
  have he0:∀p:LatticeIndex d M,(∑q∈gridNeighborhood L p,a q)=
      ∑q:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0:=by
    intro p
    rw [←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he0]
  rw [sum_comm]
  have H:∀q:LatticeIndex d M,(∑p:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0)=
      (gridNeighborhood L q).card*a q:=by
    intro q
    have he:∀p:LatticeIndex d M,(if q∈gridNeighborhood L p then a q else 0)=
        if p∈gridNeighborhood L q then a q else 0:=by
      intro p
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
  simp_rw [H]
  refine (sum_le_sum fun q _=>mul_le_mul_right' (show ((gridNeighborhood L q).card:ℝ≥0∞) ≤ ((2*L+1)^d:ℕ) by exact_mod_cast gridNeighborhood_card L q) _).trans_eq ?_
  rw [mul_sum]

end
end R17
