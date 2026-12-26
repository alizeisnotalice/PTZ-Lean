import R339.ActualRetained
import R339.CSWZLiteralGeometry
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

/-- The literal endpoint digits in the public v2, rather than the
interior-digit alternative used for the existence theorem. -/
def endpointDigitNat (b:ℕ)(v:Bool):ℕ:=if v then b-1 else 0

def endpointTerm {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):ℝ:=
  (endpointDigitNat b (ω a i):ℝ)*(baseInv b)^(n a)

def endpointPoint {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D):Param D:=fun i=>∑'a:ℕ,endpointTerm b n ω i a

lemma endpointDigit_cast_le {b:ℕ}(hb:4≤b)(v:Bool):(endpointDigitNat b v:ℝ)≤(b:ℝ)-1:=by
  cases v <;> simp [endpointDigitNat,Nat.cast_sub (show 1≤b by omega)] <;>
    exact_mod_cast (show 1≤b by omega)

lemma endpointTerm_nonneg {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):
    0≤endpointTerm b n ω i a:=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (baseInv_pos hb).le _)

lemma endpointTerm_summable {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D):
    Summable (endpointTerm b n ω i):=by
  apply Summable.of_nonneg_of_le (fun a=>endpointTerm_nonneg hb n ω i a) _
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-1))
  intro a
  unfold endpointTerm
  exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
    (baseInv_lt_one hb).le (hn.id_le a)) (pow_nonneg (baseInv_pos hb).le _) (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))

lemma endpointTerm_continuous {D b:ℕ}(n:ℕ→ℕ)(i:Fin D)(a:ℕ):
    Continuous (fun ω:Paths D=>endpointTerm b n ω i a):=by
  unfold endpointTerm
  have H:Continuous (fun v:Bool=>(endpointDigitNat b v:ℝ)):=continuous_of_discreteTopology
  exact (H.comp ((continuous_apply i).comp (continuous_apply a))).mul continuous_const

lemma endpointPoint_continuous {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):Continuous (endpointPoint (D:=D) b n):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'a:ℕ,endpointTerm b n ω i a)
  apply continuous_tsum (fun a=>endpointTerm_continuous n i a)
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-1))
  intro a ω
  rw [Real.norm_eq_abs,abs_of_nonneg (endpointTerm_nonneg hb n ω i a)]
  unfold endpointTerm
  exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
    (baseInv_lt_one hb).le (hn.id_le a)) (pow_nonneg (baseInv_pos hb).le _) (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))

def endpointLaw {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Measure (Param D):=(pathMeasure D).map (endpointPoint b n)
def endpointSupport {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Set (Param D):=Set.range (endpointPoint (D:=D) b n)

lemma endpointLaw_probability {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsProbabilityMeasure (endpointLaw (D:=D) b n):=
  isProbabilityMeasure_map (endpointPoint_continuous hb n hn).measurable.aemeasurable

lemma endpointSupport_compact {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsCompact (endpointSupport (D:=D) b n):=isCompact_range (endpointPoint_continuous hb n hn)

def endpointTail {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑'j:ℕ,endpointTerm b n ω i (A+j)
def endpointPrefix {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑j∈Finset.range A,endpointTerm b n ω i j

lemma endpointPoint_split {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    endpointPoint b n ω i=endpointPrefix b n ω i A+endpointTail b n ω i A:=by
  simpa [endpointPoint,endpointPrefix,endpointTail,Nat.add_comm] using ((endpointTerm_summable hb n hn ω i).sum_add_tsum_nat_add A).symm

lemma endpointTail_nonneg {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):
    0≤endpointTail b n ω i A:=tsum_nonneg (fun j=>endpointTerm_nonneg hb n ω i _)

lemma endpointTail_upper {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    endpointTail b n ω i A≤((b:ℝ)-1)*(baseInv b)^(n A)*(1-baseInv b)⁻¹:=by
  unfold endpointTail
  have hS:Summable (fun j=>endpointTerm b n ω i (A+j)):=(endpointTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  have hU:Summable (fun j:ℕ=>((b:ℝ)-1)*(baseInv b)^(n A)*(baseInv b)^j):=
    (summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left _
  have H:=hS.tsum_le_tsum (fun j=>by
    unfold endpointTerm
    rw [mul_assoc,←pow_add]
    exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
      (baseInv_lt_one hb).le (strictMono_add_gap hn A j)) (pow_nonneg (baseInv_pos hb).le _)
      (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))) hU
  rwa [tsum_mul_left,tsum_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)] at H

/-- At endpoint digits the tail may equal the full side length.
Retain the non-strict inequality; the later half-radius margin makes
the ball containment strict even on boundary paths. -/
lemma endpointTail_le_depth {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)
    {A N:ℕ}(hN:N<n A):endpointTail b n ω i A≤(baseInv b)^N:=by
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hB:0≤(b:ℝ)-1:=by linarith
  have H:=endpointTail_upper hb n hn ω i A
  have hQ:=pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (show N+1≤n A by omega)
  refine H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hB) (inv_nonneg.mpr (by linarith [baseInv_lt_one hb]))).trans_eq ?_)
  rw [pow_succ]
  unfold baseInv
  field_simp [show (b:ℝ)≠0 by positivity,show (b:ℝ)-1≠0 by linarith]
  <;> ring

lemma endpointPrefix_eq_of_prefix {D b:ℕ}(n:ℕ→ℕ)(ω ξ:Paths D)(i:Fin D)(a:ℕ)
    (hξ:ξ∈prefixCylinder a ω):endpointPrefix b n ξ i a=endpointPrefix b n ω i a:=by
  unfold endpointPrefix
  apply Finset.sum_congr rfl
  intro j hj
  unfold endpointTerm
  rw [hξ j (Finset.mem_range.mp hj)]

lemma endpoint_coord_diff_le {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {a h:ℕ}(hh:h<n a)(hξ:ξ∈prefixCylinder a ω)(i:Fin D):
    |endpointPoint b n ξ i-endpointPoint b n ω i|≤(baseInv b)^h:=by
  rw [endpointPoint_split hb n hn ξ i a,endpointPoint_split hb n hn ω i a,endpointPrefix_eq_of_prefix n ω ξ i a hξ]
  apply abs_le.mpr
  constructor <;> linarith only [endpointTail_nonneg hb n ξ i a,endpointTail_nonneg hb n ω i a,
    endpointTail_le_depth hb n hn ξ i hh,endpointTail_le_depth hb n hn ω i hh]

end
end R339.Actual
