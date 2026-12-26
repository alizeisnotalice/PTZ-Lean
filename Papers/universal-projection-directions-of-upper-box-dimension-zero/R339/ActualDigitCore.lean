import Mathlib
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev Word (D:ℕ):=Fin D→Bool
abbrev Paths (D:ℕ):=ℕ→Word D
abbrev Param (D:ℕ):=Fin D→ℝ

def wordMeasure (D:ℕ):Measure (Word D):=(PMF.uniformOfFintype (Word D)).toMeasure
instance wordMeasure_probability (D:ℕ):IsProbabilityMeasure (wordMeasure D):=PMF.toMeasure.isProbabilityMeasure _
def pathMeasure(D:ℕ):Measure (Paths D):=Measure.infinitePi fun _=>wordMeasure D
instance pathMeasure_probability(D:ℕ):IsProbabilityMeasure (pathMeasure D):=by unfold pathMeasure;infer_instance

def prefixCylinder {D:ℕ}(a:ℕ)(ω:Paths D):Set (Paths D):={ξ|∀j<a,ξ j=ω j}
lemma prefixCylinder_pi {D:ℕ}(a:ℕ)(ω:Paths D):
    prefixCylinder a ω=Set.pi (Finset.range a:Finset ℕ) (fun j=>{ω j}) :=by
  ext ξ
  simp [prefixCylinder,Set.mem_pi,Finset.mem_range]
lemma prefixCylinder_measurable {D:ℕ}(a:ℕ)(ω:Paths D):MeasurableSet (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact MeasurableSet.pi (Finset.range a).finite_toSet.countable (fun _ _=>measurableSet_singleton _)
lemma prefixCylinder_open {D:ℕ}(a:ℕ)(ω:Paths D):IsOpen (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact isOpen_set_pi (Finset.range a).finite_toSet fun _ _=>isOpen_discrete _
lemma wordMeasure_singleton {D:ℕ}(u:Word D):wordMeasure D {u}=(2:ℝ≥0∞)^(-((D:ℝ))):=by
  unfold wordMeasure
  haveI:Fintype ({u}:Set (Word D)):=Set.Finite.fintype (Set.finite_singleton u)
  rw [PMF.toMeasure_uniformOfFintype_apply (s:=({u}:Set (Word D))) (measurableSet_singleton u)]
  simp [Fintype.card_fun,Fintype.card_fin,ENNReal.rpow_neg,ENNReal.rpow_natCast]
lemma prefixCylinder_mass {D:ℕ}(a:ℕ)(ω:Paths D):
    pathMeasure D (prefixCylinder a ω)=(((2:ℝ≥0∞)^D)⁻¹)^a:=by
  rw [prefixCylinder_pi,pathMeasure]
  rw [Measure.infinitePi_pi (fun _:ℕ=>wordMeasure D) (s:=Finset.range a) (t:=fun j=>{ω j}) (fun _ _=>measurableSet_singleton _)]
  simp_rw [wordMeasure_singleton,ENNReal.rpow_neg,ENNReal.rpow_natCast,Finset.prod_const,Finset.card_range]

/-- Digits strictly interior to the base-b digit interval. Using 1 and
b−2 rather than endpoints 0 and b−1 keeps all support points away
from every dyadic boundary, while preserving the corner separation
(with the harmless b−3 coefficient). -/
def digitNat (b:ℕ)(v:Bool):ℕ:=if v then b-2 else 1
lemma digitNat_pos {b:ℕ}(hb:4≤b)(v:Bool):0<digitNat b v:=by cases v <;> simp [digitNat] <;> omega
lemma digitNat_le {b:ℕ}(hb:4≤b)(v:Bool):digitNat b v≤b-2:=by cases v <;> simp [digitNat] <;> omega
def baseInv (b:ℕ):ℝ:=(b:ℝ)⁻¹
lemma baseInv_pos {b:ℕ}(hb:4≤b):0<baseInv b:=by unfold baseInv;positivity
lemma baseInv_lt_one {b:ℕ}(hb:4≤b):baseInv b<1:=by unfold baseInv;apply inv_lt_one_of_one_lt₀;exact_mod_cast (show 1<b by omega)
lemma baseInv_ne_zero {b:ℕ}(hb:4≤b):baseInv b≠0:=(baseInv_pos hb).ne'
lemma digitNat_cast_le {b:ℕ}(hb:4≤b)(v:Bool):(digitNat b v:ℝ)≤(b:ℝ)-2:=by
  have he:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by exact Nat.cast_sub (show 2≤b by omega)
  rw [←he]
  exact_mod_cast digitNat_le hb v

def digitTerm {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):ℝ:=
  (digitNat b (ω a i):ℝ)*(baseInv b)^(n a)
def digitPoint {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D):Param D:=fun i=>∑'a:ℕ,digitTerm b n ω i a
lemma digitTerm_pos {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):0<digitTerm b n ω i a:=
  mul_pos (by exact_mod_cast digitNat_pos hb (ω a i)) (pow_pos (baseInv_pos hb) _)
lemma digitTerm_summable {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D):
    Summable (digitTerm b n ω i):=by
  apply Summable.of_nonneg_of_le (fun a=>(digitTerm_pos hb n ω i a).le) _
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-2))
  intro a
  unfold digitTerm
  exact mul_le_mul (digitNat_cast_le hb (ω a i))
    (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (hn.id_le a))
    (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])

lemma digitTerm_continuous {D b:ℕ}(n:ℕ→ℕ)(i:Fin D)(a:ℕ):
    Continuous (fun ω:Paths D=>digitTerm b n ω i a):=by
  unfold digitTerm
  have H:Continuous (fun v:Bool=>(digitNat b v:ℝ)):=continuous_of_discreteTopology
  exact (H.comp ((continuous_apply i).comp (continuous_apply a))).mul continuous_const
lemma digitPoint_continuous {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    Continuous (digitPoint (D:=D) b n):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'a:ℕ,digitTerm b n ω i a)
  apply continuous_tsum (fun a=>digitTerm_continuous n i a)
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-2))
  intro a ω
  rw [Real.norm_eq_abs,abs_of_pos (digitTerm_pos hb n ω i a)]
  unfold digitTerm
  exact mul_le_mul (digitNat_cast_le hb (ω a i))
    (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (hn.id_le a))
    (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])

def digitLaw {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Measure (Param D):=(pathMeasure D).map (digitPoint b n)
def digitSupport {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Set (Param D):=Set.range (digitPoint (D:=D) b n)
lemma digitLaw_probability {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsProbabilityMeasure (digitLaw (D:=D) b n):=isProbabilityMeasure_map (digitPoint_continuous hb n hn).measurable.aemeasurable
lemma digitSupport_compact {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsCompact (digitSupport (D:=D) b n):=isCompact_range (digitPoint_continuous hb n hn)
lemma digitSupport_full {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    digitLaw (D:=D) b n (digitSupport b n)=1:=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable (digitSupport_compact hb n hn).measurableSet]
  simp [digitSupport]

lemma strictMono_add_gap {n:ℕ→ℕ}(hn:StrictMono n)(a j:ℕ):n a+j≤n (a+j):=by
  induction j with
  | zero=>simp
  | succ j ih=>have H:=hn (Nat.lt_succ_self (a+j));simp only [Nat.add_succ];omega

def digitTail {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑'j:ℕ,digitTerm b n ω i (A+j)
def digitPrefix {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑j∈Finset.range A,digitTerm b n ω i j
lemma digitPoint_split {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitPoint b n ω i=digitPrefix b n ω i A+digitTail b n ω i A:=by
  simpa [digitPoint,digitPrefix,digitTail,Nat.add_comm] using ((digitTerm_summable hb n hn ω i).sum_add_tsum_nat_add A).symm
lemma digitTail_pos {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    0<digitTail b n ω i A:=by
  unfold digitTail
  have hs:Summable (fun j=>digitTerm b n ω i (A+j)):=(digitTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  exact (digitTerm_pos hb n ω i (A+0)).trans_le (hs.le_tsum 0 (fun j _=>(digitTerm_pos hb n ω i (A+j)).le))
lemma digitTail_upper {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitTail b n ω i A≤((b:ℝ)-2)*(baseInv b)^(n A)*(1-baseInv b)⁻¹:=by
  unfold digitTail
  have hS:Summable (fun j=>digitTerm b n ω i (A+j)):=(digitTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  have hU:Summable (fun j:ℕ=>((b:ℝ)-2)*(baseInv b)^(n A)*(baseInv b)^j):=
    (summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left _
  have H:=hS.tsum_le_tsum (fun j=>by
    unfold digitTerm
    rw [mul_assoc,←pow_add]
    exact mul_le_mul (digitNat_cast_le hb (ω (A+j) i))
      (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (strictMono_add_gap hn A j))
      (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])) hU
  rwa [tsum_mul_left,tsum_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)] at H

lemma digitTail_lt_depth {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)
    {A N:ℕ}(hN:N<n A):
    digitTail b n ω i A<(baseInv b)^N:=by
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hB:0≤(b:ℝ)-2:=by linarith
  have H:=digitTail_upper hb n hn ω i A
  have hQ:=pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (show N+1≤n A by omega)
  refine H.trans_lt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hB) (inv_nonneg.mpr (by linarith [baseInv_lt_one hb]))).trans_lt ?_)
  rw [pow_succ]
  have he:((b:ℝ)-2)*((baseInv b)^N*baseInv b)*(1-baseInv b)⁻¹=(baseInv b)^N*(((b:ℝ)-2)*baseInv b*(1-baseInv b)⁻¹):=by ring
  rw [he]
  conv_rhs=>rw [←mul_one ((baseInv b)^N)]
  apply mul_lt_mul_of_pos_left _ (pow_pos (baseInv_pos hb) _)
  rw [←div_eq_mul_inv]
  apply (div_lt_iff₀ (by linarith [baseInv_lt_one hb]:0<1-baseInv b)).mpr
  unfold baseInv
  rw [←div_eq_mul_inv,show 1-(b:ℝ)⁻¹=((b:ℝ)-1)/(b:ℝ) by field_simp [show (b:ℝ)≠0 by positivity]]
  simpa only [one_mul] using div_lt_div_of_pos_right (show (b:ℝ)-2<(b:ℝ)-1 by linarith) (show 0<(b:ℝ) by linarith)

end
end R339.Actual
