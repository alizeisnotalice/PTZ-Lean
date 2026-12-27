import Caloric.ActualBrownianRaw
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! True Gaussian increment tail and an explicit summable grid of
Brownian bad events. Derived from mathlib's exact Gaussian MGF and
Kolmogorov projective law, not an assumed Brownian regularity bound. -/
noncomputable section
open scoped ENNReal NNReal BigOperators
namespace Caloric.Actual
open ProbabilityTheory MeasureTheory Set Filter Real Finset

section GaussianTail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω→ℝ} {v : ℝ≥0}

theorem gaussian_exp_integrable (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    Integrable (fun ω=>exp (t*X ω)) P := by
  rw [←mgf_pos_iff,mgf_gaussianReal hX]
  exact exp_pos _

/-- Two-sided Chernoff using an arbitrary strictly positive variance
upper bound w, so this includes degenerate zero variance. -/
theorem gaussian_abs_tail_exp (hX : HasLaw X (gaussianReal 0 v) P)
    {u w : ℝ} (hu : 0<u) (hw : 0<w) (hv : (v:ℝ)≤w) :
    P.real {ω | u≤|X ω|} ≤ 2*exp (-(u^2/(2*w))) := by
  let t := u/w
  have ht : 0<t := div_pos hu hw
  have he : -t*u+(v:ℝ)*t^2/2≤-(u^2/(2*w)) := by
    calc
      _ ≤ -t*u+w*t^2/2 := by gcongr
      _ = _ := by unfold t;field_simp [hw.ne'];ring
  have hupper : P.real {ω | u≤X ω}≤exp (-(u^2/(2*w))) := by
    have h := measure_ge_le_exp_mul_mgf (μ:=P) (X:=X) (t:=t) u ht.le
      (gaussian_exp_integrable hX t)
    rw [mgf_gaussianReal hX,zero_mul,zero_add,←exp_add] at h
    exact h.trans (exp_le_exp.mpr he)
  have hlower : P.real {ω | X ω≤-u}≤exp (-(u^2/(2*w))) := by
    have h := measure_le_le_exp_mul_mgf (μ:=P) (X:=X) (t:=-t) (-u)
      (neg_nonpos.mpr ht.le) (gaussian_exp_integrable hX (-t))
    rw [mgf_gaussianReal hX,zero_mul,zero_add,←exp_add] at h
    refine h.trans (exp_le_exp.mpr ?_)
    convert he using 1 <;> ring
  have hsub : {ω | u≤|X ω|}⊆{ω | X ω≤-u}∪{ω | u≤X ω} := by
    intro ω hω
    rcases le_or_gt 0 (X ω) with h|h
    · exact Or.inr (by simpa [abs_of_nonneg h] using hω)
    · change u≤|X ω| at hω
      rw [abs_of_neg h] at hω
      exact Or.inl (show X ω≤-u by linarith)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

/-- A polynomial bound strong enough for summability of all
adjacent-increment bad events on the explicit nested base-64 mesh. -/
theorem gaussian_abs_tail_power (hX : HasLaw X (gaussianReal 0 v) P)
    {u w : ℝ} (hu : 0<u) (hw : 0<w) (hv : (v:ℝ)≤w) :
    P.real {ω | u≤|X ω|}≤96*(w/u^2)^3 := by
  let A := u^2/(2*w)
  have hA : 0<A := by unfold A;positivity
  have he : A^3/6≤exp A := by
    have hh := Real.pow_div_factorial_le_exp A hA.le 3
    norm_num [Nat.factorial] at hh
    exact hh
  have hrec : exp (-A)≤6/A^3 := by
    rw [Real.exp_neg,←one_div]
    refine (one_div_le_one_div_of_le (by positivity : 0<A^3/6) he).trans_eq ?_
    field_simp [hA.ne']
  refine (gaussian_abs_tail_exp hX hu hw hv).trans ?_
  change 2*exp (-A)≤_
  calc
    _ ≤ 2*(6/A^3) := mul_le_mul_of_nonneg_left hrec (by norm_num)
    _ = _ := by unfold A;field_simp [hu.ne',hw.ne'];ring

end GaussianTail

/-- Base 64 nested deterministic grid, with increments required below
2^-k. This deliberate choice makes the union bound geometrically
summable without appealing to a missing Chentsov theorem. -/
def dyadMesh (k : ℕ) : ℝ≥0 := (1/64:ℝ≥0)^k
def dyadNode (k i : ℕ) : ℝ≥0 := (i:ℝ≥0)*dyadMesh k
def dyadThreshold (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem dyadMesh_pos (k : ℕ) : 0<dyadMesh k := by unfold dyadMesh; positivity
theorem dyadThreshold_pos (k : ℕ) : 0<dyadThreshold k := by unfold dyadThreshold; positivity

theorem dyadNode_succ (k i : ℕ) : dyadNode k (i+1)=dyadNode k i+dyadMesh k := by
  unfold dyadNode
  push_cast
  ring

theorem dyadNode_adjacent_nndist (k i : ℕ) :
    nndist (dyadNode k (i+1):ℝ) (dyadNode k i:ℝ)=dyadMesh k := by
  apply NNReal.eq
  rw [coe_nndist,Real.dist_eq,dyadNode_succ]
  push_cast
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]

theorem dyadNode_nested (k i : ℕ) :
    dyadNode (k+1) (64*i)=dyadNode k i := by
  unfold dyadNode dyadMesh
  push_cast
  rw [pow_succ]
  ring

def dyadBad (k i : ℕ) : Set RawBrownian :=
  {ω | dyadThreshold k≤|rawEval (dyadNode k (i+1)) ω-rawEval (dyadNode k i) ω|}

theorem dyadBad_measurable (k i : ℕ) : MeasurableSet (dyadBad k i) := by
  apply measurableSet_le measurable_const
  exact continuous_abs.measurable.comp ((rawEval_measurable _).sub (rawEval_measurable _))

theorem dyadBad_measureReal_le (k i : ℕ) :
    rawBrownianMeasure.real (dyadBad k i)≤96*(1/4096:ℝ)^k := by
  have hl := rawBrownian_increment_law (dyadNode k (i+1)) (dyadNode k i)
  have h : ((nndist (dyadNode k (i+1)) (dyadNode k i)):ℝ)≤(dyadMesh k:ℝ) := by
    change ((nndist (dyadNode k (i+1):ℝ) (dyadNode k i:ℝ)):ℝ)≤_
    rw [dyadNode_adjacent_nndist]
  have hh := gaussian_abs_tail_power hl (dyadThreshold_pos k)
    (show 0<(dyadMesh k:ℝ) by exact_mod_cast dyadMesh_pos k) h
  refine hh.trans_eq ?_
  unfold dyadMesh dyadThreshold
  push_cast
  have hquot : (1/64:ℝ)^k/((1/2:ℝ)^k)^2=(1/16:ℝ)^k := by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,←div_pow]
    norm_num
  rw [hquot,←pow_mul,Nat.mul_comm k 3,pow_mul]
  norm_num

def dyadLevelBad (N k : ℕ) : Set RawBrownian :=
  ⋃ i∈Finset.range (N*64^k),dyadBad k i

theorem dyadLevelBad_measurable (N k : ℕ) : MeasurableSet (dyadLevelBad N k) :=
  MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>dyadBad_measurable k i

theorem dyadLevelBad_mass (N k : ℕ) :
    rawBrownianMeasure (dyadLevelBad N k)≤
      (96*(N:ℝ≥0∞))*(1/64:ℝ≥0∞)^k := by
  have h : rawBrownianMeasure.real (dyadLevelBad N k)≤96*(N:ℝ)*(1/64:ℝ)^k := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (g:=fun _ : ℕ=>96*(1/4096:ℝ)^k)
      (fun i _=>dyadBad_measureReal_le k i)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    push_cast
    calc
      _ = 96*(N:ℝ)*((64:ℝ)^k*(1/4096:ℝ)^k) := by ring
      _ = _ := by rw [←mul_pow];norm_num
  have hh := ENNReal.ofReal_le_ofReal h
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [ENNReal.ofReal_mul (by positivity : 0≤96*(N:ℝ)),
    ENNReal.ofReal_mul (by norm_num : 0≤(96:ℝ)),
    ENNReal.ofReal_pow (by norm_num : 0≤(1/64:ℝ))] at hh
  simpa using hh

/-- Eventual all adjacent increments, simultaneously on each fixed
bounded time interval. -/
def dyadGood : Set RawBrownian :=
  {ω | ∀ N : ℕ,∀ᶠ k in atTop,ω∉dyadLevelBad N k}

theorem dyadGood_measurable : MeasurableSet dyadGood := by
  have he : dyadGood=⋂ N : ℕ,⋃ K : ℕ,⋂ k≥K,(dyadLevelBad N k)ᶜ := by
    ext ω
    simp only [dyadGood,mem_setOf_eq,eventually_atTop,mem_iInter,mem_iUnion,mem_compl_iff]
  rw [he]
  exact MeasurableSet.iInter (fun _=>MeasurableSet.iUnion (fun _=>MeasurableSet.iInter
    (fun _=>MeasurableSet.iInter (fun _=>(dyadLevelBad_measurable _ _).compl))))

theorem dyadGood_ae : ∀ᵐ ω ∂rawBrownianMeasure,ω∈dyadGood := by
  apply ae_all_iff.mpr
  intro N
  have hs : (∑' k : ℕ,rawBrownianMeasure (dyadLevelBad N k))≠∞ := by
    have hh := ENNReal.tsum_le_tsum (dyadLevelBad_mass N)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at hh
    have hi : (1-(1/64:ℝ≥0∞))≠0 := by
      rw [ne_eq,tsub_eq_zero_iff_le]
      norm_num
    have hfin : (96*(N:ℝ≥0∞))*(1-(1/64:ℝ≥0∞))⁻¹≠∞ :=
      ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr hi)
    exact ne_top_of_le_ne_top hfin hh
  filter_upwards [ae_finite_setOfPred_mem hs] with ω hw
  have h := hw.eventually_cofinite_notMem
  simpa [Nat.cofinite_eq_atTop] using h

end Caloric.Actual
