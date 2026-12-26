import R324.ActualAnnularTailJumpAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularJumpAtomA (K:Circle→ℂ)(m:ℕ):ℝ:=
  2*angularAtomMass K (angularDyadicBand K m)+16*((2:ℝ)⁻¹)^m
lemma angularJumpAtomA_pos (K:Circle→ℂ)(m:ℕ):0<angularJumpAtomA K m:=by
  unfold angularJumpAtomA
  have h:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  positivity
lemma angularJumpAtomA_ofReal (K:Circle→ℂ)(m:ℕ):
    ENNReal.ofReal (angularJumpAtomA K m)=2*angularDyadicCost K m+16*((2:ℝ≥0∞)⁻¹)^m:=by
  unfold angularJumpAtomA angularDyadicCost
  have hh:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

lemma angularJumpAtom_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ):
    annularL1 (angularAtom K (angularDyadicBand K m))≤ENNReal.ofReal (angularJumpAtomA K m) ∧
    annularL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+4)*ENNReal.ofReal (angularJumpAtomA K m):=by
  rw [angularJumpAtomA_ofReal]
  constructor
  · exact (dyadicBand_annularL1 hK hmK m).trans le_self_add
  · by_cases h:angularDyadicActive K m
    · refine (active_angular_annular_ratio hmK hK m h).trans (mul_le_mul_left' ?_ _)
      exact (le_mul_of_one_le_left' (by norm_num:1≤(2:ℝ≥0∞))).trans le_self_add
    · refine (rare_angular_annular_budget hmK hK m h).trans ?_
      exact le_trans le_add_self (le_mul_of_one_le_left' (one_le_pow₀ (show 1≤(2:ℝ≥0∞) by norm_num)))
lemma angularJumpLow_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularL1 (angularAtom K (angularLowBand K))≤ENNReal.ofReal 8 ∧
    annularL2 (angularAtom K (angularLowBand K))≤(2:ℝ≥0∞)^0*ENNReal.ofReal 8:=by
  let E:=angularLowBand K
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  constructor
  · refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    exact ((mul_le_mul_left' (ha.trans hμ) 2).trans_eq (mul_one _)).trans (by norm_num)
  · rw [pow_zero,one_mul,ENNReal.ofReal_ofNat]
    refine (angularAtom_annularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    rw [ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_left' (by simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))) 8).trans_eq (mul_one _)

lemma angular_cost_real_modular_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℕ):
    ∑m∈S,(m+1:ℝ)*angularAtomMass K (angularDyadicBand K m)≤
      (1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal:=by
  have h:=angularDyadic_modular_sum hmK hK S
  have h1:(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin.ne
  have hh:=ENNReal.toReal_mono h1 h
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have hfin':∀m∈S,(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m)≠⊤:=fun m _=>ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum hfin',
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,angularDyadicCost,
    ENNReal.toReal_ofReal (angularAtom_mass_nonneg K _),Nat.cast_add,Nat.cast_one] at hh
  exact hh

lemma weighted_half_geometric_sum (n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m=4-2*(n+2:ℝ)*((2:ℝ)⁻¹)^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,pow_succ]
    push_cast
    ring

lemma angularJumpAtom_weighted_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*angularJumpAtomA K m≤
      2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64:=by
  unfold angularJumpAtomA
  simp_rw [mul_add,show ∀(a b:ℝ),a*(2*b)=2*(a*b) by intro a b;ring,
    show ∀(a b:ℝ),a*(16*b)=16*(a*b) by intro a b;ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have h1:=angular_cost_real_modular_sum hmK hK hFin (Finset.range n)
  have h2:(∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m)≤4:=by
    rw [weighted_half_geometric_sum]
    exact sub_le_self _ (by positivity)
  nlinarith only [h1,h2]
end
end R324
