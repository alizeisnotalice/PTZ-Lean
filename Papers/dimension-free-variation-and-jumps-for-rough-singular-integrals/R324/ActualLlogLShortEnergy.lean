import R324.ActualFrequencyEnergyCutoff
import R324.ActualLlogLFiniteAnnuliL2
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def shortModularBudget (K:Circle→ℂ):ℝ≥0∞:=
  shortAtomConstant*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)
def shortUnitBudget:ℝ≥0∞:=shortAtomConstant*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹))
lemma shortUnitBudget_finite:shortUnitBudget≠⊤:=
  ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)

theorem actual_lowBand_frequencyEnergyNorm_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularLowBand K)) ξ≤shortAtomConstant:=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_left' (ha.trans hμ) 2).trans_eq (mul_one _)
  have hL2:circularEnergyL1 Q≤16:=by
    unfold circularEnergyL1
    exact (mul_le_mul_left' (pow_le_pow_left' hL 2) 4).trans_eq (by norm_num)
  have hA:circularEnergyL2 Q≤16:=by
    refine (angularAtom_circularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    simp only [one_pow,ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_left' hμ _).trans_eq (mul_one _)
  refine (frequencyEnergyNorm_bound hmq hq hz S ξ).trans ?_
  apply ennsqrt_le_of_le_sq
  have hC:1≤shortAtomConstant:= (by norm_num:(1:ℝ≥0∞)≤2000).trans le_self_add
  calc
    _≤2*16+16*shortGeom:=add_le_add (mul_le_mul_left' hL2 _) (mul_le_mul_right' hA _)
    _≤shortAtomConstant:=by unfold shortAtomConstant;exact add_le_add (by norm_num) (mul_le_mul_right' (by norm_num) _)
    _≤shortAtomConstant^2:=by rw [pow_two];exact le_mul_of_one_le_right' hC

theorem frequencyEnergyNorm_cutoff_triangle {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ≤frequencyEnergyNorm S (angularAtom K (angularLowBand K)) ξ+
      ∑m∈Finset.range N,frequencyEnergyNorm S (angularAtom K (angularDyadicBand K m)) ξ:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N),Finset.sum_range_succ]
    exact (frequencyEnergyNorm_add (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_measurable hmK (angularDyadicBand_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK N)) S ξ).trans
      ((add_le_add_right ih _).trans_eq (by ring))

theorem frequencyEnergyNorm_cutoff_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ≤shortModularBudget K:=by
  refine (frequencyEnergyNorm_cutoff_triangle hmK hK N S ξ).trans ?_
  have hL:=actual_lowBand_frequencyEnergyNorm_budget hmK hK S ξ
  have hh:=Finset.sum_le_sum (s:=Finset.range N) (fun m _=>actual_dyadicBand_frequencyEnergyNorm_budget hmK hK m S ξ)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  have hG:∑m∈Finset.range N,((2:ℝ≥0∞)⁻¹)^m≤2:=by
    refine (ENNReal.sum_le_tsum (Finset.range N)).trans_eq ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  have hM:=angularDyadic_modular_sum hmK hK (Finset.range N)
  exact (add_le_add hL (hh.trans (mul_le_mul_left' (add_le_add hM hG) _))).trans_eq (by unfold shortModularBudget;ring)

theorem actual_frequencyEnergyNorm_LlogL_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S K ξ≤shortModularBudget K:=
  le_of_tendsto (frequencyEnergyNorm_cutoff_tendsto hmK hK hZero S ξ)
    (Eventually.of_forall fun N=>frequencyEnergyNorm_cutoff_budget hmK hK N S ξ)

/-- Actual LlogL (all measurable angular kernels) short radial
square-function estimate on arbitrary finite dyadic scales, at normalized
Luxemburg modular. The long variational theorem remains separate. -/
theorem actual_LlogL_unit_short_energy {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_circular_spatial_energy_receiver hmK hK S f (shortUnitBudget^2)
  intro ξ
  have h:=actual_frequencyEnergyNorm_LlogL_budget hmK hK hZero S ξ
  have hB:shortModularBudget K≤shortUnitBudget:=by
    unfold shortModularBudget shortUnitBudget
    apply mul_le_mul_left'
    exact add_le_add_left (mul_le_of_le_one_right' hMod) _
  have hh:=ENNReal.rpow_le_rpow (h.trans hB) (by norm_num:0≤(2:ℝ))
  unfold frequencyEnergyNorm at hh
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hh
  simp_rw [frequencyCircularEnergy_eq K hmK] at hh
  simpa only [show shortUnitBudget^(2:ℝ)=shortUnitBudget^(2:ℕ) from ENNReal.rpow_natCast shortUnitBudget 2] using hh
end
end R324
