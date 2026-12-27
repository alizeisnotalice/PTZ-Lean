import Caloric.ActualJWContourBranchBudgets
/-! Exact physical disk mass partition of the actual probability law
and aggregate positive entropy scalar bound. These are finite
measure identities, with no independence or disjointness premise
beyond the real stopped-cell geometry. Source-only. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem contourMass_sum (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    ∑P∈C.active,(C.contourLaw b (C.contourDisk b P)).toReal=1:=by
  letI:IsProbabilityMeasure (C.contourLaw b):=(C.contourLaw_equilibrium b hNe hBound).1
  have hDisj:(↑C.active:Set (JWGridSquare N)).PairwiseDisjoint (C.contourDisk b):=by
    intro P hP Q hQ hne
    exact C.contourDisks_disjoint b hP hQ hne
  rw [←ENNReal.toReal_sum (fun P hP=>measure_ne_top (C.contourLaw b) _),
    ←measure_biUnion_finset hDisj (fun Q _=>measurableSet_closedBall),
    ←C.contourCarrier_eq b,C.contourCarrier_probability_mass b hNe hBound] <;> simp

theorem contourMass_sum_subtype (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    ∑i:↥C.active,(C.contourLaw b (C.contourDisk b i.val)).toReal=1:=by
  change ∑i∈C.active.attach,(C.contourLaw b (C.contourDisk b i.val)).toReal=1
  exact (Finset.sum_attach C.active (fun P=>(C.contourLaw b (C.contourDisk b P)).toReal)).trans
    (C.contourMass_sum b hNe hBound)

theorem contourMass_le_one (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    (P:JWGridSquare N):(C.contourLaw b (C.contourDisk b P)).toReal≤1:=by
  letI:IsProbabilityMeasure (C.contourLaw b):=(C.contourLaw_equilibrium b hNe hBound).1
  have h:C.contourLaw b (C.contourDisk b P)≤1:=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  simpa using ENNReal.toReal_mono (by norm_num:(1:ℝ≥0∞)≠∞) h

theorem contourPositive_entropy_sum_bound (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    (hN:0<N){M:ℝ}(hM:1≤M)(B E:↥C.active→ℝ)
    (hB:∀i,0<B i)
    (hGlobal:∀i,B i≤jwAllGradientFactor*M*((N+2:ℕ):ℝ))
    (hEntropy:∀i,E i≤(C.contourLaw b (C.contourDisk b i.val)).toReal*
      max 0 (Real.log (B i))):
    ∑i,E i≤Real.log ((max 1 (3*jwAllGradientFactor/Real.log 2))*
      M^2*Real.log (1/(1/2:ℝ)^N)):=by
  let t:=Real.log ((max 1 (3*jwAllGradientFactor/Real.log 2))*M^2*
    Real.log (1/(1/2:ℝ)^N))
  calc
    _≤∑i:↥C.active,(C.contourLaw b (C.contourDisk b i.val)).toReal*t:=
      Finset.sum_le_sum (fun i _=>(hEntropy i).trans
        (mul_le_mul_of_nonneg_left (jw_allGradient_log_cap hN hM (hB i) (hGlobal i))
          ENNReal.toReal_nonneg))
    _=(∑i:↥C.active,(C.contourLaw b (C.contourDisk b i.val)).toReal)*t:=by rw [Finset.sum_mul]
    _=t:=by rw [C.contourMass_sum_subtype b hNe hBound,one_mul]

end JWStoppingState

#print axioms JWStoppingState.contourMass_sum
#print axioms JWStoppingState.contourMass_sum_subtype
#print axioms JWStoppingState.contourMass_le_one
#print axioms JWStoppingState.contourPositive_entropy_sum_bound
end Caloric.Actual
