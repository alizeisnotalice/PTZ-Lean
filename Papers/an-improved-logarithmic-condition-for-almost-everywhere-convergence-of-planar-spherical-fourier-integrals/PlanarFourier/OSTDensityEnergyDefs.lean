import PlanarFourier.OSTDensityGeometry
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
namespace PlanarFourier.OST
open Set MeasureTheory Finset
open scoped ENNReal Classical BigOperators
noncomputable section

def densityWeight (T:TreeTop)(x:ℝ):ℝ≥0∞ :=
  ENNReal.ofReal ((1+|x-T.time.center|/T.len)^(-4:ℝ))

def lowerMarginal {N:ℕ}(T:TreeTop)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ)(x:ℝ):ℝ≥0∞:=
  ∑ i:Fin N,if ξ i.castSucc x∈T.band then ENNReal.ofReal (‖a i x‖^q) else 0

def densityMass {N:ℕ}(T:TreeTop)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ):ℝ≥0∞:=
  ∫⁻ x in E,densityWeight T x*lowerMarginal T ξ a q x

def cutoffDensityBound {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(M:ℤ)(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q d:ℝ):Prop:=
  ∀ T:TreeTop,T.admissible M→(fullTree S T).Nonempty→
    densityMass T E ξ a q≤ENNReal.ofReal (d*T.len)

def energyBound {ρ:TreeClass}(S:Finset (MultiTile ρ))(M:ℤ)(c:MultiTile ρ→ℝ)(e:ℝ):Prop:=
  ∀ T:TreeTop,T.admissible M→∑ P∈lTree S T,c P≤e^2*T.len

lemma fullTree_subset {ρ:TreeClass} {S R:Finset (MultiTile ρ)} (h:S⊆R)(T:TreeTop):
    fullTree S T⊆fullTree R T:=by
  intro P hP
  exact mem_fullTree.mpr ⟨h (mem_fullTree.mp hP).1,(mem_fullTree.mp hP).2⟩
lemma lTree_subset {ρ:TreeClass} {S R:Finset (MultiTile ρ)} (h:S⊆R)(T:TreeTop):
    lTree S T⊆lTree R T:=by
  intro P hP
  exact mem_lTree.mpr ⟨h (mem_lTree.mp hP).1,(mem_lTree.mp hP).2⟩
lemma cutoffDensityBound_subset {ρ:TreeClass}{N:ℕ}{S R:Finset (MultiTile ρ)}
    {M:ℤ}{E:Set ℝ}{ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q d:ℝ}
    (h:S⊆R)(hD:cutoffDensityBound R M E ξ a q d):cutoffDensityBound S M E ξ a q d:=by
  intro T hT hne
  exact hD T hT (hne.mono (fullTree_subset h T))
lemma cutoffDensityBound_threshold_mono {ρ:TreeClass}{N:ℕ}{S:Finset (MultiTile ρ)}
    {M:ℤ}{E:Set ℝ}{ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q d b:ℝ}
    (h:d≤b)(hD:cutoffDensityBound S M E ξ a q d):cutoffDensityBound S M E ξ a q b:=by
  intro T hT hne
  exact (hD T hT hne).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h T.len_pos.le))
lemma energyBound_subset {ρ:TreeClass} {S R:Finset (MultiTile ρ)} {M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    (h:S⊆R)(hc:∀ P,0≤c P)(hE:energyBound R M c e):energyBound S M c e:=by
  intro T hT
  exact (Finset.sum_le_sum_of_subset_of_nonneg (lTree_subset h T) (fun _ _ _=>hc _)).trans (hE T hT)
lemma energyBound_threshold_mono {ρ:TreeClass} {S:Finset (MultiTile ρ)} {M:ℤ}{c:MultiTile ρ→ℝ}{e b:ℝ}
    (he:0≤e)(h:e≤b)(hE:energyBound S M c e):energyBound S M c b:=by
  intro T hT
  exact (hE T hT).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h 2) T.len_pos.le)

lemma nonneg_rpow_measurable {f:ℝ→ℝ}(hf:Measurable f)(hn:∀ x,0≤f x)(q:ℝ):
    Measurable (fun x=>f x^q):=by
  have h: (fun x=>f x^q) = fun x=>if f x=0 then (0:ℝ)^q else Real.exp (Real.log (f x)*q):=by
    funext x
    by_cases hz:f x=0
    · simp [hz]
    · simp [hz,Real.rpow_def_of_pos (lt_of_le_of_ne (hn x) (Ne.symm hz))]
  rw [h]
  exact Measurable.ite (hf (measurableSet_singleton (0:ℝ))) measurable_const
    (Real.measurable_exp.comp ((Real.measurable_log.comp hf).mul_const q))

lemma densityWeight_measurable (T:TreeTop):Measurable (densityWeight T):=by
  unfold densityWeight
  apply ENNReal.measurable_ofReal.comp
  apply nonneg_rpow_measurable
  · exact measurable_const.add ((continuous_abs.measurable.comp (measurable_id.sub_const _)).div_const _)
  · intro x; exact add_nonneg zero_le_one (div_nonneg (abs_nonneg _) T.len_pos.le)
lemma lowerMarginal_measurable {N:ℕ}(T:TreeTop)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ)(hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i)):
    Measurable (lowerMarginal T ξ a q):=by
  unfold lowerMarginal
  exact Finset.measurable_sum _ (fun i _=>Measurable.ite (hξ i.castSucc T.band_measurable)
    (ENNReal.measurable_ofReal.comp (nonneg_rpow_measurable (ha i).norm (fun _=>norm_nonneg _) q)) measurable_const)
lemma lowerMarginal_le_one {N:ℕ}(T:TreeTop)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ)(x:ℝ)(ha:∑ i:Fin N,‖a i x‖^q≤1):
    lowerMarginal T ξ a q x≤1:=by
  unfold lowerMarginal
  calc
    _≤∑ i:Fin N,ENNReal.ofReal (‖a i x‖^q) := by
      apply sum_le_sum
      intro i hi
      split_ifs <;> simp
    _=ENNReal.ofReal (∑ i:Fin N,‖a i x‖^q):=(ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)).symm
    _≤1:=by simpa using ENNReal.ofReal_le_ofReal ha

lemma densityWeight_le_one (T:TreeTop)(x:ℝ):densityWeight T x≤1:=by
  unfold densityWeight
  have h:1≤1+|x-T.time.center|/T.len:=le_add_of_nonneg_right (div_nonneg (abs_nonneg _) T.len_pos.le)
  simpa using ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num:-4≤(0:ℝ)))

/-- On any family of phase-disjoint enlarged top rectangles, the
true cutoff marginal integrated over their time dilates is at most
the measure of the original E, from the actual ℓ^q budget. -/
def enlargedPhase (ℓ:ℕ)(T:TreeTop):Set (ℝ×ℝ):=T.time.dilate ((2:ℝ)^ℓ) ×ˢ T.band

theorem disjoint_marginal_sum {N:ℕ}(S:Finset TreeTop)(ℓ:ℕ)(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)
    (hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i))
    (hbudget:∀ x,∑ i:Fin N,‖a i x‖^q≤1)
    (hD:(S:Set TreeTop).PairwiseDisjoint (enlargedPhase ℓ)):
    (∑ T∈S,∫⁻ x in E∩T.time.dilate ((2:ℝ)^ℓ),lowerMarginal T ξ a q x)≤volume E:=by
  have hm (T:TreeTop):MeasurableSet (T.time.dilate ((2:ℝ)^ℓ)):=measurableSet_Ico
  have hI (T:TreeTop) :
      (∫⁻ x in E∩T.time.dilate ((2:ℝ)^ℓ),lowerMarginal T ξ a q x)=
        ∫⁻ x in E,(T.time.dilate ((2:ℝ)^ℓ)).indicator (lowerMarginal T ξ a q) x := by
    rw [lintegral_indicator (hm T),Measure.restrict_restrict (hm T),inter_comm]
  simp_rw [hI]
  rw [←lintegral_finset_sum]
  · refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans_eq (setLIntegral_one E)
    simp only [lowerMarginal]
    -- distributivity of each indicator through the finite cutoff sum
    have he : (∑ T∈S,(T.time.dilate ((2:ℝ)^ℓ)).indicator
        (fun y=>∑ i:Fin N,if ξ i.castSucc y∈T.band then ENNReal.ofReal (‖a i y‖^q) else 0) x)=
        ∑ i:Fin N,∑ T∈S,if (x,ξ i.castSucc x)∈enlargedPhase ℓ T then ENNReal.ofReal (‖a i x‖^q) else 0:=by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro T hT
      by_cases hh:x∈T.time.dilate ((2:ℝ)^ℓ)
      · simp [enlargedPhase,hh,indicator_of_mem]
      · simp [enlargedPhase,hh,indicator_of_not_mem]
    change (∑ T∈S,(T.time.dilate ((2:ℝ)^ℓ)).indicator
      (fun y=>∑ i:Fin N,if ξ i.castSucc y∈T.band then ENNReal.ofReal (‖a i y‖^q) else 0) x)≤1
    rw [he]
    calc
      _≤∑ i:Fin N,ENNReal.ofReal (‖a i x‖^q):=by
        apply sum_le_sum
        intro i hi
        let U:=S.filter (fun T=>(x,ξ i.castSucc x)∈enlargedPhase ℓ T)
        have hc:U.card≤1:=by
          rw [Finset.card_le_one]
          intro T hT V hV
          by_contra hne
          exact Set.disjoint_left.mp (hD (mem_filter.mp hT).1 (mem_filter.mp hV).1 hne)
            (mem_filter.mp hT).2 (mem_filter.mp hV).2
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left' (by exact_mod_cast hc)
      _≤1:=by rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)];simpa using ENNReal.ofReal_le_ofReal (hbudget x)
  · intro T hT
    exact (lowerMarginal_measurable T ξ a q hξ ha).indicator (hm T)

end
end PlanarFourier.OST
