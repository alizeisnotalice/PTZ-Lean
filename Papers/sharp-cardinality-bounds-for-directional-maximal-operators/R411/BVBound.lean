import R411.BVSpectralStep
import R411.OffsetBound
import R411.DirectionPerturbation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

def bvFamilyNorm {n : ℕ} {Q : Type*} (F : Q→ActualL2 n) : ℝ≥0∞ :=
  actualOutputLp 2 (actualFamilyMax F)

lemma bvFamilyNorm_add_le {n : ℕ} {Q : Type*} [Fintype Q]
    (F G : Q→ActualL2 n) :
    bvFamilyNorm (fun a=>F a+G a)≤bvFamilyNorm F+bvFamilyNorm G := by
  have h : actualFamilyMax (fun a=>F a+G a) ≤ᵐ[volume] fun x=>actualFamilyMax F x+actualFamilyMax G x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_add (F a) (G a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    change ‖(F a+G a) x‖ₑ≤_
    rw [hx a,Pi.add_apply]
    exact (enorm_add_le _ _).trans (add_le_add (le_iSup (fun b : Q=>‖F b x‖ₑ) a)
      (le_iSup (fun b : Q=>‖G b x‖ₑ) a))
  exact (actualOutputLp_two_mono_ae h).trans
    (actualOutputLp_two_add (actualFamilyMax_measurable F).aemeasurable (actualFamilyMax_measurable G).aemeasurable)

lemma bvFamilyNorm_smul_le {n : ℕ} {Q : Type*} [Fintype Q]
    (c : ℂ) (F : Q→ActualL2 n) :
    bvFamilyNorm (fun a=>c • F a)≤ENNReal.ofReal ‖c‖*bvFamilyNorm F := by
  have h : actualFamilyMax (fun a=>c • F a) ≤ᵐ[volume] fun x=>ENNReal.ofReal ‖c‖*actualFamilyMax F x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_smul c (F a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    change ‖(c • F a) x‖ₑ≤_
    rw [hx a,Pi.smul_apply,smul_eq_mul,enorm_mul,←ofReal_norm]
    exact mul_le_mul_left' (le_iSup (fun b : Q=>‖F b x‖ₑ) a) _
  exact (actualOutputLp_two_mono_ae h).trans_eq (actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top _)

lemma bvFamilyNorm_const_le {n : ℕ} {Q : Type*} [Fintype Q] (u : ActualL2 n) :
    bvFamilyNorm (fun _ : Q=>u)≤ENNReal.ofReal ‖u‖ := by
  refine (actualOutputLp_two_mono_ae (Eventually.of_forall fun x=>?_) ).trans_eq (actualSingle_outputLp u)
  unfold actualFamilyMax
  exact iSup_le (fun _=>le_rfl)

lemma bvFamilyNorm_partial_sum_le {n : ℕ} {Q : Type*} [Fintype Q]
    (c : ℂ) (u : ActualL2 n) (F : ℕ→Q→ActualL2 n) (k : ℕ) :
    bvFamilyNorm (fun a=>c • u+∑ i ∈ Finset.range k,F i a)≤
       ENNReal.ofReal ‖c‖*ENNReal.ofReal ‖u‖+∑ i ∈ Finset.range k,bvFamilyNorm (F i) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero,add_zero]
    exact (bvFamilyNorm_smul_le c (fun _ : Q=>u)).trans (mul_le_mul_left' (bvFamilyNorm_const_le u) _)
  | succ k ih =>
    have he : (fun a=>c • u+∑ i ∈ Finset.range (k+1),F i a) =
        fun a=> (c • u+∑ i ∈ Finset.range k,F i a)+F k a := by
      funext a; rw [Finset.sum_range_succ,add_assoc]
    rw [he,Finset.sum_range_succ,←add_assoc]
    exact (bvFamilyNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Finite adjusted step maximal bound and the exact same common coefficient
variation budget; arbitrary fixed offset sᵢ but shared by all directions. -/
lemma actualAdjustedBV_family_bound {d N : ℕ} (y : Fin N→DVec d) (u : ActualL2 (d+1))
    (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ) (j : ℕ)
    (K : ℝ) (hK : 0≤K)
    (hproj : ∀ s : ℝ,bvFamilyNorm (fun a=>actualFixedHalfspace (actualChartDirection (y a)) s u)
      ≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :
    bvFamilyNorm (fun a=>actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y a))) u)
    ≤ENNReal.ofReal (‖l‖+K*(eVariationOn m univ).toReal)*ENNReal.ofReal ‖u‖ := by
  let a := bvGrid j
  let k := bvGridCount j
  let c (i : ℕ) := m (a (i+1))-m (a i)
  let F (i : ℕ) (q : Fin N) := c i • actualFixedHalfspace (actualChartDirection (y q)) (a i) u
  have he : (fun q=>actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y q))) u) =
      fun q=>l • u+∑ i ∈ Finset.range k,F i q := by
    funext q
    exact actualAdjustedBVMultiplier_eq m l j hm _ u
  rw [he]
  refine (bvFamilyNorm_partial_sum_le l u F k).trans ?_
  have hi (i : ℕ) : bvFamilyNorm (F i) ≤ ENNReal.ofReal ‖c i‖*(ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :=
    (bvFamilyNorm_smul_le (c i) _).trans (mul_le_mul_left' (hproj (a i)) _)
  have hs := Finset.sum_le_sum (s:=Finset.range k) (fun i _=>hi i)
  refine (add_le_add_left hs _).trans ?_
  rw [←Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hV : ∑ i ∈ Finset.range k,‖c i‖≤(eVariationOn m univ).toReal := bvStep_variation_sum m a (bvGrid_monotone j) k hm
  refine (add_le_add_left (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hV) _) _).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm ((eVariationOn m univ).toReal) K,
    ←add_mul,←ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hK ENNReal.toReal_nonneg)]

/-- Actual common right-continuous bounded variation symbol at original
all labelled directions. End limit exists by the genuine variation theorem,
and no unproved measure representation is assumed. -/
theorem actual_commonBV_section8 {d : ℕ} (hd : 2≤d) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ),1≤N→∀ (y : Fin N→DVec d) (m : ℝ→ℂ)
      (hm : BoundedVariationOn m univ) (hr : ∀ x,ContinuousWithinAt m (Ici x) x),
      ∃ l : ℂ, ∃ hl : Tendsto m atBot (nhds l),∀ u : ActualL2 (d+1),
        bvFamilyNorm (fun q=>actualFourierMultiplier (actualBVSymbol m l hm hr hl (actualChartDirection (y q))) u)
        ≤ ENNReal.ofReal (‖l‖+C*(eVariationOn m univ).toReal*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hP⟩ := actualFixedHalfspace_section8_bound hd
  refine ⟨C,hC,?_⟩
  intro N hN y m hm hr
  obtain ⟨l,hl⟩ := actual_bv_exists_left_limit m hm
  refine ⟨l,hl,?_⟩
  intro u
  let K := C*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))
  have hK : 0≤K := by dsimp [K]; positivity
  have hproj (s : ℝ) : bvFamilyNorm (fun q=>actualFixedHalfspace (actualChartDirection (y q)) s u)
      ≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖ := hP N hN y s u
  let F (j : ℕ) (q : Fin N) := actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y q))) u
  let F₀ (q : Fin N) := actualFourierMultiplier (actualBVSymbol m l hm hr hl (actualChartDirection (y q))) u
  have hF (q : Fin N) : Tendsto (fun j=>F j q) atTop (nhds (F₀ q)) := by
    apply actualMultiplier_tendsto_of_symbols _ _ (‖l‖+(eVariationOn m univ).toReal) (by positivity)
      (fun _=>le_rfl) le_rfl _ u
    exact Eventually.of_forall fun ξ=>bvAdjustedStep_tendsto m l hr hl _
  have hB := actualFamily_bound_closed F F₀ hF
    (ENNReal.ofReal (‖l‖+K*(eVariationOn m univ).toReal)*ENNReal.ofReal ‖u‖)
    (fun j=>actualAdjustedBV_family_bound y u m l hm j K hK hproj)
  have hEq : ‖l‖+K*(eVariationOn m univ).toReal =
      ‖l‖+C*(eVariationOn m univ).toReal*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1)) := by
    unfold K;ring
  rw [hEq] at hB
  exact hB

end
end R411
