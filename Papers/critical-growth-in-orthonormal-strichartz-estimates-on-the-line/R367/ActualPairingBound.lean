import R367.ActualKernelBlock
import R367.ActualMasks
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {X : Type u} [MeasurableSpace X]
variable (σ : Measure X) [SFinite σ]

/-- Exact factorization of the product L² energy, by Tonelli. -/
lemma product_energy (g : X→ℂ) (hg : Measurable g) (L R : Set X) :
    (∫⁻ z:X×X, (‖g z.1‖ₑ*‖g z.2‖ₑ)^2 ∂(σ.restrict L).prod (σ.restrict R)) =
      (∫⁻ z in L, ‖g z‖ₑ^2 ∂σ) * (∫⁻ z in R,‖g z‖ₑ^2 ∂σ) := by
  have hfun : Measurable (fun z:X×X=>(‖g z.1‖ₑ*‖g z.2‖ₑ)^2) := by fun_prop
  rw [lintegral_prod _ hfun.aemeasurable]
  simp_rw [mul_pow]
  have hm : Measurable (fun z:X=>‖g z‖ₑ^2) := by fun_prop
  simp_rw [lintegral_const_mul _ hm]
  rw [lintegral_mul_const _ hm]

lemma ennreal_geom_mean_le (a b : ℝ≥0∞) (ha : a≠⊤) (hb : b≠⊤) :
    (a*b)^(1/2:ℝ) ≤ (a+b)/2 := by
  rw [← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_toReal hb,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · nlinarith [sq_nonneg (a.toReal-b.toReal)]

/-- One actual block pairing, with the squared-kernel energy and arithmetic
mean of the two local L² masses. -/
theorem block_pair_bound (K : X×X→ℂ) (hK : Measurable K)
    (g : X→ℂ) (hg : Measurable g)
    (hg2 : (∫⁻ z,‖g z‖ₑ^2 ∂σ) ≠ ⊤)
    (L R : Set X) (C : ℝ≥0∞)
    (hHS : (∫⁻ z in L×ˢR,‖K z‖ₑ^2 ∂σ.prod σ)≤C) :
    (∫⁻ z in L×ˢR,‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ) ∂σ.prod σ) ≤
      C^(1/2:ℝ) * (((∫⁻ z in L,‖g z‖ₑ^2 ∂σ)+(∫⁻ z in R,‖g z‖ₑ^2 ∂σ))/2) := by
  rw [← Measure.prod_restrict] at hHS ⊢
  have hf : Measurable (fun z:X×X=>‖K z‖ₑ) := by fun_prop
  have hh : Measurable (fun z:X×X=>‖g z.1‖ₑ*‖g z.2‖ₑ) := by fun_prop
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ((σ.restrict L).prod (σ.restrict R))
    Real.HolderConjugate.two_two hf.aemeasurable hh.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two] at hhol
  refine hhol.trans (mul_le_mul' (ENNReal.rpow_le_rpow hHS (by norm_num)) ?_)
  rw [product_energy σ g hg L R]
  exact ennreal_geom_mean_le _ _
    (ne_top_of_le_ne_top hg2 (lintegral_mono' Measure.restrict_le_self le_rfl))
    (ne_top_of_le_ne_top hg2 (lintegral_mono' Measure.restrict_le_self le_rfl))

variable (T : X→ℝ) {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)]
variable (D : ℝ) (K : X×X→ℂ)

/-- One dyadic depth of absolute pairing costs the square root of one local
child-block budget times the entire L² mass. -/
theorem level_pair_bound (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X,T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹)
    (g : X→ℂ) (hg : Measurable g) (hg2 : (∫⁻ z,‖g z‖ₑ^2 ∂σ)≠⊤)
    (n : ℕ) :
    (∫⁻ z in pairSplit (timeEnergy w) T n,‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ) ∂σ.prod σ) ≤
      (blockBound (w:=w) D n)^(1/2:ℝ) * (∫⁻ z,‖g z‖ₑ^2 ∂σ) := by
  let μ := timeEnergy w
  let L (i:ℕ) := region μ T (n+1) (2*i)
  let R (i:ℕ) := region μ T (n+1) (2*i+1)
  let P (i:ℕ) := region μ T n i
  let A (z:X×X) := ‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ)
  have hL i : MeasurableSet (L i) := region_measurable μ T hT _ _
  have hR i : MeasurableSet (R i) := region_measurable μ T hT _ _
  have hP i : MeasurableSet (P i) := region_measurable μ T hT _ _
  change (∫⁻ z in pairSplit μ T n,A z ∂σ.prod σ) ≤ _
  rw [split_union]
  change (∫⁻ z in ⋃ i∈range (2^n),(L i×ˢR i)∪(R i×ˢL i),A z ∂σ.prod σ) ≤ _
  rw [lintegral_biUnion_finset (t:=fun i=>(L i×ˢR i)∪(R i×ˢL i))
    (fun i _ j _ hij=>split_blocks_pairwise μ T n hij)
    (fun i _=>((hL i).prod (hR i)).union ((hR i).prod (hL i)))]
  have hsplit (i:ℕ) : (∫⁻ z in (L i×ˢR i)∪(R i×ˢL i),A z ∂σ.prod σ)=
      (∫⁻ z in L i×ˢR i,A z ∂σ.prod σ)+∫⁻ z in R i×ˢL i,A z ∂σ.prod σ :=
    lintegral_union ((hR i).prod (hL i)) (split_block_disjoint μ T n i)
  simp_rw [hsplit]
  have he (i:ℕ) : L i∪R i = P i := by
    ext z
    change T z∈cutCell μ (n+1) (2*i) ∪ cutCell μ (n+1) (2*i+1) ↔ T z∈cutCell μ n i
    rw [cell_left,cell_right]
    simp only [mem_union,mem_inter_iff,Set.mem_Iic,Set.mem_Ioi]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases le_or_gt (T z) (splitPoint μ n i) with hh|hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,hh⟩
  have henergy (i:ℕ) :
      (∫⁻ z in L i,‖g z‖ₑ^2 ∂σ)+(∫⁻ z in R i,‖g z‖ₑ^2 ∂σ)=
      ∫⁻ z in P i,‖g z‖ₑ^2 ∂σ := by
    rw [← lintegral_union (hR i) (region_pairwise μ T (n+1) (show 2*i≠2*i+1 by omega)),he]
  let C := (blockBound (w:=w) D n)^(1/2:ℝ)
  calc
    _ ≤ ∑ i∈range (2^n), C*(∫⁻ z in P i,‖g z‖ₑ^2 ∂σ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hl := block_pair_bound σ K hK g hg hg2 (L i) (R i) _ 
        (actual_left_block_hs σ T hT hw hw0 hMarginal D K hdom n i (mem_range.1 hi))
      have hr := block_pair_bound σ K hK g hg hg2 (R i) (L i) _
        (actual_right_block_hs σ T hT hw hw0 hMarginal D K hK hdom n i (mem_range.1 hi))
      change (∫⁻ z in L i×ˢR i,A z ∂σ.prod σ) ≤ C*(((∫⁻ z in L i,‖g z‖ₑ^2 ∂σ)+(∫⁻ z in R i,‖g z‖ₑ^2 ∂σ))/2) at hl
      change (∫⁻ z in R i×ˢL i,A z ∂σ.prod σ) ≤ C*(((∫⁻ z in R i,‖g z‖ₑ^2 ∂σ)+(∫⁻ z in L i,‖g z‖ₑ^2 ∂σ))/2) at hr
      rw [henergy i] at hl
      rw [add_comm (∫⁻ z in R i,‖g z‖ₑ^2 ∂σ),henergy i] at hr
      simpa [← mul_add,ENNReal.add_halves] using add_le_add hl hr
    _ = _ := by
      rw [← Finset.mul_sum,← lintegral_biUnion_finset
        (t:=P) (fun i _ j _ hij=>region_pairwise μ T n hij) (fun i _=>hP i),
        show ⋃ i∈range (2^n),P i = Set.univ from region_cover μ T n,
        Measure.restrict_univ]

end
end R367
