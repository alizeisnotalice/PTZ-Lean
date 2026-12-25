import R411.SmoothFamilyBounds
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2700000

def actualSmoothLowKindSymbol {d : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y w : DVec d) (r δ : ℝ) : ActualSymbol (d+1) :=
  if h then actualSymbolProduct (actualSmoothLowSymbol P χ y r δ) (actualHilbertSymbol (actualChartDirection w))
  else actualSmoothLowSymbol P χ y r δ

lemma actualSmoothLow_zero {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y : DVec d) (r : ℝ) (ξ : DVec (d+1)) :
    (actualSmoothLowSymbol P χ y r 0).m ξ=(actualSmoothSymbol P (actualChartDirection y) r).m ξ := by
  unfold actualSmoothLowSymbol
  simp only [mul_zero,zero_mul,χ.one 0 (by norm_num) (by norm_num),mul_one]

lemma actualSmoothLowKind_off_cross {d : ℕ} (h : Bool) (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y w : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hδs : δ≤s)
    (hball : Metric.ball y s⊆interior C)
    (hy' : y∈closure (interior C)) (hw : w∈closure (interior C)) :
    ∀ᵐ ξ : DVec (d+1) ∂volume,ξ∉actualCrossMask C→
      (actualSmoothKindSymbol h P (actualChartDirection y) r).m ξ=
        (actualSmoothLowKindSymbol h P χ y w r δ).m ξ := by
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero w)] with ξ h1 h2 hcross
  have hLow : (actualSmoothSymbol P (actualChartDirection y) r).m ξ=
      (actualSmoothLowSymbol P χ y r δ).m ξ := by
    rcases lt_or_eq_of_le hδ0 with H|H
    · exact actualSmoothLow_off_cross P χ hr hy H hδ1 hδs hball ξ hcross
    · rw [← H,actualSmoothLow_zero]
  cases h
  · exact hLow
  have hs := actualSignSymbol_eq_off_cross hy' hw hcross
    (by simpa only [actualChartEval_eq_inner] using h1)
    (by simpa only [actualChartEval_eq_inner] using h2)
  have hs' : (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection w)).m ξ := by
    simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using hs
  change _*_=_*_
  rw [hLow,hs']

/-- Actual positive and truncated-Hilbert common-chart hierarchy estimate.
The only analytic input beyond proven one-direction bounds is the
actual positive facet-local estimate at nonterminal cells (the exact
receiver for the external DPP lemma). No Hilbert-local or global maximal
estimate is assumed. Real geometry data/crossing count are explicit. -/
theorem actualSmooth_chart_sharp_given_geometry_facets {d b bcap S B : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) {Ccross : ℝ} (hC : 0<Ccross)
    (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff) :
    ∃ G Csingle : ℝ,0<G ∧ 0<Csingle ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ) (hq : 1≤q) (y : Q→DVec d)
    (hy : ∀ a j,|y a j|≤2)
    (D : ActualMikhlinTreeData d b bcap S B Ccross q Q y)
    (δ s : Q→ℕ→ℝ) (w : ∀ j,D.I (j+1)→DVec d),
    (∀ a j,0≤δ a j) → (∀ a j,δ a j≤1) → (∀ a j,δ a j≤s a j) →
    (∀ a j,D.leaf (j+1) (D.path a (j+1))=false →
      Metric.ball (y a) (s a j)⊆interior (D.C (j+1) (D.path a (j+1)))) →
    (∀ a j,D.leaf (j+1) (D.path a (j+1))=false →
      y a∈closure (interior (D.C (j+1) (D.path a (j+1))))) →
    (∀ j i,D.leaf (j+1) i=false→w j i∈closure (interior (D.C (j+1) i))) →
    ∀ (A : ℝ),0≤A →
    (∀ j≤D.J,∀ i : D.I (j+1),D.leaf (j+1) i=false→∀ u : ActualL2 (d+1),
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
        actualFourierMultiplier (actualSmoothLowSymbol P χ (y p.1.val) (p.2.val:ℝ) (δ p.1.val j)) u))≤
        ENNReal.ofReal (A*(2*q/(b:ℝ)^j)^(γ d/2))*ENNReal.ofReal ‖u‖) →
    ∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (G*max A (Real.sqrt (B:ℝ)*Csingle)*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  obtain ⟨Csingle,hSingle,hCrude⟩ := actualSmoothKindLabel_crude P
  refine ⟨G,Csingle,hG,hSingle,?_⟩
  intro Q instQ q hq y hy D δ s w hδ0 hδ1 hδs hball hy' hw A hA hFac h u
  letI := D.instI
  let Pmask (j : ℕ) (i : D.I j) := if j=0 then univ else if D.leaf j i then ∅ else actualCrossMask (D.C j i)
  have hPmask (j : ℕ) (i : D.I j) : MeasurableSet (Pmask j i) := by
    unfold Pmask
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open _).measurableSet
  let T (p : Q×PositiveRational) := actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)
  let loc (p : Q×PositiveRational) (j : ℕ) :=
    if j≤D.J then if D.leaf (j+1) (D.path p.1 (j+1)) then T p else
      actualSmoothLowKindSymbol h P χ (y p.1) (w j (D.path p.1 (j+1))) (p.2.val:ℝ) (δ p.1 j)
    else zeroActualSymbol (d+1)
  have hl (p : Q×PositiveRational) (j : ℕ) (hj : j≤D.J) :
      ∀ᵐ ξ : DVec (d+1) ∂volume,ξ∉Pmask (j+1) (D.path p.1 (j+1))→(T p).m ξ=(loc p j).m ξ := by
    cases H : D.leaf (j+1) (D.path p.1 (j+1))
    · have HH := actualSmoothLowKind_off_cross h P χ (r:=(p.2.val:ℝ)) (by exact_mod_cast p.2.property) (hy p.1)
        (hδ0 p.1 j) (hδ1 p.1 j) (hδs p.1 j) (hball p.1 j H) (hy' p.1 j H)
        (hw j _ H)
      simpa [Pmask,T,loc,hj,H] using HH
    · simp [loc,hj,H]
  let E := max A (Real.sqrt (B:ℝ)*Csingle)
  have hE : 0≤E := hA.trans (le_max_left _ _)
  let K (j : ℕ) := if j≤D.J then E*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · exact mul_nonneg hE (Real.rpow_nonneg (by positivity) _)
    · rfl
  have hLocal (j : ℕ) (i : D.I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
        actualFourierMultiplier (loc (p.1.val,p.2) j) v))≤ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤D.J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith [D.hJ]
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : D.leaf (j+1) i
      · have he (p : {a : Q //D.path a (j+1)=i}×PositiveRational) : loc (p.1.val,p.2) j=
            actualSmoothLowKindSymbol h P χ (y p.1.val) (w j i) (p.2.val:ℝ) (δ p.1.val j) := by
          simp [loc,hj,p.1.property,H]
        simp_rw [he]
        cases hh : h
        · have HB := hFac j hj i H v
          refine HB.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
          unfold K; rw [if_pos hj]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        · let V := actualFourierMultiplier (actualHilbertSymbol (actualChartDirection (w j i))) v
          have hp (p : {a : Q //D.path a (j+1)=i}×PositiveRational) :
              actualFourierMultiplier (actualSmoothLowKindSymbol true P χ (y p.1.val) (w j i) (p.2.val:ℝ) (δ p.1.val j)) v=
                actualFourierMultiplier (actualSmoothLowSymbol P χ (y p.1.val) (p.2.val:ℝ) (δ p.1.val j)) V :=
            actualFourierMultiplier_product _ _ _
          simp_rw [hp]
          refine (hFac j hj i H V).trans (mul_le_mul (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_) (zero_le _) (zero_le _))
          · unfold K; rw [if_pos hj]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          · simpa [V,actualHilbertSymbol] using actualFourierMultiplier_norm_le (actualHilbertSymbol (actualChartDirection (w j i))) v
      · have he (p : {a : Q //D.path a (j+1)=i}×PositiveRational) : loc (p.1.val,p.2) j=T (p.1.val,p.2) := by
          simp [loc,hj,p.1.property,H]
        simp_rw [he]
        refine (hCrude (fun a : {a : Q //D.path a (j+1)=i}=>actualChartDirection (y a.val))
          (fun a=>actualChartDirection_nonzero _) (D.hLeafCard j hj i H) h v).trans
          (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
        unfold K; rw [if_pos hj]
        exact (le_max_right A _).trans (le_mul_of_one_le_right hE hMP)
    · unfold actualFamilyMax
      simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : D.I (j+1)) :
      ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1), (∀ v,‖e v‖≤K j*‖v‖) ∧
      ∀ p : {a : Q //D.path a (j+1)=i}×PositiveRational,∀ v,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc (p.1.val,p.2) j) v x‖≤e v x :=
    actualFamilyEnvelope_of_bound (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>loc (p.1.val,p.2) j)
      (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (p : Q×PositiveRational) (j : ℕ) (v : ActualL2 (d+1)) :
      ∀ᵐ x : DVec (d+1) ∂volume,‖actualFourierMultiplier (loc p j) v x‖≤env j (D.path p.1 (j+1)) v x :=
    hEnvDom j _ (⟨p.1,rfl⟩,p.2) v
  exact hRec q D.J hq D.hJ T loc Pmask D.par hPmask
    (fun i=>by simp [Pmask]) (fun p=>D.path p.1)
    (fun p j=>D.hpath p.1 j) (fun p=>by simp [Pmask,D.hEnd p.1])
    hl D.L D.hcross D.hbranch D.hL env K E hE hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u

end
end R411
