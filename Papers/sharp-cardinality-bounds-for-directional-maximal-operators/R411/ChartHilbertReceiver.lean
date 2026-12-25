import R411.HilbertHierarchy
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual square-root crossing budget collapse for the Hilbert receiver:
one level charge, never one growing factor on each recursive branch. -/
theorem hierarchy_crossing_sum_bound {d b : ℕ} (hd : 2≤d) (hb : 2≤b)
    {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℝ) (J : ℕ) (L : ℕ→ℕ), 1≤q → (b:ℝ)^J≤q →
      (∀ j≤J, (L j:ℝ)≤1+C*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
      (∑ j∈Finset.range (J+1),Real.sqrt ((b*L j:ℕ):ℝ)) ≤ K*q^(an (d+1)) := by
  have hb' : 2≤(b:ℝ) := by exact_mod_cast hb
  obtain ⟨K,hK,hG⟩ := geometric_sum_collapse hd hb'
  let K' := Real.sqrt (b:ℝ)*Real.sqrt (1+C)*K
  refine ⟨K',by unfold K'; positivity,?_⟩
  intro q J L hq hJ hL
  have hγ := (tree_exponents_order hd).1
  let W (j : ℕ) := ((b:ℝ)^j)^(α d/2)+((b:ℝ)^j)^(β d/2)*Real.sqrt (Real.log (2+q))
  have hStep (j : ℕ) (hj : j∈Finset.range (J+1)) : Real.sqrt ((b*L j:ℕ):ℝ)≤
      (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := by
    have hj' : j≤J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht : 1≤(b:ℝ)^j := one_le_pow₀ (by linarith)
    have hℓ : (L j:ℝ)-1 ≤ C*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by linarith [hL j hj']
    have H := sqrt_one_add_crossing_le hC ht hq hℓ hd
    have H' : Real.sqrt (L j:ℝ)≤Real.sqrt (1+C)*W j := by
      convert H using 1
      ring_nf
    have hm : 1≤2*q/(b:ℝ)^j := by
      rw [one_le_div (by positivity)]
      have Hj := pow_le_pow_right₀ (show 1≤(b:ℝ) by linarith) hj'
      linarith
    have hpow : 1≤(2*q/(b:ℝ)^j)^(γ d/2) := Real.one_le_rpow hm (by linarith)
    have hW : 0≤W j := by unfold W; positivity
    calc
      _ = Real.sqrt (b:ℝ)*Real.sqrt (L j:ℝ) := by rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      _ ≤ (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*W j := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left H' (Real.sqrt_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_mul_of_one_le_right hW hpow
  calc
    _ ≤ ∑ j∈Finset.range (J+1),(Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) :=
      Finset.sum_le_sum hStep
    _ = (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*∑ j∈Finset.range (J+1),W j*(2*q/(b:ℝ)^j)^(γ d/2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(K*q^(α d/2)) :=
      mul_le_mul_of_nonneg_left (hG q J hq hJ) (by positivity)
    _ = _ := by unfold K'; rw [α_half_eq_an_succ (by omega)]; ring

/-- Actual chart sign locality on the full interior crossing mask, with the
two true null hyperplanes removed rather than assumed absent. -/
lemma chart_cross_sign_ae {d : ℕ} {C : Set (DVec d)} {y z : DVec d}
    (hy : y∈closure (interior C)) (hz : z∈closure (interior C)) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection z)).m ξ := by
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero z)] with ξ h1 h2 hc
  have H := actualSignSymbol_eq_off_cross hy hz hc
    (by simpa only [actualChartEval_eq_inner] using h1)
    (by simpa only [actualChartEval_eq_inner] using h2)
  simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using H

/-- Genuine physical PV family inequality on a supplied real convex-cell
hierarchy. All analytic steps of the sharp Hilbert argument are proved;
the external geometric existence/count is explicitly an input. Empty masks
are reserved for singleton leaves (or carried singleton levels), so they
permit no spurious representative mismatch. -/
theorem actual_hilbert_chart_from_crossing_hierarchy {d : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (y : V→DVec d) (z : ∀ j,I j→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : V→∀ j,I j)
    (hpath : ∀ a j,par j (path a (j+1))=path a j)
    (hEnd : ∀ a,leaf D (path a D)=true)
    (hsingle : ∀ a j, leaf (j+1) (path a (j+1))=true →y a=z (j+1) (path a (j+1)))
    (hInterior : ∀ a j, leaf (j+1) (path a (j+1))=false →
      y a∈closure (interior (C (j+1) (path a (j+1)))) ∧
      z (j+1) (path a (j+1))∈closure (interior (C (j+1) (path a (j+1)))))
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    {f : DInput (d+1)} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x : DVec (d+1),(⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,Real.sqrt ((b*L j:ℕ):ℝ)*‖hL.toLp f‖)^2) := by
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P D (path a D)=∅ := by intro a; simp [P,show D≠0 by omega,hEnd a]
  have hloc (a : V) (j : ℕ) (_ : j<D) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (actualHilbertSymbol (actualChartDirection (y a))).m ξ=
      (actualHilbertSymbol (actualChartDirection (z (j+1) (path a (j+1))))).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have h := hInterior a j H
      simpa only [P,Nat.succ_ne_zero,if_false,H,Bool.false_eq_true] using chart_cross_sign_ae h.1 h.2
    · simp [hsingle a j H]
  let u := hL.toLp f
  have H := actual_hilbert_hierarchy_L2 D hD (fun a=>actualChartDirection (y a))
    (fun j i=>actualChartDirection (z j i)) P par hP hroot path hpath hleaf hloc L b hcross hbranch u
  refine (le_of_eq ?_).trans H
  apply lintegral_congr_ae
  have HAE : ∀ᵐ x : DVec (d+1) ∂volume, ∀ a : V, actualHilbertPV (actualChartDirection (y a)) f x=
    actualFourierMultiplier (actualHilbertSymbol (actualChartDirection (y a))) u x :=
    ae_all_iff.mpr (fun a=>actualHilbertPV_eq_sign_multiplier_measurable_L2 _ (actualChartDirection_nonzero _) hf hL)
  filter_upwards [HAE] with x hx
  simp_rw [hx]

/-- The exact sharp exponent for the actual chart Hilbert family, with
only the finite geometric hierarchy certificate and its stated count as
external assumptions. Constants are chosen before all data/inputs. -/
theorem actual_hilbert_chart_sharp_given_geometry {d b : ℕ} (hd : 2≤d) (hb : 2≤b)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ K : ℝ, 0<K ∧
    ∀ {V : Type*} [Fintype V] {I : ℕ→Type*} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : V→DVec d) (z : ∀ j,I j→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : V→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    (∀ a j,leaf (j+1) (path a (j+1))=true → y a=z (j+1) (path a (j+1))) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a∈closure (interior (C (j+1) (path a (j+1)))) ∧
      z (j+1) (path a (j+1))∈closure (interior (C (j+1) (path a (j+1))))) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    ∀ {f : DInput (d+1)}, Measurable f → MemLp f 2 volume →
      actualOutputLp 2 (fun x=>⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)≤
      ENNReal.ofReal (K*q^(an (d+1)))*actualInputLp 2 f := by
  obtain ⟨K,hK,hSum⟩ := hierarchy_crossing_sum_bound hd hb hC
  refine ⟨K,hK,?_⟩
  intro V instV I instI q J hq hJ y z C leaf par path hpath hEnd hsingle hInterior L hcross hbranch hL f hf hF
  have H := actual_hilbert_chart_from_crossing_hierarchy (J+1) (by omega) y z C leaf par path
    hpath hEnd hsingle hInterior L b (fun j hj ξ=>hcross j (by omega) ξ) (fun j hj i=>hbranch j (by omega) i) hf hF
  have HS := hSum q J L hq hJ hL
  have H' : (∫⁻ x : DVec (d+1),(⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)^2)≤
      ENNReal.ofReal ((K*q^(an (d+1))*‖hF.toLp f‖)^2) := by
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_mul]
    have H2 : (∑ j∈Finset.range (J+1),Real.sqrt ((b*L j:ℕ):ℝ))*‖hF.toLp f‖ ≤
        K*q^(an (d+1))*‖hF.toLp f‖ := mul_le_mul_of_nonneg_right HS (norm_nonneg _)
    gcongr
  have hAbs : actualInputLp 2 f=ENNReal.ofReal ‖hF.toLp f‖ := by
    rw [actualInputLp,actualOutputLp,Lp.norm_toLp,ENNReal.ofReal_toReal hF.eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num [ENNReal.rpow_ofNat]
  have Hhalf := ENNReal.rpow_le_rpow H' (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  rw [hAbs,actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.norm_toLp] using Hhalf

end
end R411
