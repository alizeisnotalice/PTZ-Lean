import R411.AllLpHilbertTrunc
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3800000

lemma actualSplitHigh_L1_le {n : ℕ} (f : DInput n) (b : ℝ) :
    actualInputLp 1 (actualSplitHigh f b)≤actualInputLp 1 f := by
  rw [actualSplitHigh_L1]
  unfold actualInputLp actualOutputLp
  norm_num
  apply lintegral_mono
  intro x
  by_cases h : b<‖f x‖ <;> simp [h,ofReal_norm]

lemma actualSplitHigh_L1_tendsto_zero {n : ℕ} {f : DInput n} (hf : Measurable f)
    (hL : actualInputLp 1 f<⊤) :
    Tendsto (fun j : ℕ=>actualInputLp 1 (actualSplitHigh f ((j:ℝ)+1))) atTop (nhds 0) := by
  let U (j : ℕ) := actualSplitHigh f ((j:ℝ)+1)
  have hN : ∀ j : ℕ,actualInputLp 1 (U j)=∫⁻ x,‖U j x‖ₑ := by intro j; simp [actualInputLp,actualOutputLp]
  have hL' : (∫⁻ x,‖f x‖ₑ)≠⊤ := by simpa [actualInputLp,actualOutputLp] using hL.ne
  have hM := tendsto_lintegral_of_dominated_convergence (μ:=volume) (f:=fun _ : DVec n=>(0:ℝ≥0∞))
    (fun x=>‖f x‖ₑ) (fun j=>(actualSplitHigh_measurable hf ((j:ℝ)+1)).enorm)
    (fun j=>Eventually.of_forall (fun x=>by
      by_cases h : (j:ℝ)+1<‖f x‖ <;> simp [U,actualSplitHigh,Set.indicator,h]))
    hL' (Eventually.of_forall (fun x=>by
      obtain ⟨j,hj⟩ := exists_nat_ge ‖f x‖
      have H : (fun k : ℕ=>‖U k x‖ₑ)=ᶠ[atTop](fun _=>0) := by
        filter_upwards [eventually_ge_atTop j] with k hk
        have hk' : ‖f x‖≤(k:ℝ)+1 := by
          have HH : (j:ℝ)≤k := by exact_mod_cast hk
          linarith
        simp [U,actualSplitHigh,indicator_of_notMem (show x∉{z|(k:ℝ)+1<‖f z‖} from not_lt.mpr hk')]
      exact tendsto_const_nhds.congr' H.symm))
  simp only [lintegral_zero] at hM
  simpa only [U,hN] using hM

def actualHilbertStarCap {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℝ :=
  (min (actualHilbertMaxTrunc v f x) 1).toReal

lemma actualHilbertStarCap_nonneg {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    0≤actualHilbertStarCap v f x := ENNReal.toReal_nonneg

lemma actualHilbertStarCap_small {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (h : actualHilbertStarCap v f x<1) :
    actualHilbertMaxTrunc v f x<1 ∧ (actualHilbertMaxTrunc v f x).toReal=actualHilbertStarCap v f x := by
  by_contra! hn
  have H : ¬actualHilbertMaxTrunc v f x<1 := by
    intro h'
    exact hn h' (by rw [actualHilbertStarCap,min_eq_left h'.le])
  have h' : (1:ℝ≥0∞)≤actualHilbertMaxTrunc v f x := le_of_not_gt H
  rw [actualHilbertStarCap,min_eq_right h',ENNReal.toReal_one] at h
  exact (lt_irrefl _ h)

/-- A genuine L1 tail approximant with bounded-amplitude low part.
Weak type forces the capped maximal error to zero in measure; capping
rather than toReal alone prevents infinite errors from being discarded. -/
theorem actualHilbertStar_tail_tendsto_measure {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    TendstoInMeasure volume (fun j : ℕ=>actualHilbertStarCap v (actualSplitHigh f ((j:ℝ)+1))) atTop
      (fun _ : DVec n=>(0:ℝ)) := by
  obtain ⟨C,hC,hWeak⟩ := actualHilbertStar_weak1_from_scalar hW
  intro ε hε
  let c := ENNReal.ofReal C / ENNReal.ofReal (ε/2)
  have hc : c≠⊤ := (ENNReal.div_lt_top ENNReal.ofReal_ne_top (by positivity)).ne
  let U (j : ℕ) := actualSplitHigh f ((j:ℝ)+1)
  have h0 := actualSplitHigh_L1_tendsto_zero hf hL
  have h1 := ENNReal.Tendsto.const_mul (a:=c) h0 (Or.inr hc)
  rw [mul_zero] at h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _=>zero_le _) 
  intro j
  have hU : actualInputLp 1 (U j)<⊤ := (actualSplitHigh_L1_le f _).trans_lt hL
  have HH := hWeak n v hv (U j) (actualSplitHigh_measurable hf _) hU (ε/2) (by positivity)
  have H' : volume {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x}≤c*actualInputLp 1 (U j) := by
    have H'' := (ENNReal.le_div_iff_mul_le (b:=ENNReal.ofReal (ε/2)) (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top)).mpr (show volume {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x}*
        ENNReal.ofReal (ε/2)≤ENNReal.ofReal C*∫⁻ x,‖U j x‖ₑ from by simpa only [mul_comm] using HH)
    refine H''.trans_eq ?_
    simp only [c,actualInputLp,actualOutputLp,one_div,inv_one,one_mul,ENNReal.rpow_one,div_eq_mul_inv]
    ac_rfl
  refine (measure_mono (show {x|ε≤dist (actualHilbertStarCap v (U j) x) 0}⊆
    {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x} from ?_)).trans H'
  intro x hx
  change ε≤dist (actualHilbertStarCap v (U j) x) 0 at hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (actualHilbertStarCap_nonneg _ _ _)] at hx
  have hh : 0<actualHilbertStarCap v (U j) x := hε.trans_le hx
  have H := (ENNReal.ofReal_lt_ofReal_iff hh).mpr (show ε/2<actualHilbertStarCap v (U j) x by linarith)
  unfold actualHilbertStarCap at H
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at H
  exact H.trans_le (min_le_left _ _)

/-- Principal-value convergence by Cauchy completeness if actual
sharp truncations are uniformly approximable at a point by inputs
which have true (all-real-radius) principal values. -/
lemma actualPV_from_uniform_approx {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (G U : ℕ→DInput n) (hApp : Tendsto (fun j=>actualHilbertStarCap v (U j) x) atTop (nhds 0))
    (hPV : ∀ j,∃ z,HasActualHilbertPV v (G j) x z)
    (hEq : ∀ j r,0<r→actualHilbertTrunc v r (U j) x=actualHilbertTrunc v r f x-actualHilbertTrunc v r (G j) x) :
    ∃ z,HasActualHilbertPV v f x z := by
  have Hc : Cauchy (Filter.map (fun r=>actualHilbertTrunc v r f x) (nhdsWithin (0:ℝ) (Ioi 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε hε
    have hsmall : min (ε/4) (1/2:ℝ)>0 := by positivity
    obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hApp _ hsmall
    have hJ' := hJ J le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (actualHilbertStarCap_nonneg _ _ _)] at hJ'
    have hcap1 : actualHilbertStarCap v (U J) x<1 := hJ'.trans_le (min_le_right _ _) |>.trans_le (by norm_num)
    have hcapε : actualHilbertStarCap v (U J) x<ε/4 := hJ'.trans_le (min_le_left _ _)
    have hcap := actualHilbertStarCap_small v (U J) x hcap1
    have hDist (r : ℝ) (hr : 0<r) : dist (actualHilbertTrunc v r f x) (actualHilbertTrunc v r (G J) x)<ε/4 := by
      have HB := le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val (U J) x‖ₑ) ⟨r,hr⟩
      have HR := ENNReal.toReal_mono ((hcap.1.trans_le le_top).ne) HB
      rw [hEq J r hr,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),hcap.2] at HR
      rw [dist_eq_norm]
      exact HR.trans_lt hcapε
    obtain ⟨z,hz⟩ := hPV J
    obtain ⟨δ,hδ,hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz (ε/4) (by positivity)
    let S := Ioo 0 δ
    let A := (fun r=>actualHilbertTrunc v r f x) '' S
    refine ⟨A,?_,?_⟩
    · change (fun r=>actualHilbertTrunc v r f x) ⁻¹' A∈nhdsWithin 0 (Ioi 0)
      apply Filter.mem_of_superset
      · change S∈nhdsWithin 0 (Ioi 0)
        rw [show S=Iio δ∩Ioi 0 by ext r; simp [S,and_comm]]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)) self_mem_nhdsWithin
      · exact subset_preimage_image _ _
    · rintro a ⟨r,hr,rfl⟩ b ⟨s,hs,rfl⟩
      have hr' : dist r 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]; exact hr.2
      have hs' : dist s 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]; exact hs.2
      have R := hδb hr.1 hr'
      have S' := hδb hs.1 hs'
      have H1 := dist_triangle (actualHilbertTrunc v r f x) (actualHilbertTrunc v r (G J) x) z
      have H2 := dist_triangle (actualHilbertTrunc v s f x) (actualHilbertTrunc v s (G J) x) z
      have H3 := dist_triangle (actualHilbertTrunc v r f x) z (actualHilbertTrunc v s f x)
      rw [dist_comm z (actualHilbertTrunc v s f x)] at H3
      linarith [hDist r hr.1,hDist s hs.1]
  exact CompleteSpace.complete Hc

/-- Actual L¹ principal value from the scalar classical weak maximal
truncation estimate and already-proved L² convergence. The proof uses
bounded-amplitude L² approximants, weak convergence in measure, an a.e.
subsequence and complete Cauchy real-radius limits. -/
theorem actualHilbertPV_exists_L1_from_weak {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    ∀ᵐ x : DVec n ∂volume,∃ z,HasActualHilbertPV v f x z := by
  obtain ⟨ns,hns,hApp⟩ := (actualHilbertStar_tail_tendsto_measure v hv hW hf hL).exists_seq_tendsto_ae
  let U (j : ℕ) := actualSplitHigh f ((ns j:ℝ)+1)
  let G (j : ℕ) := actualSplitLow f ((ns j:ℝ)+1)
  have hU (j : ℕ) : actualInputLp 1 (U j)<⊤ := (actualSplitHigh_L1_le f _).trans_lt hL
  have hG (j : ℕ) : actualInputLp 2 (G j)<⊤ :=
    actualSplitLow_L2_finite f (p:=1) (by norm_num) (by norm_num) (by positivity) hL
  have hMG (j : ℕ) : Measurable (G j) := actualSplitLow_measurable hf _
  have hGL (j : ℕ) : MemLp (G j) 2 volume := ⟨(hMG j).aestronglyMeasurable,by rw [← actualInputLp_two_eLpNorm]; exact hG j⟩
  filter_upwards [hApp,actualAllTails_ae_all_p v hv hf (p:=1) le_rfl (by norm_num) hL,
    ae_all_iff.mpr (fun j=>actualAllTails_ae_all_p v hv (hMG j) (p:=2) (by norm_num) le_rfl (hG j)),
    ae_all_iff.mpr (fun j=>actualHilbertPV_exists_measurable_L2 v hv (hMG j) (hGL j))] with x hx hF hGx hZ
  apply actualPV_from_uniform_approx v f x G U hx (fun j=>⟨_,hZ j⟩)
  intro j r hr
  have H := actualHilbertTrunc_sub_all_tails v x hF (hGx j) hr
  have He : f-G j=U j := by
    have := actualSplit_add f ((ns j:ℝ)+1)
    change U j+G j=f at this
    rw [← this,add_sub_cancel_right]
  rw [He] at H
  exact H

/-- All p between one and two, with the exact original PV definition
and arbitrary measurable raw inputs. -/
theorem actualHilbertPV_exists_all_p_from_weak {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2)
    (hL : actualInputLp p f<⊤) : ∀ᵐ x : DVec n ∂volume,∃ z,HasActualHilbertPV v f x z := by
  rcases hp.eq_or_lt with rfl|hp
  · exact actualHilbertPV_exists_L1_from_weak v hv hW hf hL
  rcases hp2.eq_or_lt with rfl|hp2
  · have hL' : MemLp f 2 volume := ⟨hf.aestronglyMeasurable,by rwa [← actualInputLp_two_eLpNorm]⟩
    filter_upwards [actualHilbertPV_exists_measurable_L2 v hv hf hL'] with x hx
    exact ⟨_,hx⟩
  let U := actualSplitHigh f 1
  let G := actualSplitLow f 1
  have hU := actualSplitHigh_L1_finite f hp zero_lt_one hL
  have hG := actualSplitLow_L2_finite f (by linarith) hp2 zero_lt_one hL
  have hMU := actualSplitHigh_measurable hf 1
  have hMG := actualSplitLow_measurable hf 1
  have hGL : MemLp G 2 volume := ⟨hMG.aestronglyMeasurable,by rwa [← actualInputLp_two_eLpNorm]⟩
  filter_upwards [actualHilbertPV_exists_L1_from_weak v hv hW hMU hU,
    actualHilbertPV_exists_measurable_L2 v hv hMG hGL,
    actualAllTails_ae_all_p v hv hMU (p:=1) le_rfl (by norm_num) hU,
    actualAllTails_ae_all_p v hv hMG (p:=2) (by norm_num) le_rfl hG] with x hx hy hUx hGx
  obtain ⟨z,hz⟩ := hx
  have H := hz.add hy
  refine ⟨_,H.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with r hr
  have H' := actualHilbertTrunc_add_all_tails v x hUx hGx hr
  change actualHilbertTrunc v r (actualSplitHigh f 1+actualSplitLow f 1) x=_ at H'
  rw [actualSplit_add] at H'
  exact H'.symm

/-- All clauses of the actual paper Theorem 1.1: PV existence for all
1<=p<=2, both matching strong bounds for 1<p<=2 and both matching weak
(1,1) bounds, all labels and arbitrary directions/radii. Conditional on
the four explicit classical external ingredients in the original proof. -/
theorem paper_line_theorem_from_external_ingredients
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne) : PaperLineTheorem := by
  have hL2 := paper_line_L2_upper_from_external_theorems P χ hKatz hGeom hDPP
  have hUpper := paper_all_lines_all_p_upper_from_L2_scalar hL2 hW
  obtain ⟨Cw,hCw,hWeak⟩ := paper_hilbertStar_weak_upper_from_scalar hW
  intro n hn
  refine ⟨?_,?_,?_⟩
  · intro v hv f hf p hp hp2 hL
    exact actualHilbertPV_exists_all_p_from_weak v hv hW hf hp hp2 hL
  · intro k p hp hp2
    obtain ⟨c,hc,hcL⟩ := paper_line_strong_lower n hn k p hp hp2
    obtain ⟨C,hC,hCL⟩ := hUpper n hn k p hp hp2
    refine ⟨c,C,hc,hC,?_⟩
    intro N hN
    exact ⟨hCL N hN,hcL N hN⟩
  · intro k
    obtain ⟨c,hc,hLower⟩ := paper_line_weak_lower n hn k
    cases k
    case positive =>
      refine ⟨c,10,hc,by norm_num,?_⟩
      intro N hN
      exact ⟨(fun V hV f hf _=>paper_line_positive_weak_upper n N V hV f hf),hLower N hN⟩
    case Hilbert =>
      refine ⟨c,Cw,hc,hCw,?_⟩
      intro N hN
      exact ⟨(fun V hV f hf hL=>(actualWeakL1_mono (actualFiniteHilbert_le_star V f)).trans (hWeak n N V hV f hf hL)),hLower N hN⟩
    case HilbertStar =>
      exact ⟨c,Cw,hc,hCw,fun N hN=>⟨hWeak n N,hLower N hN⟩⟩

end
end R411
