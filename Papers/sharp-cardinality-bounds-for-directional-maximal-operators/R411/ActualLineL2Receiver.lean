import R411.SmoothGlobalReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualOutputLp_two_mono_ae {n : ℕ} {f g : DVec n→ℝ≥0∞} (h : f≤ᵐ[volume]g) :
    actualOutputLp 2 f≤actualOutputLp 2 g := by
  unfold actualOutputLp
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun x hx=>ENNReal.rpow_le_rpow hx (by norm_num))) (by norm_num)

lemma actualOutputLp_two_const_mul {n : ℕ} (c : ℝ≥0∞) (hc : c≠⊤) (g : DVec n→ℝ≥0∞) :
    actualOutputLp 2 (fun x=>c*g x)=c*actualOutputLp 2 g := by
  unfold actualOutputLp
  simp_rw [ENNReal.rpow_ofNat,mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
  norm_num

lemma actualOutputLp_two_add {n : ℕ} {f g : DVec n→ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    actualOutputLp 2 (fun x=>f x+g x)≤actualOutputLp 2 f+actualOutputLp 2 g :=
  ENNReal.lintegral_Lp_add_le hf hg (by norm_num)

def actualLabelLineMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,actualLineMax (v a) f x

def actualLabelHilbertMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,‖actualHilbertPV (v a) f x‖ₑ

def actualLabelHilbertTruncMax {n : ℕ} {Q : Type*} (v : Q→DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q,actualHilbertMaxTrunc (v a) f x

lemma actualMagnitudeInput_memLp {n : ℕ} (u : ActualL2 n) :
    MemLp (actualMagnitudeInput u) 2 volume := (Lp.memLp u).norm.ofReal

def actualMagnitudeLp {n : ℕ} (u : ActualL2 n) : ActualL2 n :=
  (actualMagnitudeInput_memLp u).toLp (actualMagnitudeInput u)

lemma actualMagnitudeLp_norm {n : ℕ} (u : ActualL2 n) : ‖actualMagnitudeLp u‖=‖u‖ := by
  rw [actualMagnitudeLp,Lp.norm_toLp,Lp.norm_def]
  congr 1
  apply le_antisymm
  · exact eLpNorm_mono (fun x=>by rw [actualMagnitudeInput,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])
  · exact eLpNorm_mono (fun x=>by rw [actualMagnitudeInput,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])

lemma actualSmoothPhysicalMax_congr_ae {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f g : DInput n} (hf : Measurable f) (hg : Measurable g) (he : f=ᵐ[volume]g) :
    actualSmoothPhysicalMax P v f=ᵐ[volume]actualSmoothPhysicalMax P v g := by
  filter_upwards [ae_line_congr v hf hg he] with x hx
  unfold actualSmoothPhysicalMax
  congr 1
  funext r
  congr 1
  unfold actualLineConv
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

/-- The actual positive line maximum of each L² input is controlled by
the true maximum of the completed smooth multipliers on its absolute
value, uniformly over every finite/countable labelled direction family. -/
theorem actualLabelLineMax_smooth_receiver (P : ActualPositiveBandlimitedKernel) :
    ∃ c : ℝ,0<c ∧ ∀ {n : ℕ} {Q : Type*} [Countable Q] (v : Q→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n),
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal c*
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u))) := by
  obtain ⟨c,hc,hC⟩ := actualSmoothPhysicalMax_lower P
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro n Q instQ v hv u
  let F := actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u))
  have hf : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hg : Measurable (actualMagnitudeInput u) := Complex.continuous_ofReal.measurable.comp hf.norm
  have huabs : Measurable (actualMagnitudeLp u : DVec n→ℂ) := (Lp.stronglyMeasurable (actualMagnitudeLp u)).measurable
  have hpt (a : Q) : ∀ᵐ x : DVec n ∂volume,ENNReal.ofReal c*actualLineMax (v a) u x≤F x := by
    filter_upwards [lineFiber_memLp_ae (v a) (hv a) hf (Lp.memLp u),
      actualSmoothPhysicalMax_congr_ae P (v a) huabs hg (actualMagnitudeInput_memLp u).coeFn_toLp,
      actualSmoothPhysicalMax_eq_multiplierRat_ae P (v a) (hv a) (actualMagnitudeLp u)] with x hx h1 h2
    have H := hC (v a) u x hx
    rw [← h1,h2] at H
    refine H.trans ?_
    unfold actualFamilyMax F
    apply iSup_le
    intro q
    exact le_iSup (fun p : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) (actualMagnitudeLp u) x‖ₑ) (a,q)
  have Hpt : ∀ᵐ x : DVec n ∂volume,actualLabelLineMax v u x≤ENNReal.ofReal c⁻¹*F x := by
    filter_upwards [ae_all_iff.mpr hpt] with x hx
    unfold actualLabelLineMax
    apply iSup_le
    intro a
    have HH := mul_le_mul_left' (hx a) (ENNReal.ofReal c⁻¹)
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul] at HH
    exact HH
  exact (actualOutputLp_two_mono_ae Hpt).trans_eq (actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top F)


/-- Actual labelled H* family dominated by true smooth-Hilbert and
positive families. The summation is performed only in L², not weak L¹. -/
theorem actualLabelHilbertTruncMax_smooth_receiver {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {Q : Type*} [Countable Q] (v : Q→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n),
      actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u))+
        ENNReal.ofReal K*actualOutputLp 2 (actualLabelLineMax v u) := by
  obtain ⟨K,hK,hB⟩ := actualHilbertMaxTrunc_smooth_comparison (n:=n) P
  refine ⟨K,hK,?_⟩
  intro Q instQ v hv u
  let F := actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u)
  let M := actualLabelLineMax v u
  have hpt : ∀ᵐ x : DVec n ∂volume,actualLabelHilbertTruncMax v u x≤F x+ENNReal.ofReal K*M x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>hB (v a) (hv a) u)] with x hx
    unfold actualLabelHilbertTruncMax
    apply iSup_le
    intro a
    refine (hx a).trans (add_le_add ?_ (mul_le_mul_left' ?_ _))
    · unfold actualFamilyMax F
      apply iSup_le
      intro q
      exact le_iSup (fun p : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol true P (v p.1) (p.2.val:ℝ)) u x‖ₑ) (a,q)
    · exact le_iSup (fun a : Q=>actualLineMax (v a) u x) a
  have hF : Measurable F := actualFamilyMax_measurable _
  have hM : Measurable M := Measurable.iSup (fun a=>actualLineMax_measurable (v a) (Lp.stronglyMeasurable u).measurable)
  refine (actualOutputLp_two_mono_ae hpt).trans ?_
  have H := actualOutputLp_two_add (g:=fun x=>ENNReal.ofReal K*M x) hF.aemeasurable (measurable_const.mul hM).aemeasurable
  rw [actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top M] at H
  exact H

lemma actualLabelHilbertMax_le_trunc_ae {n : ℕ} {Q : Type*} [Countable Q]
    (v : Q→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n) :
    actualLabelHilbertMax v u≤ᵐ[volume]actualLabelHilbertTruncMax v u := by
  filter_upwards [ae_all_iff.mpr (fun a : Q=>actualHilbertPV_exists_all_L2 (v a) (hv a) u),
    ae_all_iff.mpr (fun a : Q=>actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u)] with x hx hPV
  unfold actualLabelHilbertMax actualLabelHilbertTruncMax
  apply iSup_le
  intro a
  have H : ‖actualHilbertPV (v a) u x‖ₑ≤actualHilbertMaxTrunc (v a) u x := by
    rw [hPV a]
    have hLim := (hx a).enorm
    refine le_of_tendsto hLim ?_
    have he : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),0<r := self_mem_nhdsWithin
    filter_upwards [he] with r hr
    exact le_iSup (fun s : {s : ℝ //0<s}=>‖actualHilbertTrunc (v a) s.val u x‖ₑ) ⟨r,hr⟩
  exact H.trans (le_iSup (fun b : Q=>actualHilbertMaxTrunc (v b) u x) a)

/-- Joint exact sharp L² cardinality power for the three genuine physical
line operators, from the actual all-direction positive and smooth-Hilbert
receiver. All dimension and cardinality parameters are retained. -/
theorem actualLineLabel_L2_from_smooth_global {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (hGlobal : ActualSmoothKindGlobalUpper P d) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
      ∀ (v : Q→DVec (d+1)),(∀ a,v a≠0)→∀ (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ ∧
      actualOutputLp 2 (actualLabelHilbertMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ ∧
      actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hG⟩ := hGlobal
  obtain ⟨c,hc,hP⟩ := actualLabelLineMax_smooth_receiver P
  obtain ⟨K,hK,hH⟩ := actualLabelHilbertTruncMax_smooth_receiver (n:=d+1) P
  let C' := C*(1+c+K*c)
  have hC' : 0<C' := by positivity
  refine ⟨C',hC',?_⟩
  intro Q instQ q hq hcq v hv u
  have hP' : actualOutputLp 2 (actualLabelLineMax v u)≤
      ENNReal.ofReal (c*C*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
    refine (hP v hv u).trans ?_
    have H := mul_le_mul_left' (hG q hq hcq v hv false (actualMagnitudeLp u)) (ENNReal.ofReal c)
    rw [actualMagnitudeLp_norm,← mul_assoc,← ENNReal.ofReal_mul hc.le] at H
    convert H using 2
    congr 1
    ring
  have hPow : 0≤q^(an (d+1)) := Real.rpow_nonneg (by linarith) _
  have hH' : actualOutputLp 2 (actualLabelHilbertTruncMax v u)≤
      ENNReal.ofReal (C'*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
    refine (hH v hv u).trans ((add_le_add (hG q hq hcq v hv true u) (mul_le_mul_left' hP' _)).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul hK.le,← add_mul,← ENNReal.ofReal_add (mul_nonneg hC.le hPow) (by positivity)]
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    unfold C'
    nlinarith [mul_nonneg (mul_nonneg hC.le hc.le) hPow]
  refine ⟨?_,(actualOutputLp_two_mono_ae (actualLabelHilbertMax_le_trunc_ae v hv u)).trans hH',hH'⟩
  refine hP'.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
  apply mul_le_mul_of_nonneg_right _ hPow
  unfold C'
  nlinarith [mul_nonneg hC.le (mul_nonneg hK.le hc.le)]


lemma actualLineMax_congr_ae {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    actualLineMax v f=ᵐ[volume]actualLineMax v g := by
  filter_upwards [ae_line_congr v hf hg h] with x hx
  unfold actualLineMax
  congr 1
  funext r
  unfold actualLineAverage
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with t ht
  rw [ht]

lemma actualInputLp_two_eLpNorm {n : ℕ} (f : DInput n) : actualInputLp 2 f=eLpNorm f 2 volume := by
  rw [actualInputLp,actualOutputLp,eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp

lemma actualInputLp_two_ofLp {n : ℕ} {f : DInput n} (hL : MemLp f 2 volume) :
    actualInputLp 2 f=ENNReal.ofReal ‖hL.toLp f‖ := by
  rw [actualInputLp_two_eLpNorm,Lp.norm_toLp,ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne]

/-- The exact original line upper statement at p=2 (all raw measurable
L² inputs, finite nonzero direction sets, all-radius definitions). -/
def PaperLineL2Upper : Prop :=
  ∀ n : ℕ,3≤n→ ∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
      ∀ V : Finset (DVec n),AdmissibleDirections V N→ ∀ f : DInput n,Measurable f→actualInputLp 2 f<⊤→
      ∀ k : DirectionalKind,actualOutputLp 2 (actualFiniteMax k V f)≤
        ENNReal.ofReal (C*(N:ℝ)^(an n))*actualInputLp 2 f

/-- Exact original all-input p=2 upper branch follows from the proved
joint chart analytic receiver via global normalized-chart estimates.
No restriction to actual L² quotient representatives is left. -/
theorem paper_line_L2_upper_from_chart (P : ActualPositiveBandlimitedKernel)
    (hChart : ∀ d : ℕ,2≤d→ActualSmoothKindChartUpper P d) : PaperLineL2Upper := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have hd : 2≤d := by omega
  obtain ⟨C,hC,hG⟩ := actualLineLabel_L2_from_smooth_global P (actualSmoothKind_global_from_chart P (hChart d hd))
  refine ⟨C,hC,?_⟩
  intro N hN V hV f hf hfl k
  have hL : MemLp f 2 volume := ⟨hf.aestronglyMeasurable,by rw [← actualInputLp_two_eLpNorm]; exact hfl⟩
  let u : ActualL2 (d+1) := hL.toLp f
  have hu : Measurable (u:DVec (d+1)→ℂ) := (Lp.stronglyMeasurable u).measurable
  let Q := {v : DVec (d+1)//v∈V}
  let v : Q→DVec (d+1) := Subtype.val
  have hv (a : Q) : v a≠0 := hV.2 a.val a.property
  have hcard : (Fintype.card Q:ℝ)≤(N:ℝ) := by
    change (Fintype.card {v : DVec (d+1)//v∈V}:ℝ)≤_
    rw [Fintype.card_coe]
    exact_mod_cast hV.1
  have H := hG (N:ℝ) (by exact_mod_cast hN) hcard v hv u
  rw [actualInputLp_two_ofLp hL]
  cases k
  · have he : actualFiniteMax DirectionalKind.positive V f=ᵐ[volume] actualLabelLineMax v u := by
      filter_upwards [ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (v a) hu hf hL.coeFn_toLp)] with x hx
      change (⨆ a : Q,actualLineMax (v a) f x)=(⨆ a : Q,actualLineMax (v a) u x)
      simp_rw [← hx]
    exact (actualOutputLp_two_mono_ae he.le).trans H.1
  · have he (a : Q) : actualHilbertPV (v a) f=ᵐ[volume]actualHilbertPV (v a) u :=
      (actualHilbertPV_eq_sign_multiplier_measurable_L2 (v a) (hv a) hf hL).trans
        (actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u).symm
    have hE : actualFiniteMax DirectionalKind.Hilbert V f=ᵐ[volume]actualLabelHilbertMax v u := by
      filter_upwards [ae_all_iff.mpr he] with x hx
      change (⨆ a : Q,‖actualHilbertPV (v a) f x‖ₑ)=(⨆ a : Q,‖actualHilbertPV (v a) u x‖ₑ)
      simp_rw [hx]
    exact (actualOutputLp_two_mono_ae hE.le).trans H.2.1
  · have he (a : Q) : actualHilbertMaxTrunc (v a) f=ᵐ[volume]actualHilbertMaxTrunc (v a) u := by
      filter_upwards [actualHilbertTrunc_all_congr_ae (v a) hu hf hL.coeFn_toLp] with x hx
      unfold actualHilbertMaxTrunc
      simp_rw [← hx]
    have hE : actualFiniteMax DirectionalKind.HilbertStar V f=ᵐ[volume]actualLabelHilbertTruncMax v u := by
      filter_upwards [ae_all_iff.mpr he] with x hx
      change (⨆ a : Q,actualHilbertMaxTrunc (v a) f x)=(⨆ a : Q,actualHilbertMaxTrunc (v a) u x)
      simp_rw [hx]
    exact (actualOutputLp_two_mono_ae hE.le).trans H.2.2

end
end R411
