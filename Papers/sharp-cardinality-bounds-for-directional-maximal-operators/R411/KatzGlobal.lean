import R411.KatzRecursive
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma katzDepth_log (q : ℝ) (hq : 1≤q) :
    ∃ J : ℕ,q≤(2:ℝ)^J ∧ (J:ℝ)+1≤(3/Real.log 2)*Real.log (2+q) := by
  have hEx : ∃ j : ℕ,q≤(2:ℝ)^j := by
    obtain ⟨j,h⟩ := pow_unbounded_of_one_lt q (show 1<(2:ℝ) by norm_num)
    exact ⟨j,h.le⟩
  let J := Nat.find hEx
  have hJ := Nat.find_spec hEx
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2≤Real.log (2+q) := Real.log_le_log (by norm_num) (by linarith)
  have hqL : Real.log q≤Real.log (2+q) := Real.log_le_log (by linarith) (by linarith)
  refine ⟨J,hJ,?_⟩
  by_cases h0 : J=0
  · rw [h0,Nat.cast_zero,zero_add]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hl).mpr (by linarith)
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin := lt_of_not_ge (Nat.find_min hEx (show k<J by omega))
    have hlog := Real.log_lt_log (show 0<(2:ℝ)^k by positivity) hmin
    rw [Real.log_pow] at hlog
    rw [hk,Nat.cast_succ,div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    nlinarith

def ActualKatzSmoothChart (P : ActualPositiveBandlimitedKernel) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (y : Q→DVec 1),(∀ a j,|y a j|≤1)→∀ u : ActualL2 2,
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol false P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*Real.log (2+q))*ENNReal.ofReal ‖u‖

theorem actualKatzSmoothChart_proved (P : ActualPositiveBandlimitedKernel) : ActualKatzSmoothChart P := by
  obtain ⟨C,hC,hB⟩ := katzPosMax_log_depth P
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*(3/Real.log 2),by positivity,?_⟩
  intro Q instQ q hq hc y hy u
  let S := Finset.univ.image (fun a : Q=>y a 0)
  have hS : (S.card:ℝ)≤q := (by exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ) : _≤(Fintype.card Q:ℝ)).trans hc
  have hSbound (t : ℝ) (ht : t∈S) : |t|≤1 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact hy a 0
  have H : actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol false P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
      actualOutputLp 2 (katzPosMax P S u) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro p
    let p' : S×PositiveRational := (⟨y p.1 0,by exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,rfl⟩⟩,p.2)
    have H' := le_iSup (fun p : S×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)) u x‖ₑ) p'
    simpa [p',katzSlopeVec_eq,actualSmoothKindSymbol] using H'
  obtain ⟨J,hJ,hJ'⟩ := katzDepth_log q hq
  have hcJ : S.card≤2^J := by exact_mod_cast hS.trans hJ
  refine H.trans ((hB J S hcJ hSbound u).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hJ' hC.le

def ActualKatzSmoothGlobal (P : ActualPositiveBandlimitedKernel) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (v : Q→DVec 2),(∀ a,v a≠0)→∀ u : ActualL2 2,
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*Real.log (2+q))*ENNReal.ofReal ‖u‖

theorem actualKatzSmoothGlobal_proved (P : ActualPositiveBandlimitedKernel) : ActualKatzSmoothGlobal P := by
  obtain ⟨C,hC,hBound⟩ := actualKatzSmoothChart_proved P
  refine ⟨Real.sqrt 2*C,by positivity,?_⟩
  intro Q instQ q hq hc v hv u
  have H (a : Q) := actualChartNormalize_exists (d:=1) (v a) (hv a)
  choose group c hc₀ y hy heq using H
  let K := C*Real.log (2+q)
  have hK : 0≤K := mul_nonneg hC.le (Real.log_nonneg (by linarith))
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)
  have hLocal (i : Fin 2) (w : ActualL2 2) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let Q' := {a : Q //group a=i}
    let T (p : Q'×PositiveRational) :=
      actualSmoothKindSymbol false P (actualChartDirection (y p.1.val)) (|c p.1.val| *(p.2.val:ℝ))
    have hcNat : Fintype.card Q'≤Fintype.card Q := Fintype.card_subtype_le _
    have hc' : (Fintype.card Q':ℝ)≤q := (show (Fintype.card Q':ℝ)≤Fintype.card Q by exact_mod_cast hcNat).trans hc
    have hT (z : ActualL2 2) :
      actualOutputLp 2 (actualFamilyMax (fun p=>actualFourierMultiplier (T p) z))≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      actualSmoothKind_arbitrary_radii_from_rat P false (fun a : Q'=>actualChartDirection (y a.val))
        (fun a=>actualChartDirection_nonzero _) z (fun p=>|c p.1.val| *(p.2.val:ℝ))
        (fun p=>mul_pos (abs_pos.mpr (hc₀ p.1.val)) (by exact_mod_cast p.2.property)) _
        (hBound q hq hc' (fun a=>y a.val) (fun a=>hy a.val) z)
    let U (p : Q'×PositiveRational) := actualPulledSymbol (actualChartSwap i) (T p)
    have hU := actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hT w
    let f (p : {p : Q×PositiveRational //group p.1=i}) : Q'×PositiveRational := (⟨p.val.1,p.property⟩,p.val.2)
    have hSym (p : {p : Q×PositiveRational //group p.1=i}) :
      ∀ ξ,(m p.val).m ξ=(U (f p)).m ξ := by
      intro ξ
      have hv' : actualChartSwap i (v p.val.1)=c p.val.1•actualChartDirection (y p.val.1) := by
        simpa only [p.property] using heq p.val.1
      have hInner : inner ℝ ξ (v p.val.1)=inner ℝ (actualChartSwap i ξ)
          (c p.val.1•actualChartDirection (y p.val.1)) := by
        rw [← hv',actualChartSwap_inner]
      have H₀ : (actualSmoothKindSymbol false P (v p.val.1) (p.val.2.val:ℝ)).m ξ=
          (actualSmoothKindSymbol false P (c p.val.1•actualChartDirection (y p.val.1)) (p.val.2.val:ℝ)).m (actualChartSwap i ξ) := by
        change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
        rw [hInner]
      unfold m U T f
      rw [H₀]
      simpa using actualSmoothKind_scale_symbol P false (actualChartDirection (y p.val.1)) (c p.val.1) (p.val.2.val:ℝ)
        (hc₀ p.val.1) (actualChartSwap i ξ)
    have hMul (p : {p : Q×PositiveRational //group p.1=i}) :
        actualFourierMultiplier (m p.val) w=actualFourierMultiplier (U (f p)) w :=
      actualFourierMultiplier_congr (hSym p) w
    simp_rw [hMul]
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hU
    apply iSup_le
    intro p
    exact le_iSup (fun p : Q'×PositiveRational=>‖actualFourierMultiplier (U p) w x‖ₑ) (f p)
  have H := actualCountableFamily_union_L2 (fun p : Q×PositiveRational=>group p.1) m K hK hLocal u
  convert H using 2
  rw [Fintype.card_fin]
  unfold K
  congr 1
  ring

/-- Fully internal actual planar Katz O(log(2+N)) positive line maximal
estimate, using a finite rank bisection of actual slopes and disjoint
frequency crossing sectors. Every input is the actual completed L². -/
theorem actualKatzPlanarBound_proved : ActualKatzPlanarBound := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨A,hA,hG⟩ := actualKatzSmoothGlobal_proved P
  obtain ⟨B,hB,hRec⟩ := actualLabelLineMax_smooth_receiver P
  refine ⟨B*A,by positivity,?_⟩
  intro M hM Q instQ hc v hv u
  refine (hRec v hv u).trans (mul_le_mul_left' (hG M hM hc v hv (actualMagnitudeLp u)) _ |>.trans_eq ?_)
  rw [actualMagnitudeLp_norm,← mul_assoc,← ENNReal.ofReal_mul hB.le]
  congr 1
  ring

theorem paper_R411_main_from_three_ingredients
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems :=
  paper_R411_main_from_four_ingredients actualKatzPlanarBound_proved hGeom hW hHonzik

end
end R411
