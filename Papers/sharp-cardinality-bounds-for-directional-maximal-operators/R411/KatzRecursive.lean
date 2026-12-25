import R411.KatzCell
import R411.KatzPartition
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

def katzPosMax (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (u : ActualL2 2) : DVec 2→ℝ≥0∞ :=
  actualFamilyMax (fun p : S×PositiveRational=>actualFourierMultiplier
    (actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)) u)

lemma katzPosMax_measurable (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (u : ActualL2 2) :
    Measurable (katzPosMax P S u) := actualFamilyMax_measurable _

lemma katzProjection_pair_energy {A B : Set (DVec 2)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) (u : ActualL2 2) :
    ‖actualFourierProjection A hA u‖^2+‖actualFourierProjection B hB u‖^2≤‖u‖^2 := by
  let V : Bool→Set (DVec 2) := fun i=>if i then A else B
  have hV (i : Bool) : MeasurableSet (V i) := by cases i <;> simp [V,hA,hB]
  have hc (ξ : DVec 2) : (Finset.univ.filter fun i : Bool=>ξ∈V i).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    cases i <;> cases j <;> simp_all [V,Set.disjoint_left.mp hd]
  have H := actual_physical_path_level_energy V hV (fun i=>[i]) (fun i=>by simp) u 1 hc
  simpa [Fintype.sum_bool,actualFourierPath,V] using H

lemma katzOutputMax_square {f g : DVec 2→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (actualOutputLp 2 (fun x=>max (f x) (g x)))^2≤
      (actualOutputLp 2 f)^2+(actualOutputLp 2 g)^2 := by
  rw [actualOutputLp_two_square,actualOutputLp_two_square,actualOutputLp_two_square,← lintegral_add_left (hf.pow_const 2)]
  apply lintegral_mono
  intro x
  dsimp only
  rcases le_total (f x) (g x) with h|h
  · rw [max_eq_right h]; exact le_add_left le_rfl
  · rw [max_eq_left h]; exact le_self_add

lemma katzOutputMax_le_sum {f g : DVec 2→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    actualOutputLp 2 (fun x=>max (f x) (g x))≤actualOutputLp 2 f+actualOutputLp 2 g :=
  (actualOutputLp_two_mono (fun x=>max_le (le_self_add) (le_add_left le_rfl))).trans
    (actualOutputLp_two_add hf.aemeasurable hg.aemeasurable)

lemma katzPosMax_subadd_split (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (b : ℝ)
    (A B : ActualL2 2) (C D : ActualL2 2) (u : ActualL2 2)
    (hAB : A+B=u) (hCD : C+D=u) :
    katzPosMax P S u ≤ᵐ[volume] fun x=>
      max (katzPosMax P (S.filter fun t=>t≤b) A x) (katzPosMax P (S.filter fun t=>b<t) C x)+
      max (katzPosMax P (S.filter fun t=>t≤b) B x) (katzPosMax P (S.filter fun t=>b<t) D x) := by
  let m (p : S×PositiveRational) := actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)
  have h1 (p : S×PositiveRational) :
      ∀ᵐ x : DVec 2 ∂volume,‖actualFourierMultiplier (m p) u x‖ₑ≤
        ‖actualFourierMultiplier (m p) A x‖ₑ+‖actualFourierMultiplier (m p) B x‖ₑ := by
    rw [← hAB,actualFourierMultiplier_add]
    filter_upwards [Lp.coeFn_add (actualFourierMultiplier (m p) A) (actualFourierMultiplier (m p) B)] with x hx
    rw [hx]
    exact enorm_add_le _ _
  have h2 (p : S×PositiveRational) :
      ∀ᵐ x : DVec 2 ∂volume,‖actualFourierMultiplier (m p) u x‖ₑ≤
        ‖actualFourierMultiplier (m p) C x‖ₑ+‖actualFourierMultiplier (m p) D x‖ₑ := by
    rw [← hCD,actualFourierMultiplier_add]
    filter_upwards [Lp.coeFn_add (actualFourierMultiplier (m p) C) (actualFourierMultiplier (m p) D)] with x hx
    rw [hx]
    exact enorm_add_le _ _
  filter_upwards [ae_all_iff.mpr h1,ae_all_iff.mpr h2] with x hx1 hx2
  apply iSup_le
  intro p
  by_cases h : p.1.val≤b
  · let p' : (S.filter fun t=>t≤b)×PositiveRational := (⟨p.1.val,Finset.mem_filter.mpr ⟨p.1.property,h⟩⟩,p.2)
    have HA : ‖actualFourierMultiplier (m p) A x‖ₑ≤katzPosMax P (S.filter fun t=>t≤b) A x :=
      le_iSup (fun q : (S.filter fun t=>t≤b)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) A x‖ₑ) p'
    have HB : ‖actualFourierMultiplier (m p) B x‖ₑ≤katzPosMax P (S.filter fun t=>t≤b) B x :=
      le_iSup (fun q : (S.filter fun t=>t≤b)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) B x‖ₑ) p'
    exact (hx1 p).trans (add_le_add (HA.trans (le_max_left _ _)) (HB.trans (le_max_left _ _)))
  · let p' : (S.filter fun t=>b<t)×PositiveRational := (⟨p.1.val,Finset.mem_filter.mpr ⟨p.1.property,lt_of_not_ge h⟩⟩,p.2)
    have HC : ‖actualFourierMultiplier (m p) C x‖ₑ≤katzPosMax P (S.filter fun t=>b<t) C x :=
      le_iSup (fun q : (S.filter fun t=>b<t)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) C x‖ₑ) p'
    have HD : ‖actualFourierMultiplier (m p) D x‖ₑ≤katzPosMax P (S.filter fun t=>b<t) D x :=
      le_iSup (fun q : (S.filter fun t=>b<t)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) D x‖ₑ) p'
    exact (hx2 p).trans (add_le_add (HC.trans (le_max_right _ _)) (HD.trans (le_max_right _ _)))

theorem katzPosMax_log_depth (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ J : ℕ,∀ S : Finset ℝ,S.card≤2^J→(∀ x∈S,|x|≤1)→
      ∀ u : ActualL2 2,actualOutputLp 2 (katzPosMax P S u)≤ENNReal.ofReal (C*(J+1))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨A,hA,hCell⟩ := katzLocalCell_bound P
  obtain ⟨B,hB,hSingle⟩ := actualSmoothKindLabel_crude P
  let C := 2*A+B
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro J
  induction J with
  | zero =>
    intro S hc hs u
    have H := hSingle (B:=1) (fun a : S=>actualChartDirection (katzSlopeVec a.val))
      (fun a=>actualChartDirection_nonzero _) (by simpa using hc) false u
    simp [Real.sqrt_one,actualSmoothKindSymbol,katzPosMax] at H ⊢
    exact H.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)) _)
  | succ J IH =>
    intro S hc hs u
    by_cases hSmall : S.card≤2^J
    · refine (IH S hSmall hs u).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      push_cast
      linarith
    · have hhi : S.card≤2*2^J := by rw [pow_succ,mul_comm] at hc; exact hc
      obtain ⟨b,hb,hcL,hcR⟩ := katzSplit_real_finset S (2^J) (by positivity) (lt_of_not_ge hSmall) hhi
      let S₁ := S.filter fun t=>t≤b
      let S₂ := S.filter fun t=>b<t
      let P₁ := actualCrossMask (katzInterval (-1) b)
      let P₂ := actualCrossMask (katzInterval b 1)
      let g₁ := actualFourierProjection P₁ (actualCrossMask_open _).measurableSet u
      let g₂ := actualFourierProjection P₂ (actualCrossMask_open _).measurableSet u
      let h₁ := actualFourierProjection P₁ᶜ (actualCrossMask_open _).measurableSet.compl u
      let h₂ := actualFourierProjection P₂ᶜ (actualCrossMask_open _).measurableSet.compl u
      have hsum1 : g₁+h₁=u := by
        rw [show h₁=u-g₁ from actualFourierProjection_complement _ _ _]
        abel
      have hsum2 : g₂+h₂=u := by
        rw [show h₂=u-g₂ from actualFourierProjection_complement _ _ _]
        abel
      have hPenergy : ‖g₁‖^2+‖g₂‖^2≤‖u‖^2 :=
        katzProjection_pair_energy _ _ (katzCross_disjoint (-1) b 1) u
      let G₁ := katzPosMax P S₁ g₁
      let G₂ := katzPosMax P S₂ g₂
      let H₁ := katzPosMax P S₁ h₁
      let H₂ := katzPosMax P S₂ h₂
      have HG₁ := IH S₁ hcL (fun x hx=>hs x (Finset.mem_filter.mp hx).1) g₁
      have HG₂ := IH S₂ hcR (fun x hx=>hs x (Finset.mem_filter.mp hx).1) g₂
      have HH₁ : actualOutputLp 2 H₁≤ENNReal.ofReal A*ENNReal.ofReal ‖u‖ :=
        hCell (-1) b (fun x : S₁=>katzSlopeVec x.val) (fun x=>⟨(abs_le.mp (hs x.val (Finset.mem_filter.mp x.property).1)).1,(Finset.mem_filter.mp x.property).2⟩)
          (fun x=>hs x.val (Finset.mem_filter.mp x.property).1) u
      have HH₂ : actualOutputLp 2 H₂≤ENNReal.ofReal A*ENNReal.ofReal ‖u‖ :=
        hCell b 1 (fun x : S₂=>katzSlopeVec x.val) (fun x=>⟨((Finset.mem_filter.mp x.property).2).le,(abs_le.mp (hs x.val (Finset.mem_filter.mp x.property).1)).2⟩)
          (fun x=>hs x.val (Finset.mem_filter.mp x.property).1) u
      have hGmax : actualOutputLp 2 (fun x=>max (G₁ x) (G₂ x))≤ENNReal.ofReal (C*(J+1))*ENNReal.ofReal ‖u‖ := by
        have H := katzOutputMax_square (katzPosMax_measurable P S₁ g₁) (katzPosMax_measurable P S₂ g₂)
        have hCj : 0≤C*(J+1) := by positivity
        have H1 := pow_le_pow_left' HG₁ 2
        have H2 := pow_le_pow_left' HG₂ 2
        change (actualOutputLp 2 G₁)^2≤_ at H1
        change (actualOutputLp 2 G₂)^2≤_ at H2
        rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat]
        refine H.trans ((add_le_add H1 H2).trans ?_)
        simp only [mul_pow,← mul_add]
        rw [← ENNReal.ofReal_pow (norm_nonneg g₁),← ENNReal.ofReal_pow (norm_nonneg g₂),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_pow (norm_nonneg u)]
        exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hPenergy) _
      have hHmax : actualOutputLp 2 (fun x=>max (H₁ x) (H₂ x))≤
          ENNReal.ofReal (2*A)*ENNReal.ofReal ‖u‖ := by
        refine (katzOutputMax_le_sum (katzPosMax_measurable P S₁ h₁) (katzPosMax_measurable P S₂ h₂)).trans ((add_le_add HH₁ HH₂).trans_eq ?_)
        rw [← add_mul,← ENNReal.ofReal_add hA.le hA.le,show A+A=2*A by ring]
      refine (actualOutputLp_two_mono_ae (katzPosMax_subadd_split P S b g₁ h₁ g₂ h₂ u hsum1 hsum2)).trans ?_
      refine (actualOutputLp_two_add ((katzPosMax_measurable P S₁ g₁).max (katzPosMax_measurable P S₂ g₂)).aemeasurable
        ((katzPosMax_measurable P S₁ h₁).max (katzPosMax_measurable P S₂ h₂)).aemeasurable).trans ?_
      refine (add_le_add hGmax hHmax).trans ?_
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_right'
      apply ENNReal.ofReal_le_ofReal
      push_cast
      dsimp [C]
      linarith

end
end R411
