import R411.ThinLowerRatios
namespace R411
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinLowerDelta (a N : ℕ) : ℝ := if netThreshold a≤N then netDelta a N else 1/32
lemma thinLowerDelta_pos {a N : ℕ} (ha : 3≤a) (hN : 1≤N) : 0<thinLowerDelta a N := by
  unfold thinLowerDelta
  split_ifs
  · exact netDelta_pos (by omega) hN
  · norm_num
lemma thinLowerDelta_small {a N : ℕ} (ha : 3≤a) (hN : 1≤N) : thinLowerDelta a N≤1/32 := by
  unfold thinLowerDelta
  split_ifs with h
  · exact netDelta_small (by omega) hN h
  · rfl

lemma thinScaleWitness {a N : ℕ} (ha : 3≤a) (hN : 1≤N) (b : ℕ)
    {s : ℝ} (hs : 0<s) {S : Set ℝ} (hsS : s∈S) :
    ∃ V : Finset (ActualGrassmannian (1+b) (a+b)), V.card≤N ∧
      ∀ x∈thinOutputBox a b (show 0<a by omega) s,
        ENNReal.ofReal (thinAmp b*thinLowerDelta a N)≤
          actualThinMax V S (thinBoxTest a b (thinLowerDelta a N) s) x := by
  classical
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  have hd1 : δ≤1/32 := thinLowerDelta_small ha hN
  by_cases hbig : netThreshold a≤N
  · have hδ : δ=netDelta a N := if_pos hbig
    obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net (show 1≤a by omega) hd (by linarith : δ≤1)
    have hc : V.card≤N := by
      have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      rw [hδ,netDelta_pow (by omega : 2≤a) hN] at hcard
      have H := mul_le_mul_of_nonneg_right hcard hN0.le
      rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
      have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_right (netConst_pos (show 1≤a by omega))).mp (by simpa [netConst,mul_comm] using H)
      exact_mod_cast Hreal
    let planes : Finset (ActualGrassmannian (1+b) (a+b)) := V.attach.image (fun v : {v // v∈V}=>actualLinePlusPlane (b:=b) v.val (hV.1 v.val v.property))
    have hplanes : planes.card≤N := (Finset.card_image_le.trans_eq Finset.card_attach).trans hc
    refine ⟨planes,hplanes,?_⟩
    intro x hx
    obtain ⟨hx0,hx1⟩ := thinOutput_norm (show 0<a by omega) hs hx
    have hp : 0<‖eucPre x‖ := by linarith
    have hw : ‖‖eucPre x‖⁻¹•(-eucPre x)‖=1 := by
      rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
    obtain ⟨v,hv,hnear⟩ := hcover _ hw
    have hnear' : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
    let W := actualLinePlusPlane (b:=b) v (hV.1 v hv)
    have hW : W∈planes := Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩
    have H := actualThinBox_pointwise (show 0<a by omega) hs hd hd1 hx (hV.1 v hv) hnear'
    change _≤actualThinMax planes S (thinBoxTest a b δ s) x
    exact H.trans ((le_iSup (fun r : S=>actualThinAverage W r.val (thinBoxTest a b δ s) x) ⟨s,hsS⟩).trans
      (le_iSup (fun W : {W // W∈planes}=>⨆ r : S,actualThinAverage W.val r.val (thinBoxTest a b δ s) x) ⟨W,hW⟩))
  · have hδ : δ=1/32 := if_neg hbig
    let v : DVec a := -EuclideanSpace.single ⟨0,by omega⟩ 1
    have hv : ‖v‖=1 := by unfold v; rw [norm_neg,EuclideanSpace.norm_single,norm_one]
    let W := actualLinePlusPlane (b:=b) v hv
    let planes : Finset (ActualGrassmannian (1+b) (a+b)) := {W}
    refine ⟨planes,by simpa [planes] using hN,?_⟩
    intro x hx
    have hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ := by
      rw [hδ]
      exact thinOutput_small_near (show 0<a by omega) hs hx
    have H := actualThinBox_pointwise (show 0<a by omega) hs hd hd1 hx hv hnear
    change _≤actualThinMax planes S (thinBoxTest a b δ s) x
    exact H.trans ((le_iSup (fun r : S=>actualThinAverage W r.val (thinBoxTest a b δ s) x) ⟨s,hsS⟩).trans
      (le_iSup (fun W : {W // W∈planes}=>⨆ r : S,actualThinAverage W.val r.val (thinBoxTest a b δ s) x) ⟨W,by simp [planes]⟩))

def thinLowerConst (a b : ℕ) (p : ℝ) : ℝ :=
  min (thinStrongBase a b p*(netConst a)^(-lineExponent a p))
      (thinStrongBase a b p*(1/32:ℝ)^(1-(a:ℝ)/p)/(netThreshold a)^(lineExponent a p))
lemma thinLowerConst_pos {a : ℕ} (ha : 3≤a) (b : ℕ) (p : ℝ) : 0<thinLowerConst a b p := by
  unfold thinLowerConst
  refine lt_min (mul_pos (thinStrongBase_pos (by omega) b p) (Real.rpow_pos_of_pos (netConst_pos (by omega)) _)) ?_
  exact div_pos (mul_pos (thinStrongBase_pos (by omega) b p) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)

lemma thinLowerConst_scaling {a N : ℕ} (ha : 3≤a) (hN : 1≤N) (b : ℕ)
    {p : ℝ} (hp : 1≤p) (hp2 : p≤2) :
    thinLowerConst a b p*(N:ℝ)^(lineExponent a p) ≤
      thinStrongBase a b p*(thinLowerDelta a N)^(1-(a:ℝ)/p) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold thinLowerDelta
  split_ifs with hbig
  · rw [netDelta_scaling (by omega : 2≤a) hN p]
    unfold thinLowerConst
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hN0.le _)).trans_eq (by ring)
  · have he : 0≤lineExponent a p := by
      have ha' : (3:ℝ)≤a := by exact_mod_cast ha
      unfold lineExponent
      refine div_nonneg ?_ (by linarith)
      have H : 1≤(a:ℝ)/p := (le_div_iff₀ (by linarith : 0<p)).mpr (by linarith)
      nlinarith
    have HN : (N:ℝ)^(lineExponent a p)≤(netThreshold a)^(lineExponent a p) :=
      Real.rpow_le_rpow hN0.le (lt_of_not_ge hbig).le he
    unfold thinLowerConst
    exact (mul_le_mul (min_le_right _ _) HN (Real.rpow_nonneg hN0.le _)
      (div_nonneg (mul_nonneg (thinStrongBase_pos (by omega : 0<a) b p).le (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))

theorem thin_strong_lower_fixed {a : ℕ} (ha : 3≤a) (b : ℕ) (p : ℝ) (hp : 1<p) (hp2 : p≤2) :
    ∃ c : ℝ, 0<c ∧ ∀ N : ℕ,1 ≤ N → ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian (1+b) (a+b)),V.card≤N ∧
        ∃ f : DInput (a+b),Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(lineExponent a p))*actualInputLp p f≤actualOutputLp p (actualThinMax V S f) := by
  refine ⟨thinLowerConst a b p,thinLowerConst_pos ha b p,?_⟩
  intro N hN S hS hSpos
  obtain ⟨s,hs⟩ := hS
  have hspos : 0<s := hSpos hs
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  obtain ⟨V,hV,hlevel⟩ := thinScaleWitness ha hN b hspos hs
  let f := thinBoxTest a b δ s
  obtain ⟨hfpos,hffin⟩ := thinBoxTest_nonzero_finite a b hd hspos (by linarith : 0<p)
  refine ⟨V,hV,f,measurable_const.indicator (eucBox_measurable _ _),hfpos,hffin,?_⟩
  have H := (thinRatio_from_level (show 0<a by omega) b hd hspos (by linarith : 0<p) (actualThinMax V S f) hlevel).1
  exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (thinLowerConst_scaling ha hN b hp.le hp2)) _).trans H

theorem thin_weak_lower_fixed {a : ℕ} (ha : 3≤a) (b : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ N : ℕ,1 ≤ N → ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian (1+b) (a+b)),V.card≤N ∧
        ∃ f : DInput (a+b),Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f) := by
  refine ⟨thinLowerConst a b 1/2,div_pos (thinLowerConst_pos ha b 1) (by norm_num),?_⟩
  intro N hN S hS hSpos
  obtain ⟨s,hs⟩ := hS
  have hspos : 0<s := hSpos hs
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  obtain ⟨V,hV,hlevel⟩ := thinScaleWitness ha hN b hspos hs
  let f := thinBoxTest a b δ s
  obtain ⟨hfpos,hffin⟩ := thinBoxTest_nonzero_finite a b hd hspos (by norm_num : 0<(1:ℝ))
  refine ⟨V,hV,f,measurable_const.indicator (eucBox_measurable _ _),hfpos,hffin,?_⟩
  have H := (thinRatio_from_level (show 0<a by omega) b hd hspos (by norm_num : 0<(1:ℝ)) (actualThinMax V S f) hlevel).2
  have HL := thinLowerConst_scaling ha hN b (p:=1) (by norm_num) (by norm_num)
  rw [lineExponent_one (by omega : 2≤a),Real.rpow_one,div_one] at HL
  have H' : thinLowerConst a b 1/2*(N:ℝ)≤thinStrongBase a b 1/2*δ^(1-(a:ℝ)) := by
    calc
      _ = thinLowerConst a b 1*(N:ℝ)/2 := by ring
      _ ≤ thinStrongBase a b 1*δ^(1-(a:ℝ))/2 := div_le_div_of_nonneg_right HL (by norm_num)
      _ = _ := by ring
  exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal H') _).trans H

/-- Actual full sharp strong lower branch of paper Theorem 1.3,
including every prescribed nonempty subset of positive scales. -/
theorem paper_thin_strong_lower : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ∀ p : ℝ,1 < p → p ≤ 2 → 
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1 ≤ N → ∀ S:Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(((m-k+1:ℕ)/p-1)/(m-k:ℕ)))*actualInputLp p f≤
          actualOutputLp p (actualThinMax V S f) := by
  intro m k hk hm p hp hp2
  let a := m-k+1
  let b := k-1
  have ha : 3≤a := by omega
  have Hm : m=a+b := by omega
  have Hk : k=1+b := by omega
  rw [Hm,Hk]
  rw [show a+b-(1+b)+1=a by omega,show a+b-(1+b)=a-1 by omega,Nat.cast_sub (by omega : 1≤a)]
  simpa [lineExponent] using thin_strong_lower_fixed ha b p hp hp2

/-- Actual full sharp weak lower branch of paper Theorem 1.3. Together with
paper_thin_weak_upper this closes the entirety of its weak endpoint. -/
theorem paper_thin_weak_lower : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → 
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1 ≤ N → ∀ S:Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f) := by
  intro m k hk hm
  let a := m-k+1
  let b := k-1
  have ha : 3≤a := by omega
  have Hm : m=a+b := by omega
  have Hk : k=1+b := by omega
  rw [Hm,Hk]
  exact thin_weak_lower_fixed ha b

/-- Entire weak endpoint clause of the actual Theorem 1.3, both bounds and
constants uniform over all N and all nonempty positive scale sets. -/
theorem paper_thin_weak_sharp : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m →
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ N : ℕ,1 ≤ N →
      ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 →
      (∀ V : Finset (ActualGrassmannian k m),V.card≤N →
        ∀ f : DInput m,Measurable f → actualInputLp 1 f<⊤ →
          actualWeakL1 (actualThinMax V S f)≤ENNReal.ofReal (C*N)*actualInputLp 1 f) ∧
      (∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f)) := by
  intro m k hk hm
  obtain ⟨c,hc,hL⟩ := paper_thin_weak_lower m k hk hm
  refine ⟨c,(10:ℝ)^k,hc,by positivity,?_⟩
  intro N hN S hS hSpos
  exact ⟨fun V hV f hf _=>paper_thin_weak_upper k m N (by omega) V hV S hSpos f hf,hL N hN S hS hSpos⟩

/-- Entire weak endpoint clause for the positive line family in Theorem 1.1. -/
theorem paper_line_positive_weak_sharp : ∀ n : ℕ,3 ≤ n →
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ N : ℕ,1 ≤ N →
      (∀ V : Finset (DVec n),AdmissibleDirections V N →
        ∀ f : DInput n,Measurable f → actualInputLp 1 f<⊤ →
          actualWeakL1 (actualFiniteMax .positive V f)≤ENNReal.ofReal (C*N)*actualInputLp 1 f) ∧
      (∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualFiniteMax .positive V f)) := by
  intro n hn
  obtain ⟨c,hc,hL⟩ := paper_line_weak_lower n hn DirectionalKind.positive
  refine ⟨c,10,hc,by norm_num,?_⟩
  intro N hN
  exact ⟨fun V hV f hf _=>paper_line_positive_weak_upper n N V hV f hf,hL N hN⟩

end
end R411
