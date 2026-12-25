import R411.MikhlinSignLower
namespace R411
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 500000

lemma smoothRadialNet_pointwise {n : ℕ} {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V)
    (hcover : ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ)
    {x : DVec n} (hx : x∈radialAnnulus n) :
    ENNReal.ofReal (radialAmplitude*δ)≤actualFiniteMax .Hilbert V (smoothRadialTest n δ hd) x := by
  have hx1 : ‖x‖≤1/2 := le_of_lt (by simpa [radialAnnulus,Metric.mem_ball,dist_zero_right] using hx.1)
  have hx0 : (1/4:ℝ)≤‖x‖ := le_of_not_gt (by simpa [Metric.mem_ball,dist_zero_right] using hx.2)
  have hxpos : 0<‖x‖ := by linarith
  have hn : ‖‖x‖⁻¹•x‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ne_of_gt hxpos)]
  obtain ⟨v,hv,hnear⟩ := hcover _ hn
  have hnear' : ‖v-‖x‖⁻¹•x‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
  have H := smoothRadialHilbert_pointwise hd hd1 hx0 hx1 (hV.1 v hv) hnear'
  have HL : ENNReal.ofReal (radialAmplitude*δ)≤ENNReal.ofReal (2*δ/Real.pi) := by
    apply ENNReal.ofReal_le_ofReal
    unfold radialAmplitude
    exact (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hd.le).trans_eq (by ring)
  exact (HL.trans H).trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator .Hilbert w.val (smoothRadialTest n δ hd) x) ⟨v,hv⟩)

lemma finite_labels_cover {n N : ℕ} (V : Finset (DVec n)) (hV : AdmissibleDirections V N) (hne : V.Nonempty) :
    ∃ v : Fin N→DVec n, (∀ i,v i≠0) ∧ ∀ w∈V,∃ i,v i=w := by
  obtain ⟨w0,hw0⟩ := hne
  let e := V.equivFin
  let v : Fin N→DVec n := fun i=>if h : i.val<V.card then (e.symm ⟨i.val,h⟩).val else w0
  refine ⟨v,?_,?_⟩
  · intro i
    unfold v
    split_ifs with h
    · exact hV.2 _ (e.symm ⟨i.val,h⟩).property
    · exact hV.2 _ hw0
  · intro w hw
    let j := e ⟨w,hw⟩
    refine ⟨j.castLE hV.1,?_⟩
    unfold v
    rw [dif_pos (show (j.castLE hV.1).val<V.card from j.isLt)]
    change (e.symm j).val=w
    simp [j]

lemma actualSign_finite_receiver {n N : ℕ} (V : Finset (DVec n)) (hV : AdmissibleDirections V N)
    (v : Fin N→DVec n) (hc : ∀ w∈V,∃ i,v i=w) (f : 𝓢(DVec n,ℂ)) :
    actualOutputLp 2 (actualFiniteMax .Hilbert V f) ≤
      actualOutputLp 2 (fun x=>⨆ i : Fin N, ‖actualFourierMultiplier
        (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i)) (schwartzEmbed n f) x‖ₑ) := by
  have HE : ∀ᵐ x : DVec n ∂volume, ∀ w : {w // w∈V},
      actualHilbertPV w.val f x = actualFourierMultiplier (actualHilbertSymbol w.val) (schwartzEmbed n f) x :=
    ae_all_iff.mpr (fun w=>actualHilbertPV_eq_sign_multiplier_schwartz w.val (hV.2 w.val w.property) f)
  have H : ∀ᵐ x : DVec n ∂volume, actualFiniteMax .Hilbert V f x ≤
      ⨆ i : Fin N, ‖actualFourierMultiplier (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i))
        (schwartzEmbed n f) x‖ₑ := by
    filter_upwards [HE] with x hx
    apply iSup_le
    intro w
    rcases hc w.val w.property with ⟨i,hi⟩
    change ‖actualHilbertPV w.val f x‖ₑ≤_
    rw [hx w,← hi,← actualSign1D_symbol_eq]
    exact le_iSup (fun i : Fin N=>‖actualFourierMultiplier
      (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i)) (schwartzEmbed n f) x‖ₑ) i
  unfold actualOutputLp
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono_ae
  filter_upwards [H] with x hx
  exact ENNReal.rpow_le_rpow hx (by norm_num)

lemma smoothRadial_large_lower {n N : ℕ} (hn : 3≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
    ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
      ENNReal.ofReal (largeStrongConst n 2*(N:ℝ)^(lineExponent n 2))*ENNReal.ofReal ‖schwartzEmbed n f‖≤
        actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
  let δ := netDelta n N
  have hd : 0<δ := netDelta_pos (by omega) hN
  have hd1 : δ≤1/32 := netDelta_small (by omega) hN hbig
  obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net (show 1≤n by omega) hd (by linarith : δ≤1)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    change (V.card:ℝ)*netDelta n N^(n-1)≤(n:ℝ)*4^n at hcard
    rw [netDelta_pow (by omega : 2≤n) hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_right (netConst_pos (show 1≤n by omega))).mp (by simpa [netConst,mul_comm] using H)
    exact_mod_cast Hreal
  have hne : V.Nonempty := by
    let u : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
    have hu : ‖u‖=1 := by unfold u; rw [EuclideanSpace.norm_single,norm_one]
    obtain ⟨v,hv,_⟩ := hcover u hu
    exact ⟨v,hv⟩
  refine ⟨V,⟨hc,fun v hv=>norm_ne_zero_iff.mp (by rw [hV.1 v hv]; norm_num)⟩,hne,
    smoothRadialTest n δ hd,smoothRadial_embed_nonzero δ hd,?_⟩
  have H := actualOutput_level_strong (show 0<(2:ℝ) by norm_num) (mul_pos radialAmplitude_pos hd)
    (radialAnnulus_measurable n) (fun x hx=>smoothRadialNet_pointwise hd hd1 hV hcover hx)
  rw [volume_radialAnnulus,ENNReal.ofReal_rpow_of_nonneg (radialAnnulusVol_pos (by omega)).le (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg radialAmplitude_pos.le hd.le)] at H
  refine (mul_le_mul_left' (smoothRadial_inputLp_le δ hd) _).trans ?_
  rw [radialTest_inputLp hd (by norm_num : 0<(2:ℝ)),← ENNReal.ofReal_mul
    (mul_nonneg (largeStrongConst_pos (by omega : 2≤n) 2).le (Real.rpow_nonneg (by positivity) _))]
  rw [largeStrong_product (by omega : 2≤n) hN (by norm_num : 0<(2:ℝ))]
  exact H

lemma smoothRadial_small_lower {n N : ℕ} (hn : 3≤n) (hN : 1≤N) (hsmall : ¬netThreshold n≤N) :
    ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
    ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
      ENNReal.ofReal ((smallStrongConst n 2/(netThreshold n)^(lineExponent n 2))*(N:ℝ)^(lineExponent n 2))*
        ENNReal.ofReal ‖schwartzEmbed n f‖≤actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
  let v : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
  have hv : ‖v‖=1 := by unfold v; rw [EuclideanSpace.norm_single,norm_one]
  let V : Finset (DVec n) := {v}
  have hV : AdmissibleDirections V N := by
    refine ⟨by simpa [V] using hN,?_⟩
    intro w hw
    obtain rfl : w=v := by simpa [V] using hw
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let δ : ℝ := 1/32
  have hd : 0<δ := by norm_num [δ]
  let f := smoothRadialTest n δ hd
  let S := Metric.ball ((3/8:ℝ)•v) (1/1024)
  have hpoint : ∀ x∈S, ENNReal.ofReal (radialAmplitude/32)≤actualFiniteMax .Hilbert V f x := by
    intro x hx
    obtain ⟨hx0,hx1,hnear⟩ := smallBall_near hv hx
    have H := smoothRadialHilbert_pointwise hd (show δ≤1/32 by rfl) hx0 hx1 hv hnear
    have HL : ENNReal.ofReal (radialAmplitude/32)≤ENNReal.ofReal (2*δ/Real.pi) := by
      apply ENNReal.ofReal_le_ofReal
      unfold radialAmplitude δ
      exact (div_le_div_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
    exact (HL.trans H).trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator .Hilbert w.val f x) ⟨v,by simp [V]⟩)
  refine ⟨V,hV,by simp [V],f,smoothRadial_embed_nonzero δ hd,?_⟩
  have H := actualOutput_level_strong (show 0<(2:ℝ) by norm_num) (div_pos radialAmplitude_pos (by norm_num))
    Metric.isOpen_ball.measurableSet hpoint
  rw [smallBall_volume,ENNReal.ofReal_rpow_of_nonneg (smallBallVol_pos n).le (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg radialAmplitude_pos.le (by norm_num))] at H
  have HN : (N:ℝ)^(lineExponent n 2)≤(netThreshold n)^(lineExponent n 2) :=
    Real.rpow_le_rpow (by positivity) (lt_of_not_ge hsmall).le (lineExponent_nonneg hn (by norm_num) (by norm_num))
  have Hc : smallStrongConst n 2/(netThreshold n)^(lineExponent n 2)*(N:ℝ)^(lineExponent n 2)≤smallStrongConst n 2 :=
    (mul_le_mul_of_nonneg_left HN (div_nonneg (smallStrongConst_pos n 2).le
      (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
      (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))
  apply (mul_le_mul_right' (ENNReal.ofReal_le_ofReal Hc) _).trans
  refine (mul_le_mul_left' (smoothRadial_inputLp_le δ hd) _).trans ?_
  rw [radialTest_inputLp hd (by norm_num : 0<(2:ℝ)),← ENNReal.ofReal_mul (smallStrongConst_pos n 2).le]
  apply (ENNReal.ofReal_le_ofReal ?_).trans H
  unfold smallStrongConst δ
  rw [show (3:ℝ)*(1/32)=3/32 by ring,div_mul_cancel₀ _
    (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)))]

/-- Full sharpness half of paper Theorem 1.2 for its actual scalar symbol class,
all n≥3, all N≥1, genuine L² input and all N labels; sign normalized A=1. -/
theorem paper_mikhlin_lower : PaperMikhlinLower := by
  intro n hn
  let c := min (largeStrongConst n 2) (smallStrongConst n 2/(netThreshold n)^(lineExponent n 2))
  have hc : 0<c := lt_min (largeStrongConst_pos (by omega) _) (div_pos (smallStrongConst_pos n _) (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _))
  refine ⟨c,hc,?_⟩
  intro N hN
  have H : ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
      ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
        ENNReal.ofReal (c*(N:ℝ)^(lineExponent n 2))*ENNReal.ofReal ‖schwartzEmbed n f‖≤
          actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
    by_cases hbig : netThreshold n≤N
    · obtain ⟨V,hV,hne,f,hfz,hf⟩ := smoothRadial_large_lower hn hN hbig
      exact ⟨V,hV,hne,f,hfz,(mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _))) _).trans hf⟩
    · obtain ⟨V,hV,hne,f,hfz,hf⟩ := smoothRadial_small_lower hn hN hbig
      exact ⟨V,hV,hne,f,hfz,(mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by positivity) _))) _).trans hf⟩
  obtain ⟨V,hV,hne,f,hfz,hf⟩ := H
  obtain ⟨v,hv,hvc⟩ := finite_labels_cover V hV hne
  refine ⟨v,fun _=>actualSign1D,fun _=>actualSign1D_mikhlin n,hv,schwartzEmbed n f,hfz,?_⟩
  have Hexp : ((n:ℝ)-2)/(2*((n:ℝ)-1))=lineExponent n 2 := by
    unfold lineExponent
    have hn' : (3:ℝ)≤n := by exact_mod_cast hn
    field_simp [show (n:ℝ)-1≠0 by linarith]
  rw [Hexp]
  exact hf.trans (actualSign_finite_receiver V hV v hvc f)

end
end R411
