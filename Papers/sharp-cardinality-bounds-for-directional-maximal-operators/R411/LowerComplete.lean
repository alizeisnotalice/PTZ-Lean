import R411.LowerAllN
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def smallBallVol (n : ℕ) : ℝ := (1/1024:ℝ)^n*unitBallVol n
def smallStrongConst (n : ℕ) (p : ℝ) : ℝ :=
    (radialAmplitude/32*(smallBallVol n)^(1/p))/((3/32:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))
lemma smallBallVol_pos (n : ℕ) : 0<smallBallVol n :=
  mul_pos (pow_pos (by norm_num) _) (unitBallVol_pos n)
lemma smallStrongConst_pos (n : ℕ) (p : ℝ) : 0<smallStrongConst n p := by
  unfold smallStrongConst
  exact div_pos (mul_pos (div_pos radialAmplitude_pos (by norm_num)) (Real.rpow_pos_of_pos (smallBallVol_pos n) _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _))
lemma smallBall_volume {n : ℕ} (v : DVec n) :
    volume (Metric.ball ((3/8:ℝ) • v) (1/1024))=ENNReal.ofReal (smallBallVol n) := by
  rw [(volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/1024),finrank_euclideanSpace_fin,
    smallBallVol,unitBallVol,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (ne_of_lt measure_ball_lt_top)]
lemma smallBall_near {n : ℕ} {x v : DVec n} (hv : ‖v‖=1)
    (hx : x∈Metric.ball ((3/8:ℝ) • v) (1/1024)) :
    (1/4:ℝ)≤‖x‖ ∧ ‖x‖≤1/2 ∧ ‖v-‖x‖⁻¹ • x‖≤1/32 := by
  have hdist : ‖x-(3/8:ℝ) • v‖<1/1024 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hvn : ‖(3/8:ℝ) • v‖=3/8 := by rw [norm_smul,hv,mul_one]; norm_num
  have H := abs_norm_sub_norm_le x ((3/8:ℝ) • v)
  rw [hvn] at H
  have Hab : |‖x‖-3/8|<1/1024 := H.trans_lt hdist
  have Hleft := (abs_lt.mp Hab).1
  have Hright := (abs_lt.mp Hab).2
  have hxpos : 0<‖x‖ := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  have he : v-‖x‖⁻¹ • x=‖x‖⁻¹ • (‖x‖ • v-x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ (ne_of_gt hxpos),one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxpos.le),← div_eq_inv_mul]
  apply (div_le_iff₀ hxpos).2
  have He : ‖x‖ • v-x=(‖x‖-3/8) • v+((3/8:ℝ) • v-x) := by rw [sub_smul]; abel
  rw [He]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one,← norm_sub_rev]
  linarith

lemma singleton_radial_lower {n : ℕ} (hn : 1≤n) :
    ∃ V : Finset (DVec n),AdmissibleDirections V 1 ∧
      (∀ kind p,0<p→ENNReal.ofReal (smallStrongConst n p)*actualInputLp p (radialTest (n:=n) (1/32))≤
        actualOutputLp p (actualFiniteMax kind V (radialTest (1/32)))) ∧
      ∀ kind,ENNReal.ofReal (smallStrongConst n 1/2)*actualInputLp 1 (radialTest (n:=n) (1/32))≤
        actualWeakL1 (actualFiniteMax kind V (radialTest (1/32))) := by
  let v : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
  have hv : ‖v‖=1 := by unfold v; rw [EuclideanSpace.norm_single,norm_one]
  let V : Finset (DVec n) := {v}
  have hV : AdmissibleDirections V 1 := by
    refine ⟨by simp [V],?_⟩
    intro w hw
    obtain rfl : w=v := by simpa [V] using hw
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let S := Metric.ball ((3/8:ℝ) • v) (1/1024)
  have hpoint : ∀ kind,∀ x∈S,ENNReal.ofReal (radialAmplitude/32)≤actualFiniteMax kind V (radialTest (1/32)) x := by
    intro kind x hx
    obtain ⟨hx0,hx1,hnear⟩ := smallBall_near hv hx
    have hxpos : 0<‖x‖ := by linarith
    have H : ENNReal.ofReal (radialAmplitude/32)≤actualSingleOperator kind v (radialTest (1/32)) x := by
      cases kind with
      | positive=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_positive_pointwise (by norm_num) (by norm_num) hxpos hx1 hv hnear)
        unfold radialAmplitude
        linarith [min_le_left (1:ℝ) (2/Real.pi)]
      | Hilbert=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_Hilbert_pointwise (by norm_num) (by norm_num) hx0 hx1 hv hnear).1
        unfold radialAmplitude
        have H := min_le_right (1:ℝ) (2/Real.pi)
        exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
      | HilbertStar=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_Hilbert_pointwise (by norm_num) (by norm_num) hx0 hx1 hv hnear).2
        unfold radialAmplitude
        have H := min_le_right (1:ℝ) (2/Real.pi)
        exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
    exact H.trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator kind w.val (radialTest (1/32)) x) ⟨v,by simp [V]⟩)
  refine ⟨V,hV,?_,?_⟩
  · intro kind p hp
    have H := actualOutput_level_strong hp (div_pos radialAmplitude_pos (by norm_num)) Metric.isOpen_ball.measurableSet (hpoint kind)
    rw [smallBall_volume,ENNReal.ofReal_rpow_of_nonneg (smallBallVol_pos n).le (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg radialAmplitude_pos.le (by norm_num))] at H
    rw [radialTest_inputLp (by norm_num) hp,← ENNReal.ofReal_mul (smallStrongConst_pos n p).le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    unfold smallStrongConst
    rw [show (3:ℝ)*(1/32)=3/32 by ring,div_mul_cancel₀ _ (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)))]
  · intro kind
    have H := actualOutput_level_weak (div_pos radialAmplitude_pos (by norm_num)) (hpoint kind)
    rw [smallBall_volume,← ENNReal.ofReal_mul (by have := radialAmplitude_pos; positivity)] at H
    rw [radialTest_inputLp (by norm_num) (by norm_num : 0<(1:ℝ)),← ENNReal.ofReal_mul (by have := smallStrongConst_pos n 1; positivity)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    have H' : smallStrongConst n 1*((3/32:ℝ)^(n:ℝ)*unitBallVol n)=radialAmplitude/32*smallBallVol n := by
      unfold smallStrongConst
      simp only [one_div,inv_one,Real.rpow_one,div_one]
      exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unitBallVol_pos n)))
    simp only [div_one,Real.rpow_one,one_div,inv_one,show (3:ℝ)*(32:ℝ)⁻¹=3/32 by norm_num] at *
    nlinarith only [H']

lemma lineExponent_nonneg {n : ℕ} (hn : 3≤n) {p : ℝ} (hp : 1<p) (hp2 : p≤2) :
    0≤lineExponent n p := by
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  unfold lineExponent
  refine div_nonneg ?_ (by linarith)
  have H : 1≤(n:ℝ)/p := (le_div_iff₀ (by linarith : 0<p)).2 (by linarith)
  linarith

/-- True all-N strong lower half of the directional theorem, all three
operators, with actual witness, finite nonzero input and no net premise. -/
theorem paper_line_strong_lower :
    ∀ n : ℕ,3≤n→∀ kind : DirectionalKind,∀ p : ℝ,1<p→p≤2→
    ∃ c : ℝ,0<c ∧ ∀ N : ℕ,1≤N→
      ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(lineExponent n p))*actualInputLp p f≤
            actualOutputLp p (actualFiniteMax kind V f) := by
  intro n hn kind p hp hp2
  let e := lineExponent n p
  let c := min (largeStrongConst n p) (smallStrongConst n p/(netThreshold n)^e)
  have hc : 0<c := lt_min (largeStrongConst_pos (by omega) _) (div_pos (smallStrongConst_pos n p)
    (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _))
  refine ⟨c,hc,?_⟩
  intro N hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith
  by_cases hbig : netThreshold n≤N
  · obtain ⟨V,hV,H⟩ := largeStrong_lower (by omega) hN hbig
    let δ := netDelta n N
    have hd := netDelta_pos (by omega : 2≤n) hN
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) hd hp0
    refine ⟨V,hV,radialTest δ,radialTest_measurable n δ,hpos,hfin,?_⟩
    exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) 
      (Real.rpow_nonneg hN0.le _))) _).trans (H kind p hp0)
  · obtain ⟨V,hV,H,_⟩ := singleton_radial_lower (show 1≤n by omega)
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) (by norm_num : 0<(1/32:ℝ)) hp0
    refine ⟨V,⟨hV.1.trans hN,hV.2⟩,radialTest (1/32),radialTest_measurable n _,hpos,hfin,?_⟩
    have HN : (N:ℝ)^e≤(netThreshold n)^e := Real.rpow_le_rpow hN0.le ((lt_of_not_ge hbig).le) (lineExponent_nonneg hn hp hp2)
    have Hc : c*(N:ℝ)^e≤smallStrongConst n p := by
      exact (mul_le_mul (min_le_right _ _) HN (Real.rpow_nonneg hN0.le _) (div_nonneg
        (smallStrongConst_pos n p).le (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
          (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))
    exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal Hc) _).trans (H kind p hp0)
theorem paper_line_weak_lower :
    ∀ n : ℕ,3≤n→∀ kind : DirectionalKind,
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1≤N→
      ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ))*actualInputLp 1 f≤actualWeakL1 (actualFiniteMax kind V f) := by
  intro n hn kind
  let c := min (largeWeakConst n) ((smallStrongConst n 1/2)/netThreshold n)
  have hc : 0<c := lt_min (largeWeakConst_pos (by omega)) (div_pos (div_pos (smallStrongConst_pos n 1) (by norm_num))
    (netThreshold_pos (by omega)))
  refine ⟨c,hc,?_⟩
  intro N hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  by_cases hbig : netThreshold n≤N
  · obtain ⟨V,hV,H⟩ := largeWeak_lower (by omega) hN hbig
    let δ := netDelta n N
    have hd := netDelta_pos (by omega : 2≤n) hN
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) hd (by norm_num : 0<(1:ℝ))
    refine ⟨V,hV,radialTest δ,radialTest_measurable n δ,hpos,hfin,?_⟩
    exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le)) _).trans (H kind)
  · obtain ⟨V,hV,_,H⟩ := singleton_radial_lower (show 1≤n by omega)
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) (by norm_num : 0<(1/32:ℝ)) (by norm_num : 0<(1:ℝ))
    refine ⟨V,⟨hV.1.trans hN,hV.2⟩,radialTest (1/32),radialTest_measurable n _,hpos,hfin,?_⟩
    have Hc : c*(N:ℝ)≤smallStrongConst n 1/2 := by
      exact (mul_le_mul (min_le_right _ _) ((lt_of_not_ge hbig).le) hN0.le (by have := smallStrongConst_pos n 1; have := netThreshold_pos (show 1≤n by omega); positivity)).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt (netThreshold_pos (by omega))))
    exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal Hc) _).trans (H kind)
end
end R411
