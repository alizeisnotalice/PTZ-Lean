import R411.SphereNet
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def radialAnnulus (n : ℕ) : Set (DVec n) := Metric.ball 0 (1/2) \ Metric.ball 0 (1/4)
def unitBallVol (n : ℕ) : ℝ := (volume (Metric.ball (0:DVec n) 1)).toReal
def radialAnnulusVol (n : ℕ) : ℝ := ((1/2:ℝ)^n-(1/4:ℝ)^n)*unitBallVol n
lemma unitBallVol_pos (n : ℕ) : 0<unitBallVol n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:DVec n) (by norm_num)).ne' (ne_of_lt measure_ball_lt_top)
lemma radialAnnulus_measurable (n : ℕ) : MeasurableSet (radialAnnulus n) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
lemma radialAnnulusVol_pos {n : ℕ} (hn : 1≤n) : 0<radialAnnulusVol n := by
  unfold radialAnnulusVol
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega : n≠0))) (unitBallVol_pos n)
lemma volume_radialAnnulus (n : ℕ) : volume (radialAnnulus n)=ENNReal.ofReal (radialAnnulusVol n) := by
  let C := volume (Metric.ball (0:DVec n) 1)
  have hC : C≠⊤ := ne_of_lt measure_ball_lt_top
  unfold radialAnnulus radialAnnulusVol unitBallVol
  rw [measure_diff (Metric.ball_subset_ball (by norm_num : (1/4:ℝ)≤1/2)) Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (ne_of_lt measure_ball_lt_top),
    (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/2),
    (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/4),
    finrank_euclideanSpace_fin,ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)),
    ENNReal.ofReal_toReal hC]
  rw [ENNReal.ofReal_sub _ (pow_nonneg (by norm_num : (0:ℝ)≤1/4) n)]
  exact (ENNReal.sub_mul (fun _ _=>hC)).symm

lemma radialTest_measurable (n : ℕ) (δ : ℝ) : Measurable (radialTest (n:=n) δ) :=
  measurable_const.indicator Metric.isOpen_ball.measurableSet
lemma radialTest_inputLp {n : ℕ} {δ p : ℝ} (hδ : 0<δ) (hp : 0<p) :
    actualInputLp p (radialTest (n:=n) δ)=ENNReal.ofReal ((3*δ)^(n/p:ℝ)*(unitBallVol n)^(1/p)) := by
  have H : ∀ x : DVec n,‖radialTest δ x‖ₑ^p=(Metric.ball (0:DVec n) (3*δ)).indicator (fun _=>1: DVec n→ℝ≥0∞) x := by
    intro x
    by_cases hx : x∈Metric.ball (0:DVec n) (3*δ) <;>
      simp [radialTest,hx,ENNReal.zero_rpow_of_pos hp]
  unfold actualInputLp actualOutputLp
  simp_rw [H]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,one_mul,(volume:Measure (DVec n)).addHaar_ball_of_pos _ (by positivity : 0<3*δ),
    finrank_euclideanSpace_fin,ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hC := ne_of_lt (measure_ball_lt_top (μ:=(volume:Measure (DVec n))) (x:=0) (r:=1))
  rw [← ENNReal.ofReal_toReal hC,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold unitBallVol
  congr 2
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0≤3*δ)]
  congr 1
  ring
lemma radialTest_input_nonzero_finite {n : ℕ} {δ p : ℝ} (hδ : 0<δ) (hp : 0<p) :
    0<actualInputLp p (radialTest (n:=n) δ) ∧ actualInputLp p (radialTest (n:=n) δ)<⊤ := by
  rw [radialTest_inputLp hδ hp]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)),
    ENNReal.ofReal_lt_top⟩
lemma actualOutput_level_strong {n : ℕ} {g : DVec n→ℝ≥0∞} {p a : ℝ} (hp : 0<p) (ha : 0<a)
    {S : Set (DVec n)} (hS : MeasurableSet S) (hlevel : ∀ x∈S,ENNReal.ofReal a≤g x) :
    ENNReal.ofReal a*(volume S)^(1/p)≤actualOutputLp p g := by
  have H : ∀ x, S.indicator (fun _=>(ENNReal.ofReal a)^p) x≤g x^p := by
    intro x
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]; exact ENNReal.rpow_le_rpow (hlevel x hx) hp.le
    · rw [indicator_of_notMem hx]; positivity
  have hI := lintegral_mono (μ:=(volume:Measure (DVec n))) H
  rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hI
  have H' := ENNReal.rpow_le_rpow hI (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,
    ENNReal.rpow_one] at H'
  exact H'
lemma actualOutput_level_weak {n : ℕ} {g : DVec n→ℝ≥0∞} {a : ℝ} (ha : 0<a)
    {S : Set (DVec n)} (hlevel : ∀ x∈S,ENNReal.ofReal a≤g x) :
    ENNReal.ofReal (a/2)*volume S≤actualWeakL1 g := by
  have hset : S⊆{x | ENNReal.ofReal (a/2)<g x} := by
    intro x hx
    exact ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)).trans_le (hlevel x hx)
  exact (mul_le_mul_left' (measure_mono hset) _).trans (le_iSup (fun t : {t : ℝ // 0<t}=>ENNReal.ofReal t.val*volume {x|ENNReal.ofReal t.val<g x}) ⟨a/2,by positivity⟩)
def radialAmplitude : ℝ := min 1 (2/Real.pi)
lemma radialAmplitude_pos : 0<radialAmplitude := lt_min (by norm_num) (div_pos (by norm_num) Real.pi_pos)
lemma radialNet_pointwise {n : ℕ} {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/32)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V)
    (hcover : ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ) (kind : DirectionalKind)
    {x : DVec n} (hx : x∈radialAnnulus n) :
    ENNReal.ofReal (radialAmplitude*δ)≤actualFiniteMax kind V (radialTest δ) x := by
  have hx1 : ‖x‖≤1/2 := le_of_lt (by simpa [radialAnnulus,Metric.mem_ball,dist_zero_right] using hx.1)
  have hx0 : (1/4:ℝ)≤‖x‖ := le_of_not_gt (by simpa [Metric.mem_ball,dist_zero_right] using hx.2)
  have hxpos : 0<‖x‖ := by linarith
  have hn : ‖‖x‖⁻¹ • x‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ne_of_gt hxpos)]
  obtain ⟨v,hv,hnear⟩ := hcover _ hn
  have hnear' : ‖v-‖x‖⁻¹ • x‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
  have hvn := hV.1 v hv
  have H : ENNReal.ofReal (radialAmplitude*δ)≤actualSingleOperator kind v (radialTest δ) x := by
    cases kind with
    | positive=>
      have H := actual_radial_positive_pointwise hδ (by linarith : δ≤1/2) hxpos hx1 hvn hnear'
      exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hδ.le) (min_le_left _ _))).trans H
    | Hilbert=>
      have H := (actual_radial_Hilbert_pointwise hδ hδ1 hx0 hx1 hvn hnear').1
      refine (ENNReal.ofReal_le_ofReal ?_).trans H
      unfold radialAmplitude
      have H' := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hδ.le
      exact H'.trans_eq (by ring)
    | HilbertStar=>
      have H := (actual_radial_Hilbert_pointwise hδ hδ1 hx0 hx1 hvn hnear').2
      refine (ENNReal.ofReal_le_ofReal ?_).trans H
      unfold radialAmplitude
      have H' := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hδ.le
      exact H'.trans_eq (by ring)
  exact H.trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator kind w.val (radialTest δ) x) ⟨v,hv⟩)

theorem radialNet_strong_weak {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/32) :
    ∃ V : Finset (DVec n), (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n ∧
      (∀ v∈V,v≠0) ∧
      (∀ kind : DirectionalKind,∀ p : ℝ,0<p→
        ENNReal.ofReal (radialAmplitude*δ*(radialAnnulusVol n)^(1/p))≤actualOutputLp p (actualFiniteMax kind V (radialTest δ))) ∧
      (∀ kind : DirectionalKind,ENNReal.ofReal ((radialAmplitude*δ/2)*radialAnnulusVol n)≤actualWeakL1 (actualFiniteMax kind V (radialTest δ))) := by
  obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net hn hδ (by linarith)
  refine ⟨V,hcard,fun v hv=>norm_ne_zero_iff.mp (by rw [hV.1 v hv]; norm_num),?_,?_⟩
  · intro kind p hp
    have H := actualOutput_level_strong hp (mul_pos radialAmplitude_pos hδ) (radialAnnulus_measurable n)
      (fun x hx=>radialNet_pointwise hδ hδ1 hV hcover kind hx)
    rw [volume_radialAnnulus,ENNReal.ofReal_rpow_of_nonneg (radialAnnulusVol_pos hn).le (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg radialAmplitude_pos.le hδ.le)] at H
    exact H
  · intro kind
    have H := actualOutput_level_weak (mul_pos radialAmplitude_pos hδ)
      (fun x hx=>radialNet_pointwise hδ hδ1 hV hcover kind hx)
    rw [volume_radialAnnulus,← ENNReal.ofReal_mul (by have := radialAmplitude_pos; positivity)] at H
    exact H

end
end R411
