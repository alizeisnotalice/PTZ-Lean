import R407.ActualOverlapLower
import R407.ActualFiniteRatios
namespace R407
open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise
noncomputable section

local instance realMatTwoHaar : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
  change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
  rw [volume_pi]
  letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  infer_instance

def neighborhoodOK (W:Set (RealMat 2)) : Prop :=
  IsOpen W ∧ (0:RealMat 2) ∈ W ∧ Bornology.IsBounded W ∧ ∀x ∈ W,-x ∈ W

def geoRatio (F:Finset FreeRankTwo) (W:Set (RealMat 2)) : ℝ :=
  ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W)).toReal /
    ((volume : Measure (RealMat 2)) W).toReal

lemma neighborhood_volume_pos {W:Set (RealMat 2)} (h:neighborhoodOK W) :
    0 < (volume : Measure (RealMat 2)) W := h.1.measure_pos volume ⟨0,h.2.1⟩
lemma neighborhood_volume_fin {W:Set (RealMat 2)} (h:neighborhoodOK W) :
    (volume : Measure (RealMat 2)) W < ∞ := h.2.2.1.measure_lt_top

lemma geometricInter_le {F:Finset FreeRankTwo} {W Z:Set (RealMat 2)} (h:W ⊆ Z) :
    geometricInter realRankTwoEmbedding F W ⊆ geometricInter realRankTwoEmbedding F Z := by
  intro x hx
  simp only [geometricInter,mem_iInter] at hx ⊢
  intro s hs
  exact image_mono h (hx s hs)

lemma geometricInter_volume_finite {F:Finset FreeRankTwo} (hF:F.Nonempty)
    {W:Set (RealMat 2)} (hW:IsOpen W) (hfin:volume W < ∞) :
    (volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W) < ∞ := by
  obtain ⟨s,hs⟩:=hF
  have hsub : geometricInter realRankTwoEmbedding F W ⊆ matrixAction realRankTwoEmbedding s '' W := by
    intro x hx
    exact mem_iInter.mp (mem_iInter.mp hx s) hs
  have h:= measure_mono (μ := (volume : Measure (RealMat 2))) hsub
  have he := signedAct_image_volume (s,true) W hW
  change volume (matrixAction realRankTwoEmbedding s '' W)=volume W at he
  exact h.trans_lt (he.symm ▸ hfin)

lemma geoRatio_le_finite {F:Finset FreeRankTwo} (hF:F.Nonempty) {W:Set (RealMat 2)} (hW:neighborhoodOK W) :
    geoRatio F W ≤ finiteOverlap F := by
  letI := explicit_rep_range_discrete
  have hb := geometric_overlap_upper realRankTwoEmbedding realRankTwoEmbedding_injective F hF W
    hW.1.measurableSet (neighborhood_volume_fin hW) (finiteOverlap F) (finiteOverlap_nonneg F hF)
    (fun U hU=>finiteOverlap_ge F U hF hU)
  have hi := geometricInter_volume_finite hF hW.1 (neighborhood_volume_fin hW)
  have hfin := neighborhood_volume_fin hW
  have hp := neighborhood_volume_pos hW
  have hreal := (ENNReal.toReal_le_toReal hi.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne).mpr hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (finiteOverlap_nonneg F hF)] at hreal
  unfold geoRatio
  rw [div_le_iff₀ (ENNReal.toReal_pos hp.ne' hfin.ne)]
  exact hreal

lemma tiny_ball (ε:ℝ) (hε:0<ε) :
    ∃ r>0,((volume : Measure (RealMat 2)) (Metric.ball 0 r)).toReal ≤ ε := by
  let a := ((volume : Measure (RealMat 2)) (Metric.ball 0 1)).toReal
  have ha:0 ≤ a:=ENNReal.toReal_nonneg
  let r := min 1 (ε/(a+1))
  have hr:0<r := lt_min (by norm_num) (div_pos hε (by linarith))
  have hr1:r ≤ 1:=min_le_left _ _
  have hre:r ≤ ε/(a+1):=min_le_right _ _
  refine ⟨r,hr,?_⟩
  have hd : Module.finrank ℝ (RealMat 2)=4 := by
    change Module.finrank ℝ (Fin 2 → Fin 2 → ℝ)=4
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  rw [Measure.addHaar_ball volume (0:RealMat 2) hr.le,hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change r^4*a ≤ ε
  have hr4:r^4 ≤ r := by nlinarith [pow_le_pow_left₀ hr.le hr1 3,mul_le_mul_of_nonneg_left (show r^3 ≤ 1 by simpa using pow_le_pow_left₀ hr.le hr1 3) hr.le]
  have hm := mul_le_mul_of_nonneg_right hr4 ha
  have hc := (le_div_iff₀ (by linarith : 0<a+1)).mp hre
  nlinarith

/-- Adding a genuinely arbitrarily small origin ball converts the exact
finite orbit union into a symmetric bounded open neighborhood. -/
theorem geometric_overlap_approx (F U:Finset FreeRankTwo) (hF:F.Nonempty) (hU:U.Nonempty)
    (ε:ℝ) (hε:0<ε) :
    ∃ W:Set (RealMat 2),neighborhoodOK W ∧ overlapRatio F U-ε ≤ geoRatio F W := by
  obtain ⟨E,W0,hE,hEp,hEf,hW0,hWs,hWb,hWv,hIv⟩:=signedUnion_exact_overlap F U hF hU
  let e := ((volume : Measure (RealMat 2)) E).toReal
  let a := 2*(U.card:ℝ)*e
  let b := 2*((finIntersect F U).card:ℝ)*e
  have he:0<e:=ENNReal.toReal_pos hEp.ne' hEf.ne
  have hu:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  have ha:0<a:=by dsimp [a]; positivity
  have hb:0 ≤ b:=by dsimp [b]; positivity
  have ha0 : ((volume : Measure (RealMat 2)) W0).toReal=a := by
    rw [hWv,ENNReal.toReal_mul,ENNReal.toReal_mul]; simp [a,e]
  have hb0 : ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W0)).toReal=b := by
    rw [hIv,ENNReal.toReal_mul,ENNReal.toReal_mul]; simp [b,e]
  have hratio : overlapRatio F U=b/a := by
    unfold overlapRatio a b
    field_simp [hu.ne',he.ne'] <;> ring
  let δ := ε*a*a/(b+1)
  have hδ:0<δ:=by dsimp [δ]; positivity
  obtain ⟨r,hr,hsmall⟩:=tiny_ball δ hδ
  let W:=W0∪Metric.ball (0:RealMat 2) r
  have hW:neighborhoodOK W := by
    refine ⟨hW0.union Metric.isOpen_ball,Or.inr (by simp [hr]),hWb.union Metric.isBounded_ball,?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hWs x hx)
    · right
      simpa [Metric.mem_ball,dist_zero_right] using hx
  have hnum : b ≤ ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W)).toReal := by
    rw [←hb0]
    apply (ENNReal.toReal_le_toReal (geometricInter_volume_finite hF hW0 hWb.measure_lt_top).ne
      (geometricInter_volume_finite hF hW.1 (neighborhood_volume_fin hW)).ne).mpr
    exact measure_mono (geometricInter_le (show W0 ⊆ W from subset_union_left))
  have hden : ((volume : Measure (RealMat 2)) W).toReal ≤ a+δ := by
    have hden0 := measure_union_le W0 (Metric.ball (0:RealMat 2) r) (μ:=volume)
    have hden1 := (ENNReal.toReal_le_toReal (neighborhood_volume_fin hW).ne
      (ENNReal.add_lt_top.mpr ⟨hWb.measure_lt_top,measure_ball_lt_top⟩).ne).mpr hden0
    rw [ENNReal.toReal_add hWb.measure_lt_top.ne (measure_ball_lt_top (μ:=volume)).ne,ha0] at hden1
    linarith
  have hdenpos : 0<((volume : Measure (RealMat 2)) W).toReal :=
    ENNReal.toReal_pos (neighborhood_volume_pos hW).ne' (neighborhood_volume_fin hW).ne
  have hδbound : b*δ ≤ ε*a*(a+δ) := by
    have hδeq : δ*(b+1)=ε*a*a := by dsimp [δ]; field_simp
    nlinarith [mul_nonneg hε.le (mul_nonneg ha.le hδ.le)]
  have hdif : b/a-ε ≤ b/(a+δ) := by
    rw [le_div_iff₀ (by linarith:0<a+δ)]
    have hba : b/a*a=b := div_mul_cancel₀ _ ha.ne'
    have hh : b*δ/a ≤ ε*(a+δ) := by
      rw [div_le_iff₀ ha]
      nlinarith
    nlinarith
  refine ⟨W,hW,?_⟩
  rw [hratio]
  exact hdif.trans (div_le_div_of_nonneg_left hb hdenpos hden |>.trans (div_le_div_of_nonneg_right hnum hdenpos.le))

end
end R407
