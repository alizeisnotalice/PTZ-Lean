import R407.ActualNeighborhood
namespace R407
open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise
noncomputable section
open Classical

local instance realMatTwoHaar2 : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
  change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
  rw [volume_pi]
  letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  infer_instance

lemma act_smul_real (s:FreeRankTwo) (r:ℝ) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding s (r•x)=r•matrixAction realRankTwoEmbedding s x :=
  alphaAct_smul _ _ _

lemma geometricInter_smul (F:Finset FreeRankTwo) (r:ℝ) (hr:r ≠ 0)
    (W:Set (RealMat 2)) :
    geometricInter realRankTwoEmbedding F (r•W)=r•geometricInter realRankTwoEmbedding F W := by
  ext x
  constructor
  · intro hx
    refine mem_smul_set.mpr ⟨r⁻¹•x,?_,by simp [smul_smul,hr]⟩
    simp only [geometricInter,mem_iInter] at hx ⊢
    intro s hs
    obtain ⟨y,hy,hyx⟩:=hx s hs
    obtain ⟨z,hz,rfl⟩:=mem_smul_set.mp hy
    refine ⟨z,hz,?_⟩
    rw [←hyx,act_smul_real,smul_smul,inv_mul_cancel₀ hr,one_smul]
  · rintro ⟨y,hy,rfl⟩
    simp only [geometricInter,mem_iInter] at hy ⊢
    intro s hs
    obtain ⟨z,hz,rfl⟩:=hy s hs
    exact ⟨r•z,smul_mem_smul_set hz,act_smul_real _ _ _⟩

lemma geoRatio_smul (F:Finset FreeRankTwo) (r:ℝ) (hr:0<r) (W:Set (RealMat 2)) :
    geoRatio F (r•W)=geoRatio F W := by
  unfold geoRatio
  rw [geometricInter_smul F r hr.ne',Measure.addHaar_smul volume r _,Measure.addHaar_smul volume r _,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  apply mul_div_mul_left
  exact (abs_pos.mpr (pow_ne_zero _ hr.ne')).ne'

lemma neighborhoodOK_smul {W:Set (RealMat 2)} (h:neighborhoodOK W) (r:ℝ) (hr:0<r) :
    neighborhoodOK (r•W) := by
  refine ⟨h.1.smul₀ hr.ne',?_,?_,?_⟩
  · exact mem_smul_set.mpr ⟨0,h.2.1,smul_zero _⟩
  · obtain ⟨R,hR⟩ := h.2.2.1.subset_ball 0
    apply Metric.isBounded_ball (x:=0) (r:=r*R) |>.subset
    rintro y ⟨x,hx,rfl⟩
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left hx' hr
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨-x,h.2.2.2 x hx,by simp⟩

def isLocalBasis (B:ℕ → Set (RealMat 2)) : Prop :=
  (∀n,neighborhoodOK (B n)) ∧ Antitone B ∧
    ∀r:ℝ,0<r → ∀ᶠ n in atTop,B n ⊆ Metric.ball 0 r

/-- Any admissible neighborhood dilates to a true nested symmetric
neighborhood basis, and each member has exactly the same overlap ratio. -/
theorem actual_scaled_basis (W:Set (RealMat 2)) (hW:neighborhoodOK W) :
    ∃ B:ℕ → Set (RealMat 2),isLocalBasis B ∧ ∀F n,geoRatio F (B n)=geoRatio F W := by
  obtain ⟨R,hR⟩ := hW.2.2.1.subset_ball 0
  have hRp:0<R := by simpa using hR hW.2.1
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hW.1 0 hW.2.1
  let t:=min (1/2:ℝ) (ε/(2*R))
  have ht:0<t:=lt_min (by norm_num) (div_pos hε (by positivity))
  have ht2:t ≤ 1/2:=min_le_left _ _
  have ht1:t<1:=by linarith
  have htε:t*R<ε := by
    have hh := (le_div_iff₀ (by positivity : 0<2*R)).mp (min_le_right (1/2:ℝ) (ε/(2*R)))
    nlinarith
  have hsub : t•W ⊆ W := by
    rintro y ⟨x,hx,rfl⟩
    apply hball
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left hx' ht).trans htε
  let B:ℕ → Set (RealMat 2):=fun n=>t^n•W
  refine ⟨B,⟨fun n=>neighborhoodOK_smul hW _ (pow_pos ht n),?_,?_⟩,?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    change t^(n+1)•W ⊆ t^n•W
    rw [pow_succ,←smul_smul]
    exact smul_set_mono hsub
  · intro r hr
    have htend : Tendsto (fun n:ℕ=>t^n*R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).mul_const R
    filter_upwards [(tendsto_order.mp htend).2 r hr] with n hn
    rintro y ⟨x,hx,rfl⟩
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _)]
    exact (mul_lt_mul_of_pos_left hx' (pow_pos ht n)).trans hn
  · intro F n
    exact geoRatio_smul F _ (pow_pos ht n) W

/-- Definition using general shrinking filters, which includes arbitrary
neighborhood bases. Shrinking is expressed by eventual containment in each
open origin ball. The reverse bound is achieved by nested sequences. -/
def localOverlap (F:Finset FreeRankTwo) : ℝ :=
  sSup {a:ℝ | ∃ l:Filter (Set (RealMat 2)), l.NeBot ∧
      (∀ᶠ W in l, neighborhoodOK W) ∧
      (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧ a=liminf (geoRatio F) l}

lemma localOverlap_upper_filter (F:Finset FreeRankTwo) (hF:F.Nonempty)
    (l:Filter (Set (RealMat 2))) (hne:l.NeBot) (hL:∀ᶠ W in l,neighborhoodOK W) :
    liminf (geoRatio F) l ≤ finiteOverlap F := by
  letI:=hne
  apply liminf_le_of_le
  · exact ⟨0,Filter.eventually_map.mpr (Eventually.of_forall (fun W=>div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))⟩
  · intro b hb
    obtain ⟨W,hW,hbW⟩ := (hL.and hb).exists
    exact hbW.trans (geoRatio_le_finite hF hW)

lemma actual_scaled_filter (W:Set (RealMat 2)) (hW:neighborhoodOK W) (F:Finset FreeRankTwo) :
    ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧ (∀ᶠ V in l,neighborhoodOK V) ∧
      (∀r:ℝ,0<r → ∀ᶠ V in l,V ⊆ Metric.ball 0 r) ∧
      liminf (geoRatio F) l=geoRatio F W := by
  obtain ⟨B,hB,he⟩:=actual_scaled_basis W hW
  let l:=Filter.map B atTop
  have hne:l.NeBot:=Filter.NeBot.map (by infer_instance : (atTop : Filter ℕ).NeBot) B
  refine ⟨l,hne,Filter.eventually_map.mpr (Eventually.of_forall hB.1),
    fun r hr=>Filter.eventually_map.mpr (hB.2.2 r hr),?_⟩
  letI:=hne
  have h : ∀ᶠ V in l,geoRatio F V=geoRatio F W :=
    Filter.eventually_map.mpr (Eventually.of_forall (he F))
  have hcon := liminf_congr h
  simpa only [liminf_const] using hcon
/-- Eq. (1.4) of V6: actual Lebesgue local conjugation overlap, with
no hypothetical volume/counting disintegration or cardinality inputs. -/
theorem localOverlap_eq_finite (F:Finset FreeRankTwo) (hF:F.Nonempty) :
    localOverlap F=finiteOverlap F := by
  have hbounded : BddAbove {a:ℝ | ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧
      (∀ᶠ W in l,neighborhoodOK W) ∧ (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧
      a=liminf (geoRatio F) l} :=
    ⟨finiteOverlap F,by rintro a ⟨l,hne,hL,_,rfl⟩; exact localOverlap_upper_filter F hF l hne hL⟩
  have hb : neighborhoodOK (Metric.ball (0:RealMat 2) 1) := by
    refine ⟨Metric.isOpen_ball,by simp,Metric.isBounded_ball,?_⟩
    intro x hx
    simpa [Metric.mem_ball,dist_zero_right] using hx
  have hnon : ({a:ℝ | ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧
      (∀ᶠ W in l,neighborhoodOK W) ∧ (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧
      a=liminf (geoRatio F) l}:Set ℝ).Nonempty := by
    obtain ⟨l,hne,hL,hshr,he⟩:=actual_scaled_filter _ hb F
    exact ⟨_,l,hne,hL,hshr,rfl⟩
  apply le_antisymm
  · unfold localOverlap
    apply csSup_le hnon
    rintro a ⟨l,hne,hL,_,rfl⟩
    exact localOverlap_upper_filter F hF l hne hL
  · unfold finiteOverlap
    apply csSup_le
    · exact ⟨overlapRatio F {1},{1},Finset.singleton_nonempty _,rfl⟩
    · rintro a ⟨U,hU,rfl⟩
      by_contra! h
      obtain ⟨W,hW,hnear⟩ := geometric_overlap_approx F U hF hU ((overlapRatio F U-localOverlap F)/2) (by linarith)
      obtain ⟨l,hne,hL,hshr,he⟩:=actual_scaled_filter W hW F
      have hbound : geoRatio F W ≤ localOverlap F := le_csSup hbounded ⟨l,hne,hL,hshr,he.symm⟩
      linarith

theorem localOverlap_eq_inv_expansion (F:Finset FreeRankTwo) (hF:F.Nonempty) :
    localOverlap F=(finiteExpansion F)⁻¹ := by rw [localOverlap_eq_finite F hF,finiteOverlap_reciprocal F hF]

end
end R407
