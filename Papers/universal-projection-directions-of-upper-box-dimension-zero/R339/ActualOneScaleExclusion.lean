import R339.ActualDirectionCells
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def FiniteProjectionAt (B k m N:ℕ)(β ε c t η:ℝ):Prop:=
  ∀F:Finset (Fin (k*m)→ℕ),
    F.Nonempty→(cellUnion (2^B) N F⊆unitCube (k*m))→
    DiscreteSpread B N F β ((baseScale B N)^(-ε))→
    ∀P:Finset (Param (k+m)),P.Nonempty→
      (∀p∈P,p∈unitCube (k+m))→Separated P (baseScale B N)→
      DiscreteFrostman P (baseScale B N) t ((baseScale B N)^(-ε))→
      ∃g∈F,∀θ∈baseCell (2^B) N g,∀Q⊆P,
        (baseScale B N)^ε*(P.card:ℝ)≤Q.card→
        c*(baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)

lemma actual_bin_event_large {k m:ℕ}(μ:Measure (Param (k*m)))[IsFiniteMeasure μ]
    (σ:Measure (Param (k+m)))[IsProbabilityMeasure σ](hσ:σ (unitCube (k+m))ᶜ=0)
    (j J:ℕ)(hJ:0<J)(u τ:ℝ)(hτ:0<τ)
    (hLoss:(sourceCells (k+m) j).card*dyScale J≤ τ/2)
    (hBad:ENNReal.ofReal τ<μ (badProjectionEvent σ (dyScale j) u τ)):
    ∃v<J,ENNReal.ofReal (τ/(J:ℝ))<μ (binEvent σ j v u (τ/(2*(J:ℝ)))):=by
  have hJR:0<(J:ℝ):=by exact_mod_cast hJ
  have hSub:=actual_bad_subset_bin_events σ hσ j J hJ u τ (τ/2) hτ.le hLoss
  have he:(τ-τ/2)/(J:ℝ)=τ/(2*(J:ℝ)):=by ring
  rw [he] at hSub
  by_contra! h
  have H:μ (badProjectionEvent σ (dyScale j) u τ)≤ENNReal.ofReal τ:=by
    calc
      _≤μ (⋃v∈Finset.range J,binEvent σ j v u (τ/(2*(J:ℝ)))):=measure_mono hSub
      _≤∑v∈Finset.range J,μ (binEvent σ j v u (τ/(2*(J:ℝ)))):=measure_biUnion_finset_le _ _
      _≤∑v∈Finset.range J,ENNReal.ofReal (τ/(J:ℝ)):=Finset.sum_le_sum fun v hv=>h v (Finset.mem_range.mp hv)
      _=ENNReal.ofReal τ:=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        field_simp [hJR.ne']
  exact hBad.not_le H

/-- The entire pointwise finite-scale contradiction, retaining actual
nonzero measures, discrete centers, captured measurable masses,
positive-cell selection and the true spread law. The only projection
hypothesis is the invoked external finite-scale CSWZ theorem. -/
theorem actual_one_scale_exclusion {k m B:ℕ}(hD:0<k*m)(hB:3≤B)(gaps:ℕ→ℕ)
    (hg:∀j,1 ≤ gaps j)(hmono:Monotone gaps)
    (σ:Measure (Param (k+m)))[IsProbabilityMeasure σ](hσ:σ (unitCube (k+m))ᶜ=0)
    (u t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)
    (hFrost:∀x:Param (k+m),∀r:ℝ,0<r→σ (ball x r)≤ C*ENNReal.ofReal (r^(t:ℝ)))
    (N J:ℕ)(hN:0<N)(hJ:0<J)(ε c η:ℝ)
    (hProj:FiniteProjectionAt B k m N (spreadBeta (k*m) B (gaps (B*N))) ε c t η)
    (hLoss:(sourceCells (k+m) (B*N)).card*dyScale J≤ captureThreshold N/2)
    (hSpread:spreadConst (k*m) B (gaps (B*N))*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε))
    (hFrac:(baseScale B N)^ε≤ captureThreshold N/(4*(J:ℝ)))
    (hSpatial:4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε))
    (hContr:((2*(m+2)+1:ℕ):ℝ)^k*(baseScale B N)^(-(u:ℝ))<c*(baseScale B N)^(η-(t:ℝ))):
    digitLaw (2^B) (fun a=>activeLevel B gaps (a+1)) (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N):=by
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=Nat.lt_of_lt_of_le (by norm_num:0<1) (id_le_activeLevel hg 1)
  let μ:=digitLaw (D:=k*m) (2^B) n
  let M:=gaps (B*N)
  let δ:=baseScale B N
  let τ:=captureThreshold N
  let a₀:=τ/(2*(J:ℝ))
  have hJR:0<(J:ℝ):=by exact_mod_cast hJ
  have hτ:0<τ:=by unfold τ captureThreshold; positivity
  have ha₀:0<a₀:=div_pos hτ (by positivity)
  have hδ:0<δ:=baseScale_pos B N
  have hb:5≤2^B:=(show 5≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  haveI:IsProbabilityMeasure μ:=digitLaw_probability (by omega:4≤2^B) n hn
  change μ (scaleBad σ B u N)≤ENNReal.ofReal τ
  apply le_of_not_gt
  intro hBad
  obtain ⟨v,hv,hU⟩:=actual_bin_event_large μ σ hσ (B*N) J hJ u τ hτ hLoss hBad
  let U:=binEvent σ (B*N) v u a₀
  have hUpos:0<μ U:=(zero_le _).trans_lt hU
  have hUreal:τ/(J:ℝ)<(μ U).toReal:=by
    have H:=ENNReal.toReal_strict_mono (measure_ne_top μ U) hU
    rwa [ENNReal.toReal_ofReal (div_nonneg hτ.le hJR.le)] at H
  have hUrealPos:0<(μ U).toReal:=(div_pos hτ hJR).trans hUreal
  let F:=positiveCells (2^B) n hn N U
  have hF:F.Nonempty:=actual_positiveCell_nonempty hb n hn N U hUpos
  have hFunit:cellUnion (2^B) N F⊆unitCube (k*m):=by
    apply Set.Subset.trans _ (baseFamily_unit (by omega:4≤2^B) n hn hn0 N)
    intro x hx
    obtain ⟨p,hp⟩:=mem_iUnion.mp hx
    obtain ⟨hpF,hxp⟩:=mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨(Finset.mem_filter.mp hpF).1,hxp⟩⟩
  have hSpread':DiscreteSpread B N F (spreadBeta (k*m) B M) (δ^(-ε)):=by
    intro T hT ℓ hSing
    refine (actual_spread_subfamily hD hB gaps hg hmono N ℓ U hUpos T hT hSing).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1:spreadConst (k*m) B M/(μ U).toReal≤spreadConst (k*m) B M/(τ/(J:ℝ)):=
      div_le_div_of_nonneg_left (by unfold spreadConst;positivity) (div_pos hτ hJR) hUreal.le
    refine h1.trans ?_
    convert hSpread using 1
    change spreadConst (k*m) B M/(τ/(J:ℝ))=spreadConst (k*m) B M*(J:ℝ)/τ
    field_simp [hτ.ne',hJR.ne']
  let P:=centersOf δ (sourceBin σ (B*N) v)
  let a:=dyScale (v+1)
  have ha:0<a:=dyScale_pos _
  have hPunit:∀p∈P,p∈unitCube (k+m):=source_bin_centers_unit σ hσ _ _
  have hPsep:Separated P δ:=centersOf_separated hδ _
  -- Extract a witness from the selected positive-mass event.
  obtain ⟨θ,hθU⟩:=nonempty_of_measure_ne_zero hUpos.ne'
  obtain ⟨W,hW,hCap⟩:=hθU
  have hCounts:=actual_bin_capture_counts σ hσ (B*N) v θ W
  have hQa:a₀≤2*a*(((selectedCapturedCells σ (B*N) v θ W).card:ℝ)):=
    hCap.trans hCounts.1
  have hQsub:selectedCapturedCells σ (B*N) v θ W⊆sourceBin σ (B*N) v:=Finset.filter_subset _ _
  have hAP:a₀/2≤ a*(P.card:ℝ):=by
    unfold P
    rw [centersOf_card hδ]
    have H:(selectedCapturedCells σ (B*N) v θ W).card≤(sourceBin σ (B*N) v).card:=Finset.card_le_card hQsub
    have H':((selectedCapturedCells σ (B*N) v θ W).card:ℝ)≤(sourceBin σ (B*N) v).card:=by exact_mod_cast H
    nlinarith [mul_le_mul_of_nonneg_left H' ha.le]
  have hP:P.Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero,Nat.cast_zero,mul_zero] at hAP
    linarith
  have hPF:DiscreteFrostman P δ t (δ^(-ε)):=by
    intro x r hr
    have H:=real_source_bin_count_ball σ (B*N) v t C hC hFrost x hr
    change a*(((P.filter fun p=>p∈ball x r).card:ℝ))≤ C.toReal*(2*r)^(t:ℝ) at H
    have hr0:0<r:=hδ.trans_le hr
    have h1:(2*r)^(t:ℝ)= (2:ℝ)^(t:ℝ)*r^(t:ℝ):=Real.mul_rpow (by norm_num) hr0.le
    rw [h1] at H
    have hFac:2*C.toReal*(2:ℝ)^(t:ℝ)/a₀≤ δ^(-ε):=by
      convert hSpatial using 1
      unfold a₀
      field_simp [hτ.ne',hJR.ne']
      ring
    have hCoeff:0≤2*C.toReal*(2:ℝ)^(t:ℝ)/a₀:=by positivity
    have hRpow:0≤r^(t:ℝ):=Real.rpow_nonneg hr0.le _
    have hPnon:0≤(P.card:ℝ):=Nat.cast_nonneg _
    have hComp: C.toReal*(2:ℝ)^(t:ℝ)≤(2*C.toReal*(2:ℝ)^(t:ℝ)/a₀)*(a*(P.card:ℝ)):=by
      have HH:=mul_le_mul_of_nonneg_left hAP hCoeff
      convert HH using 1
      field_simp [ha₀.ne']
      ring
    apply (mul_le_mul_iff_of_pos_left ha).mp
    calc
      _≤ C.toReal*((2:ℝ)^(t:ℝ)*r^(t:ℝ)):=H
      _≤((2*C.toReal*(2:ℝ)^(t:ℝ)/a₀)*(a*(P.card:ℝ)))*r^(t:ℝ):=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hComp hRpow
      _≤_:=by
        have HH:=mul_le_mul_of_nonneg_right hFac (mul_nonneg (mul_nonneg ha.le hPnon) hRpow)
        convert HH using 1 <;> ring
  obtain ⟨g,hgF,hGood⟩:=hProj F hF hFunit hSpread' P hP hPunit hPsep hPF
  have hgPos:0<μ (baseCell (2^B) N g∩U):=(Finset.mem_filter.mp hgF).2
  obtain ⟨φ,hφg,hφU⟩:=nonempty_of_measure_ne_zero hgPos.ne'
  have hφUnit:φ∈unitCube (k*m):=hFunit (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hgF,hφg⟩⟩)
  obtain ⟨V,hV,hCapV⟩:=hφU
  let Q:=centersOf δ (selectedCapturedCells σ (B*N) v φ V)
  have hQP:Q⊆P:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hCv:=actual_bin_capture_counts σ hσ (B*N) v φ V
  have hVQ:a₀≤2*a*(Q.card:ℝ):=by
    unfold Q
    rw [centersOf_card hδ]
    exact hCapV.trans hCv.1
  have hPa:a*(P.card:ℝ)≤1:=by unfold P;rw [centersOf_card hδ];exact hCv.2
  have hFrac':δ^ε≤ a₀/2:=by convert hFrac using 1;unfold a₀;field_simp [hJR.ne'];ring
  have hQC:δ^ε*(P.card:ℝ)≤(Q.card:ℝ):=by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    have H1:=mul_le_mul_of_nonneg_right hFrac' (mul_nonneg ha.le (Nat.cast_nonneg P.card))
    have H2:=mul_le_mul_of_nonneg_left hPa (div_nonneg ha₀.le (by norm_num:0≤(2:ℝ)))
    nlinarith
  have hLower:=hGood φ hφg Q hQP hQC
  have hUpper0:=actual_projected_selected_bound σ hσ (B*N) v φ hφUnit V
  have hUpper1:(projectionCoverCount δ (Q.image (coordinateProjection φ)):ℝ)≤
    (V.card:ℝ)*((2*(m+2)+1:ℕ):ℝ)^k:=by exact_mod_cast hUpper0
  have hUpper2:=mul_le_mul_of_nonneg_right hV (by positivity:0≤((2*(m+2)+1:ℕ):ℝ)^k)
  exact hContr.not_le (hLower.trans (hUpper1.trans (hUpper2.trans_eq (by unfold baseScale;ring))))

end
end R339.Actual
