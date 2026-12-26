import R339.ActualOrthogonalAction
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem upperBoxZero_lipschitzOn_image {D K:ℕ}(S:Set (Param D))(hS:UpperBoxZero S)
    (f:Param D→Param K)(L:ℝ≥0)(hLip:LipschitzOnWith L f S):
    UpperBoxZero (f '' S):=by
  intro ε hε
  have hη:0<ε/2:=by linarith
  obtain ⟨r₁,hr₁,hCover⟩:=hS (ε/2) hη
  let C:ℝ:=2*((L:ℝ)+1)
  have hC:0<C:=by unfold C;positivity
  refine ⟨min (C*r₁) C⁻¹,lt_min (mul_pos hC hr₁) (inv_pos.mpr hC),?_⟩
  intro r hr hr0
  let δ:=r/C
  have hδ:0<δ:=div_pos hr hC
  have hδ1:δ<r₁:=(div_lt_iff₀ hC).mpr (by linarith [hr0.trans_le (min_le_left _ _)])
  obtain ⟨T,hT,hCard⟩:=hCover δ hδ hδ1
  let A:=T.filter fun c=>(S∩closedBall c δ).Nonempty
  have hNon:∀c∈A,(S∩closedBall c δ).Nonempty:=fun c hc=>(Finset.mem_filter.mp hc).2
  let chooseCenter:Param D→Param D:=fun c=>if h:(S∩closedBall c δ).Nonempty then h.choose else c
  have hChosen:∀c∈A,chooseCenter c∈S∩closedBall c δ:=fun c hc=>by
    unfold chooseCenter
    rw [dif_pos (hNon c hc)]
    exact (hNon c hc).choose_spec
  let V:=A.image (fun c=>f (chooseCenter c))
  refine ⟨V,?_ ,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩:=mem_iUnion.mp (hT hx)
    obtain ⟨hcT,hcx⟩:=mem_iUnion.mp hc
    have hA:c∈A:=Finset.mem_filter.mpr ⟨hcT,⟨x,hx,hcx⟩⟩
    have hcenter:=hChosen c hA
    have hDist:dist x (chooseCenter c)≤2*δ:=by
      have H1:dist x c≤δ:=hcx
      have H2:dist c (chooseCenter c)≤δ:=by rw [dist_comm];exact hcenter.2
      linarith [dist_triangle x c (chooseCenter c)]
    have hLip' := hLip.dist_le_mul x hx (chooseCenter c) hcenter.1
    have hImage:dist (f x) (f (chooseCenter c))≤r:=by
      refine hLip'.trans ((mul_le_mul_of_nonneg_left hDist L.coe_nonneg).trans ?_)
      unfold δ C
      have HL: (L:ℝ)≤(L:ℝ)+1:=by linarith
      have H:=mul_le_mul_of_nonneg_right HL (mul_nonneg (by norm_num:0≤(2:ℝ)) hδ.le)
      have H1:((L:ℝ)+1)*(2*(r/(2*((L:ℝ)+1))))=r:=by field_simp [show (L:ℝ)+1≠0 by positivity] <;> ring
      linarith
    exact mem_iUnion.mpr ⟨f (chooseCenter c),mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨c,hA,rfl⟩,hImage⟩⟩
  · have hV:(V.card:ℝ)≤(T.card:ℝ):=by exact_mod_cast
      (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _)))
    have hSq:r^2≤δ:=by
      have hh:r<C⁻¹:=hr0.trans_le (min_le_right _ _)
      have H: r*C≤1:=by
        rw [←one_div,lt_div_iff₀ hC] at hh
        exact hh.le
      apply (le_div_iff₀ hC).mpr
      nlinarith [mul_le_mul_of_nonneg_left H hr.le]
    have hPow:δ^(-(ε/2))≤r^(-ε):=by
      have H:=Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) hSq (by linarith:-(ε/2)≤0)
      rw [←Real.rpow_natCast r 2,←Real.rpow_mul hr.le] at H
      push_cast at H
      rwa [show (2:ℝ)*(-(ε/2))= -ε by ring] at H
    exact hV.trans (hCard.trans hPow)

lemma lawSupport_map_image {D K:ℕ}(μ:Measure (Param D))[IsProbabilityMeasure μ]
    (S:Set (Param D))(hS:IsCompact S)(hFull:μ S=1)(hSupport:lawSupport μ=S)
    (f:Param D→Param K)(hf:Continuous f):
    lawSupport (μ.map f)=f '' S:=by
  ext y
  constructor
  · intro hy
    by_contra h
    obtain ⟨r,hr,hSub⟩:=Metric.isOpen_iff.mp (hS.image hf).isClosed.isOpen_compl y h
    have hNull:μ Sᶜ=0:=by rw [measure_compl hS.measurableSet (by simp),measure_univ,hFull,tsub_self]
    have hSub':f⁻¹'ball y r⊆Sᶜ:=fun x hx hxs=> (hSub hx) ⟨x,hxs,rfl⟩
    have h0:μ.map f (ball y r)=0:=by rw [Measure.map_apply hf.measurable measurableSet_ball];exact measure_mono_null hSub' hNull
    exact (hy r hr).ne' h0
  · rintro ⟨x,hx,rfl⟩ r hr
    have hPreOpen:IsOpen (f⁻¹'ball (f x) r):=isOpen_ball.preimage hf
    obtain ⟨t,ht,hSub⟩:=Metric.isOpen_iff.mp hPreOpen x (mem_ball_self hr)
    have hx':x∈lawSupport μ:=hSupport.symm ▸ hx
    rw [Measure.map_apply hf.measurable measurableSet_ball]
    exact (hx' t ht).trans_le (measure_mono hSub)

lemma map_nonatomic_of_injective {D K:ℕ}(μ:Measure (Param D))(f:Param D→Param K)
    (hf:Measurable f)(hi:Function.Injective f)(hμ:∀x,μ {x}=0):
    ∀y,μ.map f {y}=0:=by
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  by_cases h:y∈Set.range f
  · obtain ⟨x,rfl⟩:=h
    have H:f⁻¹'{f x}={x}:=by ext z;simp [hi.eq_iff]
    rw [H,hμ]
  · have H:f⁻¹'{y}=∅:=by
      ext x
      simp only [Set.mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      exact fun hx=>h ⟨x,hx⟩
    rw [H,measure_empty]
end
end R339.Actual
