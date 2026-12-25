import R136.BVGraphRNBounds
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def actualJumpCore {n:ℕ} (u:BVSpace (n+1)→ℝ):Set (BVSpace (n+1)):=(strongContinuityLocus u)ᶜ

/-- Countable bounded graph patches yield the actual jump measure
up to arbitrary small slope distortion, with no assumed rectifiability
or Hausdorff density theorem for BV jumps. -/
theorem actual_jump_measure_approx {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u)
    {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2):
    let C:ℝ≥0∞:=(ENNReal.ofReal (1+2*κ))^n
    let J:=actualJumpCore u
    let ω:=((surfaceMeasure n).restrict J).withDensity (BVJumpHeight G.mass)
    C⁻¹ • ω≤G.mass.restrict J ∧ G.mass.restrict J≤C • ω:=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let C:ℝ≥0∞:=(ENNReal.ofReal (1+2*κ))^n
  let J:=actualJumpCore u
  let surf:=surfaceMeasure n
  let h:=BVJumpHeight G.mass
  let ω:=(surf.restrict J).withDensity h
  let μ:=G.mass.restrict J
  have hJ:MeasurableSet J:=(strongContinuityLocus_local_measurable hu).compl
  have hC:0<C:=ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _
  have hCt:C≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  obtain ⟨B,f,hf,hCover⟩:=actualJumpSet_small_graph_cover hu hκ hκ1
  obtain ⟨idx,hidx⟩:=exists_surjective_nat (JumpGraphIndex×ℕ)
  let A:=fun k:ℕ=>J∩range (graphChart (B (idx k).1) 0 (f (idx k).1))∩closedBall (0:BVSpace (n+1)) ((idx k).2+1:ℝ)
  have hAm(k:ℕ):MeasurableSet (A k):=(hJ.inter (graphChart_range_closed _ _ (hf _).continuous).measurableSet).inter measurableSet_closedBall
  let D:=disjointed A
  have hDm(k:ℕ):MeasurableSet (D k):=MeasurableSet.disjointed hAm k
  have hDisj:Pairwise (fun i j=>Disjoint (D i) (D j)):=disjoint_disjointed _
  have hDJ(k:ℕ):D k⊆J:=(disjointed_subset _ _).trans (inter_subset_left.trans inter_subset_left)
  have hDgraph(k:ℕ):D k⊆range (graphChart (B (idx k).1) 0 (f (idx k).1)):=
    (disjointed_subset _ _).trans (inter_subset_left.trans inter_subset_right)
  have hDR(k:ℕ):D k⊆closedBall (0:BVSpace (n+1)) ((idx k).2+1:ℝ):=
    (disjointed_subset _ _).trans inter_subset_right
  have hJAE:J=ᵐ[μH[(n:ℝ)]](⋃ k,D k):=by
    filter_upwards [actualJumpSet_eq_continuity_complement_ae hn hm hu hN G] with x hx
    apply propext
    constructor
    · intro hX
      have H:x∈actualJumpSet u:=Eq.mpr hx hX
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover H)
      obtain ⟨m,hm'⟩:=exists_nat_gt (‖x‖)
      obtain ⟨k,hk⟩:=hidx (j,m)
      change x∈⋃ l,D l
      rw [show (⋃ l,D l)=(⋃ l,A l) from iUnion_disjointed]
      refine mem_iUnion.mpr ⟨k,?_⟩
      unfold A
      rw [hk]
      refine ⟨⟨hX,hj⟩,?_⟩
      rw [mem_closedBall,dist_zero_right]
      linarith
    · intro hx'
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx'
      exact hDJ j hj
  have hJAEμ:= (actualBV_mass_ac_hausdorff hu G).ae_le hJAE
  have hωSurf:ω≪surf:=(withDensity_absolutelyContinuous (surf.restrict J) h).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hJAEω:=(hωSurf.trans (surfaceMeasure_ac_hausdorff n)).ae_le hJAE
  have hμD(k:ℕ):μ.restrict (D k)=G.mass.restrict (D k):=by
    unfold μ
    rw [Measure.restrict_restrict (hDm k),inter_eq_left.mpr (hDJ k)]
  have hωD(k:ℕ):ω.restrict (D k)=(surf.restrict (D k)).withDensity h:=by
    unfold ω
    rw [restrict_withDensity (hDm k),Measure.restrict_restrict (hDm k),inter_eq_left.mpr (hDJ k)]
  have hBound(k:ℕ):C⁻¹ • ω.restrict (D k)≤μ.restrict (D k)∧μ.restrict (D k)≤C • ω.restrict (D k):=by
    have H:=graph_jump_measure_bounds hn hm hu hN G (B (idx k).1) 0 (hf (idx k).1) (hDgraph k) (hDm k) (hDJ k) (hDR k)
    rw [hμD,hωD]
    let K0:ℝ≥0:=⟨2*κ,by positivity⟩
    have hCe:((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n)=C:=by
      unfold C
      congr 1
      rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_add,NNReal.coe_one];rfl
    change ((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n)⁻¹ • (surf.restrict (D k)).withDensity h≤G.mass.restrict (D k) ∧ G.mass.restrict (D k)≤((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n) • (surf.restrict (D k)).withDensity h at H
    rwa [hCe] at H
  have hμAe:∀ᵐ x ∂μ,x∈⋃ k,D k:=by
    filter_upwards [ae_restrict_of_ae hJAEμ,ae_restrict_mem (μ:=G.mass) hJ] with x hx hJx
    exact Eq.mp hx hJx
  have hωAe:∀ᵐ x ∂ω,x∈⋃ k,D k:=by
    have hωJ:∀ᵐ x ∂ω,x∈J:=((withDensity_absolutelyContinuous (surf.restrict J) h).ae_le (ae_restrict_mem (μ:=surf) hJ))
    filter_upwards [hJAEω,hωJ] with x hx hJx
    exact Eq.mp hx hJx
  have hSum(ρ:Measure (BVSpace (n+1))) (hAe:∀ᵐ x ∂ρ,x∈⋃ k,D k) (T:Set (BVSpace (n+1))) (hTm:MeasurableSet T):
      ρ T=∑' k,ρ.restrict (D k) T:=by
    have hEq:ρ T=ρ (T∩⋃ k,D k):=by
      apply measure_congr
      filter_upwards [hAe] with x hx
      exact propext ⟨fun hT=>⟨hT,hx⟩,fun h=>h.1⟩
    rw [hEq,inter_iUnion,measure_iUnion]
    · simp_rw [Measure.restrict_apply hTm]
    · exact fun a b hab=>(hDisj hab).mono inter_subset_right inter_subset_right
    · exact fun k=>hTm.inter (hDm k)
  change C⁻¹ • ω≤μ ∧ μ≤C • ω
  constructor <;> apply Measure.le_iff.mpr <;> intro T hTm
  · rw [Measure.smul_apply,smul_eq_mul,hSum μ hμAe T hTm,hSum ω hωAe T hTm,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun k=>by simpa only [Measure.smul_apply,smul_eq_mul] using (hBound k).1 T)
  · rw [Measure.smul_apply,smul_eq_mul,hSum μ hμAe T hTm,hSum ω hωAe T hTm,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun k=>by simpa only [Measure.smul_apply,smul_eq_mul] using (hBound k).2 T)

/-- The true normalized Hausdorff jump representation of the actual
variation measure, with no residual distortion. -/
theorem actual_jump_measure_exact {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u):
    G.mass.restrict (actualJumpCore u)=((surfaceMeasure n).restrict (actualJumpCore u)).withDensity (BVJumpHeight G.mass):=by
  let μ:=G.mass.restrict (actualJumpCore u)
  let ω:=((surfaceMeasure n).restrict (actualJumpCore u)).withDensity (BVJumpHeight G.mass)
  let κ:=fun k:ℕ=>1/((k:ℝ)+2)
  have hκ(k:ℕ):0<κ k:=by unfold κ;positivity
  have hκ1(k:ℕ):κ k≤1/2:=by unfold κ;exact one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  let C:=fun k=>(ENNReal.ofReal (1+2*κ k))^n
  have H(k:ℕ): (C k)⁻¹ • ω≤μ ∧ μ≤(C k) • ω:=actual_jump_measure_approx hn hm hu hN G (hκ k) (hκ1 k)
  have hC(k:ℕ):0<C k:=ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _
  have hCt(k:ℕ):C k≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hωFin:ω univ≠⊤:=by
    by_contra h
    have H0: (C 0)⁻¹*ω univ≤μ univ:= (H 0).1 univ
    rw [h,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (hCt 0))] at H0
    exact G.finite.ne (top_le_iff.mp (H0.trans (Measure.restrict_le_self univ)))
  have hTC:Tendsto C atTop (𝓝 1):=by
    have hK:Tendsto κ atTop (𝓝 0):=by
      simpa only [κ,Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have H:Tendsto (fun k=>1+2*κ k) atTop (𝓝 (1:ℝ)):=by simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add (hK.const_mul 2)
    simpa only [ENNReal.ofReal_one,one_pow,Function.comp_def,C] using
      (ENNReal.continuous_pow n).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp H)
  apply Measure.ext
  intro S hS
  have hWS:ω S≠⊤:=ne_top_of_le_ne_top hωFin (measure_mono (subset_univ _))
  have HI:Tendsto (fun k=>(C k)⁻¹*ω S) atTop (𝓝 (ω S)):=by
    have H:Tendsto (fun k=>(C k)⁻¹) atTop (𝓝 (1:ℝ≥0∞)⁻¹):=ENNReal.tendsto_inv_iff.mpr hTC
    simpa only [inv_one,one_mul] using ((ENNReal.continuous_mul_const hWS).continuousAt.tendsto.comp H)
  have HT:Tendsto (fun k=>C k*ω S) atTop (𝓝 (ω S)):=by
    simpa only [one_mul] using ((ENNReal.continuous_mul_const hWS).continuousAt.tendsto.comp hTC)
  refine le_antisymm (ge_of_tendsto' HT (fun k=>?_)) (le_of_tendsto' HI (fun k=>?_))
  · exact (H k).2 S
  · exact (H k).1 S

end
end R136
