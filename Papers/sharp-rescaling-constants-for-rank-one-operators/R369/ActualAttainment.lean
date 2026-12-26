import R369.ActualSphereHull
import R369.ActualSeriesBasics
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every genuinely active finite family attains its original balancing
infimum with exact scalar factors, by compact finite boxes and closed
unit-ball tests. -/
theorem finite_cost_attained (m:ι→𝕜) (ψ:ι→E) (φ:ι→F)
    (hψ:∀ i,ψ i≠0) (hφ:∀ i,φ i≠0):
    ∃ α β:ι→𝕜,(∀ i,α i*star (β i)=m i) ∧
      max (besselBound (𝕜:=𝕜) (fun i=>α i • φ i)) (besselBound (𝕜:=𝕜) (fun i=>β i • ψ i))=rescalingCost m ψ φ:=by
  classical
  let B:=rescalingCost m ψ φ
  let T:=(ι→𝕜)×(ι→𝕜)
  have hB:0≤B:=(uncondNorm_nonneg m ψ φ).trans (uncondNorm_le_rescalingCost m ψ φ)
  let P:=fun i=>Real.sqrt (B+1)/‖φ i‖
  let Q:=fun i=>Real.sqrt (B+1)/‖ψ i‖
  let K:Set T:=(Set.pi univ (fun i=>closedBall (0:𝕜) (P i)))×ˢ(Set.pi univ (fun i=>closedBall (0:𝕜) (Q i)))
  have hComp:IsCompact K:=(isCompact_univ_pi (fun _=>isCompact_closedBall _ _)).prod (isCompact_univ_pi (fun _=>isCompact_closedBall _ _))
  let L:=fun ε:ℝ=>{z:T|(∀ i,z.1 i*star (z.2 i)=m i) ∧
     (∀ y:F,‖y‖≤1→∑ i,‖z.1 i‖^2*‖inner 𝕜 (φ i) y‖^2≤B+ε) ∧
     (∀ x:E,‖x‖≤1→∑ i,‖z.2 i‖^2*‖inner 𝕜 (ψ i) x‖^2≤B+ε)}
  let A:=fun ε:{ε:ℝ//0<ε ∧ ε≤1}=>K∩L ε.1
  have hC1 (i:ι):Continuous (fun z:T=>z.1 i):=(continuous_apply i).comp continuous_fst
  have hC2 (i:ι):Continuous (fun z:T=>z.2 i):=(continuous_apply i).comp continuous_snd
  have hClosedL (ε:ℝ):IsClosed (L ε):=by
    let R:=fun i:ι=>{z:T|z.1 i*star (z.2 i)=m i}
    let U:=fun y:closedBall (0:F) 1=>{z:T|∑ i,‖z.1 i‖^2*‖inner 𝕜 (φ i) y.1‖^2≤B+ε}
    let V:=fun x:closedBall (0:E) 1=>{z:T|∑ i,‖z.2 i‖^2*‖inner 𝕜 (ψ i) x.1‖^2≤B+ε}
    have he:L ε=(⋂ i,R i)∩((⋂ y,U y)∩(⋂ x,V x)):=by
      ext z
      simp only [L,R,U,V,mem_setOf_eq,mem_inter_iff,mem_iInter]
      constructor
      · rintro ⟨hR,hU,hV⟩
        exact ⟨hR,fun y=>hU y.1 (by rw [←dist_zero_right];exact mem_closedBall.mp y.2),fun x=>hV x.1 (by rw [←dist_zero_right];exact mem_closedBall.mp x.2)⟩
      · rintro ⟨hR,hU,hV⟩
        exact ⟨hR,fun y hy=>hU ⟨y,by rw [mem_closedBall,dist_zero_right];exact hy⟩,fun x hx=>hV ⟨x,by rw [mem_closedBall,dist_zero_right];exact hx⟩⟩
    rw [he]
    apply IsClosed.inter
    · exact isClosed_iInter (fun i=>isClosed_singleton.preimage ((hC1 i).mul (continuous_star.comp (hC2 i))))
    apply IsClosed.inter
    · exact isClosed_iInter (fun y=>isClosed_Iic.preimage (continuous_finset_sum _ (fun i _=>((hC1 i).norm.pow 2).mul continuous_const)))
    · exact isClosed_iInter (fun x=>isClosed_Iic.preimage (continuous_finset_sum _ (fun i _=>((hC2 i).norm.pow 2).mul continuous_const)))
  have hClosed (ε:{ε:ℝ//0<ε ∧ ε≤1}):IsClosed (A ε):=hComp.isClosed.inter (hClosedL ε.1)
  have hNE (ε:{ε:ℝ//0<ε ∧ ε≤1}):(A ε).Nonempty:=by
    obtain ⟨α,β,hfac,hA,hD⟩:=finite_factor_lt m ψ φ (show B<B+ε.1 by linarith [ε.2.1])
    refine ⟨(α,β),?_,?_⟩
    · constructor
      · intro i _
        rw [mem_closedBall,dist_zero_right]
        have H:‖α i • φ i‖^2≤B+1:=
          ((bessel_individual_bound (𝕜:=𝕜) (fun i=>α i • φ i) i).trans hA.le).trans (by linarith [ε.2.2])
        rw [norm_smul] at H
        unfold P
        apply (le_div_iff₀ (norm_pos_iff.mpr (hφ i))).mpr
        exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by linarith)];exact H)
      · intro i _
        rw [mem_closedBall,dist_zero_right]
        have H:‖β i • ψ i‖^2≤B+1:=
          ((bessel_individual_bound (𝕜:=𝕜) (fun i=>β i • ψ i) i).trans hD.le).trans (by linarith [ε.2.2])
        rw [norm_smul] at H
        unfold Q
        apply (le_div_iff₀ (norm_pos_iff.mpr (hψ i))).mpr
        exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by linarith)];exact H)
    · refine ⟨hfac,?_,?_⟩
      · intro y hy
        have H:=(besselSum_le_bound (𝕜:=𝕜) (fun i=>α i • φ i) hy).trans hA.le
        rw [weighted_moment_scale] at H
        exact H
      · intro x hx
        have H:=(besselSum_le_bound (𝕜:=𝕜) (fun i=>β i • ψ i) hx).trans hD.le
        rw [weighted_moment_scale] at H
        exact H
  have hDirected:Directed (·⊇·) A:=by
    intro ε δ
    have hmin:0 < min ε.1 δ.1 ∧ min ε.1 δ.1≤1:=⟨lt_min ε.2.1 δ.2.1,(min_le_left _ _).trans ε.2.2⟩
    refine ⟨⟨min ε.1 δ.1,hmin⟩,?_,?_⟩
    · rintro z ⟨hK,hR,hP,hQ⟩
      exact ⟨hK,hR,fun y hy=>(hP y hy).trans (add_le_add_left (min_le_left _ _) _),fun x hx=>(hQ x hx).trans (add_le_add_left (min_le_left _ _) _)⟩
    · rintro z ⟨hK,hR,hP,hQ⟩
      exact ⟨hK,hR,fun y hy=>(hP y hy).trans (add_le_add_left (min_le_right _ _) _),fun x hx=>(hQ x hx).trans (add_le_add_left (min_le_right _ _) _)⟩
  have hAComp (ε:{ε:ℝ//0<ε ∧ ε≤1}):IsCompact (A ε):=hComp.inter_right (hClosedL ε.1)
  letI:Nonempty {ε:ℝ//0<ε ∧ ε≤1}:=⟨⟨1,by norm_num⟩⟩
  obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hDirected hNE hAComp hClosed
  have hfac:∀ i,z.1 i*star (z.2 i)=m i:=(mem_iInter.mp hz ⟨1,by norm_num⟩).2.1
  refine ⟨z.1,z.2,hfac,le_antisymm ?_ (rescalingCost_le_factor m ψ φ z.1 z.2 hfac)⟩
  apply max_le
  · apply besselBound_le
    intro y hy
    rw [weighted_moment_scale]
    apply le_of_forall_pos_le_add
    intro ε hε
    have H:=((mem_iInter.mp hz ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _⟩).2.2.1 y hy)
    exact H.trans (add_le_add_left (min_le_left _ _) _)
  · apply besselBound_le
    intro x hx
    rw [weighted_moment_scale]
    apply le_of_forall_pos_le_add
    intro ε hε
    have H:=((mem_iInter.mp hz ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _⟩).2.2.2 x hx)
    exact H.trans (add_le_add_left (min_le_left _ _) _)

end
end R369.Actual
