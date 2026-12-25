import R136.BVJumpGraphChart
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000

abbrev JumpGraphIndex:=ℕ×ℕ×ℕ×ℕ

/-- Every actual jump point is covered by countably many closed
globally defined graphs with arbitrary prescribed small slope, even
before deriving Hausdorff measure of the jump set. -/
theorem actualJumpSet_small_graph_cover {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2):
    ∃ B:JumpGraphIndex→OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)),
    ∃ f:JumpGraphIndex→BVSpace n→ℝ,
      (∀ j,LipschitzWith ⟨2*κ,by positivity⟩ (f j)) ∧
      actualJumpSet u⊆⋃ j,range (graphChart (B j) 0 (f j)):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let unitSphere:=sphere (0:BVSpace (n+1)) 1
  letI:Nonempty unitSphere:=⟨⟨EuclideanSpace.single 0 1,by simp [unitSphere]⟩⟩
  let e0:=fun j:ℕ=>(TopologicalSpace.denseSeq unitSphere j).val
  have he0(j:ℕ):‖e0 j‖=1:=by simpa [e0,unitSphere] using (TopologicalSpace.denseSeq unitSphere j).property
  let E:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)
  let p:=E.symm ∘ TopologicalSpace.denseSeq (Fin (n+1)→ℝ)
  have hp:DenseRange p:=E.symm.surjective.denseRange.comp (TopologicalSpace.denseRange_denseSeq _) E.symm.continuous
  let η:=fun j:ℕ=>1/((j:ℝ)+1)
  have hη(j:ℕ):0<η j:=by unfold η;positivity
  let S:=fun j:JumpGraphIndex=>{x:BVSpace (n+1)|x∈ball (p j.2.2.2) (η j.2.1/8) ∧
    ∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ η j.1≤b-a ∧ ‖e-e0 j.2.2.1‖≤κ/2 ∧
      ∀ r:ℝ,0 < r → r < η j.2.1 →
        posBallAvg (stepError u a b x e) x r≤ENNReal.ofReal (η j.1/8*(κ/32)^(n+1))}
  have hCover:actualJumpSet u⊆⋃ j,S j:=by
    intro x hx
    obtain ⟨a,b,e,he,hab,hE⟩:=hx
    obtain ⟨m,hm⟩:=exists_nat_one_div_lt (sub_pos.mpr hab)
    have hA:0<ENNReal.ofReal (η m/8*(κ/32)^(n+1)):=ENNReal.ofReal_pos.mpr (by positivity)
    have H:=hE.eventually (Iio_mem_nhds hA)
    obtain ⟨ε,hε,hB⟩:=Metric.mem_nhdsWithin_iff.mp H
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hε
    have heS:e∈unitSphere:=by simpa [unitSphere] using he
    have HE:=TopologicalSpace.denseRange_denseSeq unitSphere
    obtain ⟨z,⟨l,rfl⟩,hz⟩:=HE.inter_nhds_nonempty (Metric.ball_mem_nhds (⟨e,heS⟩:unitSphere) (by positivity:0<κ/2))
    have hl:‖e-e0 l‖≤κ/2:=by
      have H:dist (TopologicalSpace.denseSeq unitSphere l) (⟨e,heS⟩:unitSphere)<κ/2:=hz
      change dist (e0 l) e<κ/2 at H
      rw [dist_comm,dist_eq_norm] at H
      exact H.le
    obtain ⟨z,⟨q,rfl⟩,hq⟩:=hp.inter_nhds_nonempty
      (Metric.ball_mem_nhds x (by positivity:0<η k/8))
    refine mem_iUnion.mpr ⟨(m,k,l,q),?_⟩
    refine ⟨by simpa [p,mem_ball,dist_comm] using hq, a,b,e,he,hm.le,hl,?_⟩
    intro r hr hrk
    exact (hB ⟨by simpa [Real.dist_eq,abs_of_pos hr] using hrk.trans hk,hr⟩).le
  have hCone(j:JumpGraphIndex)(x:BVSpace (n+1))(hx:x∈S j)(y:BVSpace (n+1))(hy:y∈S j):
      |@inner ℝ _ _ (x-y) (e0 j.2.2.1)|≤κ*dist x y:=by
    by_cases hxy:x=y
    · subst y;simp
    obtain ⟨hxB,a,b,e,he,hb,heN,hEx⟩:=hx
    obtain ⟨hyB,c,D,f,hf,hD,hfN,hEy⟩:=hy
    have hR:0<dist x y:=dist_pos.mpr hxy
    have hD':dist x y<η j.2.1/4:=by
      have H:=dist_triangle x (p j.2.2.2) y
      rw [dist_comm (p j.2.2.2) y] at H
      linarith [show dist x (p j.2.2.2)<η j.2.1/8 from hxB,show dist y (p j.2.2.2)<η j.2.1/8 from hyB]
    have hSmall:κ*dist x y/4<η j.2.1:=by
      have H:=mul_le_mul_of_nonneg_right (show κ≤1 by linarith) hR.le
      nlinarith
    have H1:=jump_graph_pair_one_sided hu x y (e0 j.2.2.1) e f he hf hκ (by linarith) (hη j.1) heN a b c D hD hxy
      (hEx _ (by positivity) (by linarith)) (hEy _ (by positivity) hSmall)
    have H2:=jump_graph_pair_one_sided hu y x (e0 j.2.2.1) f e hf he hκ (by linarith) (hη j.1) hfN c D a b hb (Ne.symm hxy)
      (hEy _ (mul_pos (by norm_num) (dist_pos.mpr (Ne.symm hxy))) (by rw [dist_comm y x];linarith))
      (hEx _ (div_pos (mul_pos hκ (dist_pos.mpr (Ne.symm hxy))) (by norm_num)) (by rwa [dist_comm]))
    rw [dist_comm y x] at H2
    rw [show y-x= -(x-y) by abel,inner_neg_left] at H1
    exact abs_le.mpr ⟨by linarith, H2⟩
  have HB(j:JumpGraphIndex):∃ B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)),B 0=e0 j.2.2.1:=
    basis_with_unit_direction _ (he0 _) 0
  choose B hB using HB
  have HF(j:JumpGraphIndex):∃ f:BVSpace n→ℝ,LipschitzWith ⟨2*κ,by positivity⟩ f ∧ S j⊆range (graphChart (B j) 0 f):=by
    apply graphCover_of_cone (B j) 0 (S j) hκ hκ1
    rw [hB]
    exact hCone j
  choose f hf hF using HF
  refine ⟨B,f,hf,?_⟩
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover hx)
  exact mem_iUnion.mpr ⟨j,hF j hj⟩

end
end R136
