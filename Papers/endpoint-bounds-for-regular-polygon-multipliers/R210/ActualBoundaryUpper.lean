import R210.ActualBoundaryAssembly
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2900000

/-- Exact boundary term for an actual regular polygon, without replacing its
sloping edges by a smooth or polygonal model. All constants are independent
of the number of edges and of the rotation. -/
theorem actual_boundary_patch_upper (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1):
    ∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(boundarySpectrum s Q hQ.continuous hQb N α J).inverse x‖^4)
        ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  let b:=2*Real.sin (1/16)
  have hb:0<b:=mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
  obtain ⟨K,hK,HK⟩:=actual_strip_square hb
  obtain ⟨C1,hC1,HC1⟩:=actual_edge_kernel_uniform Q hQ
  obtain ⟨C,hC,HC⟩:=actual_centered_halfspace_square 30001 C1 hC1
  let P:=2*(1+2*(8+Real.sqrt (4*68))/b)^2
  let D:=P*C^2*K
  have hP:0≤P:=by unfold P;positivity
  refine ⟨D,by unfold D;positivity,?_⟩
  intro N hN α J hδ h1 h2 s
  let δ:=coarseH J
  let E:=actualEdgeCells hN α J (show coarseH J≤1/128 by linarith) h1 h2
  let M:=edgeCount N α
  let r:=E.center
  let X:=boundaryX hN α J s
  let A:=boundaryA hN α J Q hQ
  let G:=boundaryG hN α J Q hQ s
  have hd:0<δ:=coarseH_pos J
  have Hsep:∀ i k:Fin (M+1),i≠k→b*δ≤|r i-r k|:=fun i k hik=>E.center_distance i k hik (by positivity)
  have Hle:∀ i,E.left i≤E.right i:=fun i=>by
    have H:b*δ≤E.right i-E.left i:=E.hWidth i
    linarith [mul_pos hb hd,H]
  have H1:=HK δ hd r E.left E.right s Hsep Hle
  change squareEnergy (fun i=>(X i).inverse)^2≤_ at H1
  have hA:∀ (i:Fin (M+1)) ξ,ξ-edgeCenter N α (edgeNumber hN α i)∉rectangle δ (δ^2) (edgeAngle hN α i) 30001→A i ξ=0:=by
    intro i ξ hi
    unfold A boundaryA
    rw [edgeAngle_fin]
    rw [edgeAngle_fin] at hi
    exact edgePacket_support Q hQ J (apothem N) _ ξ hi
  have hB:∀ (i:Fin (M+1)) z,‖(A i).inverse z‖≤C1*kernelP δ (δ^2) (edgeAngle hN α i) z:=
    fun i z=>HC1 hN δ _ hd (coarseH_le_one J) h1 z
  have H2:=HC δ (δ^2) hd (sq_pos_of_pos hd) (edgeAngle hN α) (edgeAngle_monotone hN α)
    (edgeAngle_range hN α) M (fun i=>edgeCenter N α (edgeNumber hN α i)) X A hA hB
  change squareEnergy (fun i=>(G i).inverse)≤_ at H2
  have H3:=pow_le_pow_left₀ (show 0≤squareEnergy (fun i=>(G i).inverse) from Real.sqrt_nonneg _) H2 2
  rw [mul_pow,mul_pow,←pow_mul] at H3
  norm_num only at H3
  have H4:=actual_pair_overlap E hd hb (by norm_num) (by norm_num) G
    (fun i ξ h=>by
      by_contra hn
      exact h (boundaryG_support hN α J Q hQ hQsup s i ξ hn))
  simp_rw [boundary_inverse_sum hN α J hδ h1 h2 Q hQ hQb hQsup s]
  change (∫ x,‖∑ i,(G i).inverse x‖^4)≤_
  have hM:M≤N:=by
    have H:=upperEdges_card (by omega:0<N) α
    unfold M edgeCount;omega
  have hLog:Real.log (2+(M:ℝ))≤Real.log (2+(N:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hM 2)
  have hL:0≤Real.log (2+(M:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hL4:=pow_le_pow_left₀ hL hLog 4
  calc
    _≤P*squareEnergy (fun i=>(G i).inverse)^2:=H4
    _≤P*(C^2*(Real.log (2+(M:ℝ)))^4*squareEnergy (fun i=>(X i).inverse)^2):=mul_le_mul_of_nonneg_left H3 hP
    _≤P*(C^2*(Real.log (2+(M:ℝ)))^4*(K*(∫ x,‖s.inverse x‖^4))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H1 (by positivity)) hP
    _≤_:=by
      unfold D
      have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
      have HH:=mul_le_mul_of_nonneg_right hL4 (show 0≤P*C^2*K*(∫ x,‖s.inverse x‖^4) by positivity)
      convert HH using 1 <;> ring

end
end R210.Actual
