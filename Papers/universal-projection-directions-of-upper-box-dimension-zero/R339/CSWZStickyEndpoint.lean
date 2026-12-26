import R339.CSWZStickyLocalBad
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma dyadic_fiberCount_bound {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))
    (a b:ℕ)(hba:b ≤ a):
    (fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ (5:ℝ)^m*(dyScale b/dyScale a)^(m:ℝ):=by
  let N:ℕ:=2^(a-b)
  have hN:1 ≤ N:=by unfold N;exact one_le_pow₀ (by norm_num)
  have hE:dyScale b=(N:ℝ)*dyScale a:=by dsimp [N];push_cast;exact dyScale_ratio hba
  have H:=fiberCount_geometric P θ p (dyScale_pos a) N
  rw [←hE] at H
  have H1:(fiberCount P θ p (dyScale a) (dyScale b):ℝ) ≤ ((2*N+3:ℕ):ℝ)^m:=by exact_mod_cast H
  have hP:2*N+3 ≤ 5*N:=by omega
  calc
    _ ≤ ((2*N+3:ℕ):ℝ)^m:=H1
    _ ≤ ((5*N:ℕ):ℝ)^m:=by exact_mod_cast Nat.pow_le_pow_left hP m
    _=(5:ℝ)^m*(dyScale b/dyScale a)^(m:ℝ):=by
      rw [Nat.cast_mul,mul_pow,Real.rpow_natCast,hE,mul_div_cancel_right₀ _ (dyScale_pos a).ne']
      norm_num

lemma stickyLocalC_gt {m:ℕ}(hm:0 < m):(5:ℝ)^m < stickyLocalC m:=by
  unfold stickyLocalC
  have hK:1 ≤ stickyWindowK m:=by unfold stickyWindowK;linarith [sticky_windowL_bound m,Nat.cast_nonneg (α:=ℝ) m]
  exact pow_lt_pow_left₀ (by linarith) (by norm_num) hm.ne'

theorem sticky_local_bad_endpoint_empty {k m:ℕ}(hm:0 < m)(P:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(η:ℝ):
    stickyLocalBad P θ j (m:ℝ) η=∅:=by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨pq,hpq,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨ha,hb,hba,hRatio⟩:=localScalePairs_mem.mp hpq
  have H:stickyLocalC m*(dyScale pq.2/dyScale pq.1)^(m:ℝ) ≤ 
    (fiberCount P θ p (dyScale pq.1) (dyScale pq.2):ℝ):=(highFiberSet_mem.mp hp).2
  have hB:=dyadic_fiberCount_bound P θ p pq.1 pq.2 hba
  exact (mul_lt_mul_of_pos_right (stickyLocalC_gt hm) (Real.rpow_pos_of_pos (div_pos (dyScale_pos _) (dyScale_pos _)) _)).not_le (H.trans hB)

/-- For every strict exponent above the fiber dimension the entire
global high set is empty at fine scales. Actual geometric base. -/
theorem stickyAverage_above_dimension {k m:ℕ}(s t σ:ℝ)(hσ:(m:ℝ) < σ):StickyAverage k m s t σ:=by
  have hTail:∀ᶠ j:ℕ in atTop,(5:ℝ)^m*(dyScale j)^(σ-(m:ℝ)) < 1:=
    ((dyScale_pos_power_zero (sub_pos.mpr hσ)).const_mul ((5:ℝ)^m)).eventually (gt_mem_nhds (by simp:(5:ℝ)^m*0 < 1))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hTail
  refine ⟨1,by norm_num,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hGap:(5:ℝ)^m*(δ⁻¹)^(m:ℝ) < δ^(-σ):=by
    have H:=(mul_lt_mul_of_pos_right (hJ j hj) (Real.rpow_pos_of_pos hδ (-σ)))
    change (5:ℝ)^m*δ^(σ-(m:ℝ))*δ^(-σ) < 1*δ^(-σ) at H
    rw [mul_assoc,←Real.rpow_add hδ,show σ-(m:ℝ)+ -σ= -(m:ℝ) by ring,one_mul] at H
    rw [Real.inv_rpow hδ.le,←Real.rpow_neg hδ.le]
    exact H
  have hEmpty:∀i∈F,highFiberSet P (center i) δ 1 (δ^(-σ))=∅:=by
    intro i hi
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    have hA:δ^(-σ) ≤ (fiberCount P (center i) p δ 1:ℝ):=(highFiberSet_mem.mp hp).2
    have H:=dyadic_fiberCount_bound P (center i) p j 0 (Nat.zero_le j)
    change (fiberCount P (center i) p δ 1:ℝ) ≤ (5:ℝ)^m*(1/δ)^(m:ℝ) at H
    rw [one_div] at H
    exact hGap.not_le (hA.trans H)
  change (∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-σ))) μ) ≤ δ^1
  have H0:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-σ))) μ)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hEmpty i hi]
    simp [finiteMass]
  rw [H0,Real.rpow_one]
  exact hδ.le

end
end R339.CSWZ
