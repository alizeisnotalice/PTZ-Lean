import R17.GridPacketWitness

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

lemma cancellationResidual_norm_eq_abs {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
    (f:ActualDensity μ):
    (∫y,|(actualResidual μ f).val y| ∂μ)=|(∫ y,f.val y ∂μ)| := by
  let S:=actualDensitySplit μ f
  change (∫y,|S.rem y| ∂μ)=_
  by_cases h:0≤∫y,f.val y ∂μ
  · simp_rw [abs_of_nonneg (S.rem_nonneg h _)]
    rw [S.rem_mass,abs_of_nonneg h]
  · have hn:=le_of_not_ge h
    simp_rw [abs_of_nonpos (S.rem_nonpos hn _)]
    rw [integral_neg,S.rem_mass,abs_of_nonpos hn]

lemma localPacketCost_inl {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (q:LatticeIndex d M):
    errorCost (localErrorWitness hf hI hs M k S good (Sum.inl q))=
      if q∈S ∧ good q=false then
        ∫y,|(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y| ∂volume
      else 0:=by
  unfold errorCost
  change Real.sqrt (1:ℝ)*(∫y,|localErrorPacket hf hI hs M k S good (Sum.inl q) y| ∂volume)=_
  rw [Real.sqrt_one,one_mul]
  by_cases h:q∈S∧good q=false
  · simp [localErrorPacket,h]
  · simp [localErrorPacket,h]

lemma localPacketCost_inr_le {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M):
    errorCost (localErrorWitness hf hI hs M k S good (Sum.inr t))≤
      if t.1∈S then (3/4:ℝ)^(k-t.2.1.val)*composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        ∫y,|(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y| ∂volume
      else 0:=by
  unfold errorCost
  change Real.sqrt (packetScale s₀ (Sum.inr t))*(∫y,|localErrorPacket hf hI hs M k S good (Sum.inr t) y| ∂volume)≤_
  by_cases h:t.1∈S
  · rw [if_pos h]
    have hc:=composedCoeff_nonneg (actualGridWeight s₀ M)
      (fun _ _ _=>interpolationCoeff_nonneg _ _ _) k t.2.1.val t.1 t.2.2
    simp only [localErrorPacket,h,if_true,abs_mul,abs_of_nonneg hc,integral_const_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (packetScale_sqrt_le hs t)
      (mul_nonneg hc (integral_nonneg fun _=>abs_nonneg _))
  · rw [if_neg h]
    simp [localErrorPacket,h]

/-- Exact source charge of every constructed local packet, with
fine descendant errors paid by the geometric square-root level
factor. Coarse bad cells pay only their actual scalar residual mass. -/
theorem localPacketCost_sum {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool):
    (∑i:GridPacketIndex d M k,errorCost (localErrorWitness hf hI hs M k S good i))≤
      (∑q∈S.filter (fun q=>good q=false),
        ∫y,|(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y| ∂volume)+
      ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
        composedCoeff (actualGridWeight s₀ M) k l q z*
        ∫y,|(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l z).val y| ∂volume := by
  let ρ:=fun q:LatticeIndex d M=>∫y,|(cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y| ∂volume
  let β:=fun (l:ℕ) (q:LatticeIndex d M)=>∫y,|(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) l q).val y| ∂volume
  let C:=composedCoeff (@actualGridWeight d s₀ M)
  rw [Fintype.sum_sum_type]
  simp_rw [localPacketCost_inl]
  have Hρ:(∑q,if q∈S ∧ good q=false then ρ q else 0)=∑q∈S.filter (fun q=>good q=false),ρ q:=by
    rw [sum_filter]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    simp [hq]
  have Hβ:=sum_le_sum (s:=(univ:Finset (LatticeIndex d M×Fin (k+1)×LatticeIndex d M)))
    (fun t _=>localPacketCost_inr_le hf hI hs M k S good t)
  refine (add_le_add_left Hβ _).trans_eq ?_
  change (∑q,if q∈S∧good q=false then ρ q else 0)+
    (∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then
      (3/4:ℝ)^(k-t.2.1.val)*C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0)=_
  rw [Hρ]
  congr 1
  rw [Fintype.sum_prod_type,←sum_subset (subset_univ S) (fun q _ hnot=>by simp [hnot])]
  apply sum_congr rfl
  intro q hq
  rw [Fintype.sum_prod_type]
  simp only [if_pos hq,mul_assoc,←mul_sum]
  exact Fin.sum_univ_eq_sum_range (fun l:ℕ=>(3/4:ℝ)^(k-l)*∑z,C k l q z*β l z) (n:=k+1)

end
end R17
