import R17.ActualGridBumpBound

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

variable {Y J:Type*} [MeasurableSpace Y] [Fintype J] (μ:Measure Y)

lemma cancellationInput_abs_raw (w:ℕ→J→J→ℝ) (f F:J→ActualDensity μ)
    (hw:∀k p q,0≤w k p q) (hf:∀q y,|(f q).val y|≤(F q).val y):
    ∀k q y,|(cancellationInput μ w f k q).val y|≤(rawMultiscaleDensity μ w F k q).val y:=by
  intro k
  induction k with
  | zero=>exact hf
  | succ k ih=>
    intro p y
    change |∑q,w k p q*(cancellationResidual μ w f k q).val y|≤
      ∑q,w k p q*(rawMultiscaleDensity μ w F k q).val y
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro q _
    rw [abs_mul,abs_of_nonneg (hw k p q)]
    apply mul_le_mul_of_nonneg_left _ (hw k p q)
    have H:|(cancellationResidual μ w f k q).val y|≤|(cancellationInput μ w f k q).val y|:=by
      have H:|(cancellationResidual μ w f k q).val y|+|(cancellationError μ w f k q).val y|=
        |(cancellationInput μ w f k q).val y|:=(actualDensitySplit μ _).norm_split y
      linarith [abs_nonneg ((cancellationError μ w f k q).val y)]
    exact H.trans (ih q y)

variable {d:ℕ} [Nonempty (Fin d)]

lemma gridCancellation_abs_bound {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ)
    (hbox:∀y,f y≠0→∀i,|y i|≤s₀*(M:ℝ))
    (k:ℕ) (q:LatticeIndex d M) (y:X d):
    |(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y|≤|f y|∧
    |(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y|≤|f y|:=by
  let w:=@actualGridWeight d s₀ M
  let F:=gridFineDensities hf hI hs M
  let G:=gridFineDensities hf.abs hI.abs hs M
  have hFG:∀q y,|(F q).val y|≤(G q).val y:=by
    intro q y
    change |tensorHat s₀ q.1 y*f y|≤tensorHat s₀ q.1 y*|f y|
    rw [abs_mul,abs_of_nonneg (tensorHat_nonneg _ _ _)]
  have HI:=cancellationInput_abs_raw volume w F G (fun k p q=>interpolationCoeff_nonneg _ _ _) hFG k q y
  have Hraw:(rawMultiscaleDensity volume w G k q).val y=tensorHat (physicalScale s₀ k) q.1 y*|f y|:=
    gridScalar_raw_identity hf.abs hI.abs hs M (fun y hy=>hbox y (fun h=>hy (by simp [h]))) k q y
  rw [Hraw] at HI
  have Hhat:tensorHat (physicalScale s₀ k) q.1 y≤1:=by
    unfold tensorHat
    exact prod_le_one (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _)
  have HI':|(cancellationInput volume w F k q).val y|≤|f y|:=
    HI.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right Hhat (abs_nonneg _))
  have Hsplit:|(cancellationResidual volume w F k q).val y|+|(cancellationError volume w F k q).val y|=
       |(cancellationInput volume w F k q).val y|:=(actualDensitySplit volume _).norm_split y
  constructor
  · exact (by linarith [abs_nonneg ((cancellationError volume w F k q).val y)] :
      |(cancellationResidual volume w F k q).val y|≤|(cancellationInput volume w F k q).val y|).trans HI'
  · exact (by linarith [abs_nonneg ((cancellationResidual volume w F k q).val y)] :
      |(cancellationError volume w F k q).val y|≤|(cancellationInput volume w F k q).val y|).trans HI'

lemma localErrorPacket_abs_bound {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool)
    (hbox:∀y,f y≠0→∀i,|y i|≤s₀*(M:ℝ)) (j:GridPacketIndex d M k) (y:X d):
    |localErrorPacket hf hI hs M k S good j y|≤|f y|:=by
  cases j with
  | inl q=>
    change |if q∈S∧good q=false then (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0|≤|f y|
    split_ifs
    · exact (gridCancellation_abs_bound hf hI hs M hbox k q y).1
    · simp
  | inr t=>
    change |if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0|≤|f y|
    split_ifs
    · have hc:0≤composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2:=
        composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _
      have hc1:composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2≤1:=by
        rw [actualGrid_composedCoeff hs M k t.2.1.val (Nat.le_of_lt_succ t.2.1.isLt)]
        unfold tensorHat
        exact prod_le_one (fun _ _=>hat_nonneg _) (fun _ _=>hat_le_one _)
      rw [abs_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (gridCancellation_abs_bound hf hI hs M hbox t.2.1.val t.2.2 y).2 hc).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (abs_nonneg (f y))
    · simp

/-- Every actual local packet belongs to a uniformly bounded ambient
cell around its receiver centre, including fine descendants. This
uses the actual composed hat weight, not an arbitrary fine-support
assumption. -/
theorem localErrorPacket_receiver_support {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (c:X d) {L:ℝ} (hL:0≤L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i|≤L*physicalScale s₀ k)
    (j:GridPacketIndex d M k):
    ∀y∈Function.support (localErrorPacket hf hI hs M k S good j),∀i,
      |y i-c i|≤(L+2)*physicalScale s₀ k:=by
  intro y hy i
  cases j with
  | inl q=>
    have hq:q∈S∧good q=false:=by
      by_contra H
      exact hy (by simp [localErrorPacket,H])
    have Hy:= (actualGrid_cancellation_support hf hI hs M k q).1
      (show y∈Function.support (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val from
        by simpa [localErrorPacket,hq] using hy)
    have Hd:=tensorHat_support_coordinate (physicalScale_pos hs k) Hy i
    exact (abs_sub_le _ (gridCenter (physicalScale s₀ k) q.1 i) _).trans
      ((add_le_add Hd.le (hS q hq.1 i)).trans (by linarith [physicalScale_pos hs k]))
  | inr t=>
    let l:=t.2.1.val
    let q:=t.1
    let z:=t.2.2
    have hq:q∈S:=by by_contra H;exact hy (by simp [localErrorPacket,q,H])
    have hp:composedCoeff (actualGridWeight s₀ M) k l q z≠0:=by
      intro H
      exact hy (by simp [localErrorPacket,q,l,z,hq,H])
    have hz:y∈Function.support (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l z).val:=by
      intro H
      exact hy (by simp [localErrorPacket,q,l,z,hq,H])
    have hfine: y∈Function.support (tensorHat (physicalScale s₀ l) z.1):=
      (actualGrid_cancellation_support hf hI hs M l z).2 hz
    have hmono:physicalScale s₀ l≤physicalScale s₀ k:=physicalScale_mono hs (Nat.le_of_lt_succ t.2.1.isLt)
    have Hd1:=tensorHat_support_coordinate (physicalScale_pos hs l) hfine i
    have Hd2:|gridCenter (physicalScale s₀ l) z.1 i-gridCenter (physicalScale s₀ k) q.1 i|<physicalScale s₀ k:=by
      rw [actualGrid_composedCoeff hs M k l (Nat.le_of_lt_succ t.2.1.isLt)] at hp
      exact tensorHat_support_coordinate (physicalScale_pos hs k) hp i
    have H1:=abs_sub_le (y i) (gridCenter (physicalScale s₀ l) z.1 i) (c i)
    have H2:=abs_sub_le (gridCenter (physicalScale s₀ l) z.1 i) (gridCenter (physicalScale s₀ k) q.1 i) (c i)
    have H3:=hS q hq i
    change |y i-gridCenter (physicalScale s₀ l) z.1 i|<physicalScale s₀ l at Hd1
    linarith only [H1,H2,H3,Hd1,Hd2,hmono]

end
end R17
