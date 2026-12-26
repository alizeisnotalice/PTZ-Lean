import R339.CSWZPositiveCriticalTransfer
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma baseScale_one_mul (B j:ℕ):baseScale 1 (B*j)=baseScale B j:=by simp [baseScale]

lemma baseCell_reblock {d:ℕ}(B j:ℕ)(g:Fin d→ℕ):
    baseCell (2^B) j g=baseCell 2 (B*j) g:=by
  have H:(baseInv (2^B))^j=(baseInv 2)^(B*j):=by
    rw [←dyScale_eq_base B j,←show (baseInv 2)^(B*j)=dyScale (B*j) by
      simpa only [pow_one,one_mul] using (dyScale_eq_base 1 (B*j)).symm]
  ext x
  simp only [baseCell,H]
lemma cellUnion_reblock {d:ℕ}(B j:ℕ)(F:Finset (Fin d→ℕ)):
    cellUnion (2^B) j F=cellUnion 2 (B*j) F:=by
  unfold cellUnion
  simp only [baseCell_reblock]

lemma literalSpread_reblock {B j k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}{s C:ℝ}:
    LiteralSpread B j F s C↔LiteralSpread 1 (B*j) F s C:=by
  unfold LiteralSpread
  simp only [pow_one,one_mul,cellUnion_reblock]

lemma affineCellCount_reblock {B j k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    affineCellCount (B:=B) (N:=j) F P S=affineCellCount (B:=1) (N:=B*j) F P S:=by
  unfold affineCellCount directionCenter
  simp only [baseScale_one_mul]

/-- A genuine critical bound at ordinary dyadic scales yields exactly
the same bound on every fixed macro block size, with no extra cost. -/
theorem actual_critical_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:CriticalFurst 1 k m s η):
    CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj F hF hFC P hP hBox hPg hPF M hM S hS
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  rw [affineCellCount_reblock]
  have H:=hH (B*j) hj' F hF (by simpa only [pow_one,←cellUnion_reblock B j] using hFC)
    P hP hBox (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul]) M hM S (fun p hp=>by
      rw [baseScale_one_mul,←literalSpread_reblock]
      exact hS p hp)
  simpa only [baseScale_one_mul] using H

theorem PositiveKTFurst_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveKTFurst 1 k m s η):
    PositiveKTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  have H:=hH (B*j) hj' P hP hHalf (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul])
    M hM S hS (by simpa only [one_mul] using hDir) (by simpa only [one_mul,baseScale_one_mul] using hSp)
  simpa only [baseScale_one_mul,one_mul] using H

theorem PositiveCriticalFurst_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst 1 k m s η):
    PositiveCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  have H:=hH (B*j) hj' P hP hHalf (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul])
    M hM S hS (by simpa only [one_mul] using hDir) (by simpa only [one_mul,baseScale_one_mul] using hSp)
  simpa only [baseScale_one_mul,one_mul] using H
end
end R339.CSWZ
