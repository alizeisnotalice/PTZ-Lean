import R256.ActualBinaryBlock
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {α:Type*} [Fintype α] [DecidableEq α]
def kernelNodeMean (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (w:List α) : H :=
  kernelAverage q (N-w.length) w F
def kernelTerminalVariation (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (p:List α) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (fun k=>kernelNodeMean q N F (p.take k)) 0 N
theorem kernelTerminalVariation_lt_top (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (p:List α) :
    kernelTerminalVariation q N F p<⊤ :=
  (discreteIntervalLux_le_totalVariation _ N).trans_lt ENNReal.ofReal_lt_top
theorem binaryTerminalVariation_lt_top (N:ℕ) (F:List Bool→H) (p:List Bool) :
    binaryTerminalVariation N F p<⊤ :=
  (discreteIntervalLux_le_totalVariation _ N).trans_lt ENNReal.ofReal_lt_top
theorem decodeBlocks_prefix (L:ℕ) (d:List α→List Bool→α) (N k:ℕ) (p:List Bool)
    (hp:p.length=N*L) (hk:k≤N) :
    (decodeBlocks L d N [] p).take k=decodeBlocks L d k [] (p.take (k*L)) := by
  let a:=p.take (k*L)
  let b:=p.drop (k*L)
  have ha : a.length=k*L := by
    dsimp [a]
    rw [List.length_take,hp,min_eq_left (Nat.mul_le_mul_right _ hk)]
  have he : decodeBlocks L d N [] p=decodeBlocks L d (N-k) (decodeBlocks L d k [] a) b := by
    have H:=decodeBlocks_concat L d k (N-k) [] a b ha
    rw [Nat.add_sub_of_le hk] at H
    dsimp [a,b] at H
    rw [List.take_append_drop] at H
    exact H
  obtain ⟨c,hc,hcl⟩ := decodeBlocks_append L d (N-k) (decodeBlocks L d k [] a) b
  rw [he,hc,List.take_append_of_le_length (by rw [decodeBlocks_length]; simp),
    List.take_of_length_le (by rw [decodeBlocks_length]; simp)]
theorem binaryNodeMean_block (L:ℕ) (d:List α→List Bool→α) (N k:ℕ) (F:List α→H)
    (p:List Bool) (hp:p.length=N*L) (hk:k≤N) :
    binaryNodeMean (N*L) (fun r=>F (decodeBlocks L d N [] r)) (p.take (k*L))=
      kernelNodeMean (binaryKernel L d) N F ((decodeBlocks L d N [] p).take k) := by
  let a:=p.take (k*L)
  have ha : a.length=k*L := by
    dsimp [a]
    rw [List.length_take,hp,min_eq_left (Nat.mul_le_mul_right _ hk)]
  let w:=decodeBlocks L d k [] a
  have hw:w.length=k := by simp [w,decodeBlocks_length]
  rw [decodeBlocks_prefix L d N k p hp hk]
  change binaryNodeMean _ _ a=kernelNodeMean _ _ _ w
  unfold binaryNodeMean kernelNodeMean
  rw [ha,hw,←Nat.sub_mul]
  have he : (fun r=>F (decodeBlocks L d N [] (a++r)))=
      (fun r=>F (decodeBlocks L d (N-k) w r)) := by
    funext r
    have H:=decodeBlocks_concat L d k (N-k) [] a r ha
    rw [Nat.add_sub_of_le hk] at H
    rw [H]
  rw [he,kernelAverage_binary_blocks]
theorem actual_discreteLux_subsequence_le (m z:ℕ→H) (τ:ℕ→ℕ) (N M:ℕ)
    (hτ:StrictMono τ) (hM:∀ k≤N,τ k≤M) (hz:∀ k≤N,m k=z (τ k)) :
    discreteIntervalLux orliczPsi m 0 N≤discreteIntervalLux orliczPsi z 0 M := by
  unfold discreteIntervalLux
  apply iSup_le
  intro n
  apply iSup_le
  intro π
  split_ifs with hπ
  · let r:=τ∘π
    have hr : StrictMono r := hτ.comp hπ.1
    have hrI (i:Fin (n+1)) : r i∈Icc (0:ℕ) M := ⟨Nat.zero_le _,hM _ (hπ.2 i).2⟩
    refine le_iSup_of_le n (le_iSup_of_le r ?_)
    rw [if_pos ⟨hr,hrI⟩]
    have he (i:Fin (n+1)) : m (π i)=z (r i) := hz _ (hπ.2 i).2
    simp [luxPartition,modular,increment,he]
  · exact bot_le
theorem kernelVariation_binary_block_le (L:ℕ) (hL:0<L) (d:List α→List Bool→α)
    (N:ℕ) (F:List α→H) (p:List Bool) (hp:p.length=N*L) :
    kernelTerminalVariation (binaryKernel L d) N F (decodeBlocks L d N [] p)≤
      binaryTerminalVariation (N*L) (fun r=>F (decodeBlocks L d N [] r)) p := by
  unfold kernelTerminalVariation binaryTerminalVariation
  exact actual_discreteLux_subsequence_le _ _ (fun k=>k*L) N (N*L)
    (fun i j h=>Nat.mul_lt_mul_of_pos_right h hL)
    (fun k hk=>Nat.mul_le_mul_right _ hk)
    (fun k hk=>(binaryNodeMean_block L d N k F p hp hk).symm)
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
theorem actual_kernel_dyadic_strong2 (L:ℕ) (hL:0<L) (d:List α→List Bool→α)
    (N:ℕ) (F:List α→H) :
    kernelAverage (binaryKernel L d) N []
      (fun p=>(kernelTerminalVariation (binaryKernel L d) N F p).toReal^2)
    ≤binaryCriticalD*kernelAverage (binaryKernel L d) N [] (fun p=>‖F p‖^2) := by
  let F' := fun p=>F (decodeBlocks L d N [] p)
  let G := fun p=>(binaryTerminalVariation (N*L) F' p).toReal^2
  let K := fun p=>‖F' p‖^2
  have H := actual_binary_terminal_strong2 (N*L) F'
  have hG : (∫⁻ p:BinaryLeaf (N*L),(binaryTerminalVariation (N*L) F' p.val)^2 ∂binaryLeafMeasure (N*L))=
      ENNReal.ofReal (binaryAverage (N*L) G) := by
    rw [←actual_binaryAverage_lintegral (N*L) G (fun p=>sq_nonneg _)]
    apply lintegral_congr
    intro p
    simp [G,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (binaryTerminalVariation_lt_top (N*L) F' p.val).ne]
  rw [hG,actual_binaryAverage_lintegral (N*L) K (fun p=>sq_nonneg _),
    ←ENNReal.ofReal_mul binaryCriticalD_nonneg] at H
  have hK : 0≤binaryAverage (N*L) K := by
    refine (le_of_eq (binaryAverage_const (N*L) 0).symm).trans ?_
    exact binaryAverage_mono _ _ _ (fun p hp=>sq_nonneg _)
  have hH := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg binaryCriticalD_nonneg hK)).mp H
  rw [←kernelAverage_binary_blocks L d N [],binaryVectorAverage_real,
    ←kernelAverage_binary_blocks L d N [],binaryVectorAverage_real]
  apply le_trans ?_ hH
  apply binaryAverage_mono
  intro p hp
  have h := ENNReal.toReal_mono (binaryTerminalVariation_lt_top (N*L) F' p).ne
    (kernelVariation_binary_block_le L hL d N F p hp)
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h _
end
end R256.Actual
