import R17.GridErrorPackets

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)]

def packetScale (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):ℝ :=
  match i with
  | Sum.inl _=>1
  | Sum.inr t=>physicalScale s₀ t.2.1.val/physicalScale s₀ k

def packetAnchor (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):X d:=
  match i with
  | Sum.inl q=>gridCenter (physicalScale s₀ k) q.1
  | Sum.inr t=>gridCenter (physicalScale s₀ t.2.1.val) t.2.2.1

lemma packetScale_pos {s₀:ℝ} (hs:0<s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    0<packetScale s₀ i:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    exact div_pos (physicalScale_pos hs _) (physicalScale_pos hs _)

lemma packetScale_le_one {s₀:ℝ} (hs:0<s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    packetScale s₀ i≤1:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    apply (div_le_one (physicalScale_pos hs _)).mpr
    apply physicalScale_mono hs
    exact Nat.le_of_lt_succ t.2.1.isLt

/-- Explicit local signed error packet supplies all actual hypotheses
of the single-scale reverse-gradient theorem. No assumed local measure
decomposition remains; each norm and support saving comes from
the constructed finite grid cancellation. -/
def localErrorWitness {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k):
    DensityError (localErrorPacket hf hI hs M k S good i) (physicalScale s₀ k*(d:ℝ)) where
  integrable:=localError_integrable hf hI hs M k S good i
  scale:=packetScale s₀ i
  scale_pos:=packetScale_pos hs i
  scale_le:=packetScale_le_one hs i
  anchor:=packetAnchor s₀ i
  support_diameter:=by
    intro y hy
    cases i with
    | inl q =>
      have h: y∈Function.support (tensorHat (physicalScale s₀ k) q.1):=by
        by_cases hb:q∈S ∧ good q=false
        · exact (actualGrid_cancellation_support hf hI hs M k q).1 (by
            simpa [localErrorPacket,hb] using hy)
        · exact (hy (by simp [localErrorPacket,hb])).elim
      simpa [packetScale,packetAnchor,mul_comm] using tensorHat_radius_bound (physicalScale_pos hs k) h
    | inr t =>
      let l:=t.2.1.val
      let q:=t.2.2
      have h:y∈Function.support (tensorHat (physicalScale s₀ l) q.1):=by
        by_cases hq:t.1∈S
        · apply (actualGrid_cancellation_support hf hI hs M l q).2
          intro hz
          apply hy
          simp [localErrorPacket,hq,l,q] at hz ⊢
          exact Or.inr hz
        · exact (hy (by simp [localErrorPacket,hq])).elim
      have he:physicalScale s₀ k*(d:ℝ)*packetScale s₀ (.inr t)=
          (d:ℝ)*physicalScale s₀ l:=by
        unfold packetScale l
        field_simp [(physicalScale_pos hs k).ne']
        ring
      rw [he]
      exact tensorHat_radius_bound (physicalScale_pos hs l) h
  zero_mass:=by
    intro hscale
    cases i with
    | inl q => exact ((lt_irrefl (1:ℝ)) hscale).elim
    | inr t =>
      by_cases hq:t.1∈S
      · simp only [localErrorPacket,hq,if_true,integral_const_mul,cancellationError_zero,mul_zero]
      · simp [localErrorPacket,hq]

lemma packetScale_sqrt_le {s₀:ℝ} (hs:0<s₀) {M k:ℕ} (t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M):
    Real.sqrt (packetScale s₀ (.inr t))≤(3/4:ℝ)^(k-t.2.1.val):=by
  let l:=t.2.1.val
  have hk:l≤k:=Nat.le_of_lt_succ t.2.1.isLt
  have he:packetScale s₀ (.inr t)=(1/2:ℝ)^(k-l):=by
    change s₀*(2:ℝ)^l/(s₀*(2:ℝ)^k)=(1/2:ℝ)^(k-l)
    have ht:(k-l)+l=k:=Nat.sub_add_cancel hk
    have hpow:(2:ℝ)^k=2^(k-l)*2^l:=(congrArg (fun n:ℕ=>(2:ℝ)^n) ht.symm).trans (pow_add _ _ _)
    rw [hpow,div_pow,one_pow]
    field_simp [hs.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
    ring
  have hsqrt:∀m:ℕ,Real.sqrt ((1/2:ℝ)^m)=(Real.sqrt (1/2))^m:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [he,hsqrt]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num) _

end
end R17
