import R17.GeneralSampleSupport
namespace R17
open MeasureTheory Set Real Metric Finset Filter
open scoped ENNReal NNReal BigOperators Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Arbitrary compact bands inside the physical dyadic receiver scales,
with a common attained radius to link consecutive levels. This is the
sole radius interface needed by multiscale history; clipped compact
intervals will instantiate it without asserting their variation monotonic. -/
structure GeneralBandSchedule (s₀:ℝ) (N:ℕ) (L:ℝ) where
  J:ℕ→Set ℝ
  w:ℕ→ℝ
  compact:∀k,IsCompact (J k)
  nonempty:∀k,(J k).Nonempty
  sub:∀k,J k⊆dyadicBand s₀ N L k
  current:∀k,w k∈J k
  previous:∀k,0<k→k≤N→w k∈J (k-1)

variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable {s₀ L:ℝ} {N:ℕ}

def generalDyadicG (F:I→GeneralPair d B ρ δ) (S:GeneralBandSchedule s₀ N L)
    (g:X d→ℝ) (k:ℕ):X d→ℝ:=generalFiniteBand F g (S.J k)

def generalDyadicW (F:I→GeneralPair d B ρ δ) (S:GeneralBandSchedule s₀ N L)
    (g:X d→ℝ) (k:ℕ):X d→ℝ:=generalFiniteBand F g ({S.w k}:Set ℝ)

lemma GeneralBandSchedule.positive (S:GeneralBandSchedule s₀ N L) (hs:0<s₀) (hLp:0<L)
    (k:ℕ) {r:ℝ} (hr:r∈S.J k):0<r:=
  (dyadicRadius_pos hs hLp N k).trans_le (S.sub k hr).1

lemma GeneralBandSchedule.upper (S:GeneralBandSchedule s₀ N L) (k:ℕ) {r:ℝ}
    (hr:r∈S.J k):r≤2*dyadicRadius s₀ N L k:=(S.sub k hr).2

lemma generalDyadicW_current (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g) (k:ℕ) (x:X d):
    generalDyadicW F S g k x≤generalDyadicG F S g k x:=by
  apply generalFiniteBand_mono_radius F hρ hg isCompact_singleton
    (Set.singleton_nonempty _) (S.compact k)
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact S.current k

lemma generalDyadicW_previous (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g) {k:ℕ}
    (hk:0<k) (hkN:k≤N) (x:X d):
    generalDyadicW F S g k x≤generalDyadicG F S g (k-1) x:=by
  apply generalFiniteBand_mono_radius F hρ hg isCompact_singleton
    (Set.singleton_nonempty _) (S.compact (k-1))
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact S.previous k hk hkN

lemma generalDyadicG_fullBand (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hCover:(⋃k∈(Finset.range (N+1):Set ℕ),S.J k)=J):
    blockMaximum (generalDyadicG F S g) 0 N=generalFiniteBand F g J:=by
  funext x
  apply le_antisymm
  · obtain ⟨k,hk,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) (generalDyadicG F S g) x
    change blockMaximum (generalDyadicG F S g) 0 N x=generalDyadicG F S g k x at he
    rw [he]
    apply generalFiniteBand_mono_radius F hρ hg (S.compact k) (S.nonempty k) hJ
    intro r hr
    rw [←hCover]
    exact Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),hr⟩
  · obtain ⟨idx,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
    have hr:p.1∈J:=hp.1
    rw [←hCover] at hr
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr
    rw [he]
    exact (generalFiniteBand_ge_value F hg (S.compact k) idx x ⟨hr',hp.2⟩).trans
      (blockMaximum_ge (generalDyadicG F S g) (i:=0) (k:=N) (j:=k) (Nat.zero_le k)
        (by have H:=mem_range.mp hk;omega) x)

def fullGeneralBandSchedule {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N:ℕ):
    GeneralBandSchedule s₀ N L where
  J:=dyadicBand s₀ N L
  w:=fun k=>2*dyadicRadius s₀ N L k
  compact:=fun _=>isCompact_Icc
  nonempty:=dyadicBand_nonempty hs hL N
  sub:=fun _=>subset_rfl
  current:=fun k=>⟨by linarith [dyadicRadius_pos hs hL N k],le_rfl⟩
  previous:=by
    intro k hk _
    have H:=dyadicRadius_half s₀ N L (k-1)
    rw [show k-1+1=k by omega] at H
    exact ⟨by linarith [H],by linarith [H,dyadicRadius_pos hs hL N (k-1)]⟩
end
end R17
