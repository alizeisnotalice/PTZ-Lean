import R339.ActualOneScaleExclusion
import R339.BorelCantelli
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

abbrev RationalPair (k:ℕ):= {p:ℚ×ℚ // 0<p.1 ∧ p.1<p.2 ∧ p.2<(k:ℚ)}
def rationalPairDefault {k:ℕ}(hk:0<k):RationalPair k:=
  ⟨(1/4,1/2),by norm_num; exact lt_of_lt_of_le (by norm_num: (1/2:ℚ)<1) (by exact_mod_cast hk)⟩
def pairEnum {k:ℕ}(hk:0<k)(i:ℕ):RationalPair k:=
  ((Encodable.decode i : Option (RationalPair k))).getD (rationalPairDefault hk)
lemma pairEnum_surjective {k:ℕ}(hk:0<k):Function.Surjective (pairEnum hk):=by
  intro p
  refine ⟨Encodable.encode p,?_⟩
  simp [pairEnum,Encodable.encodek]

lemma baseScale_rpow_two (B N:ℕ)(s:ℝ):
    (baseScale B N)^s=(2:ℝ)^(-((B*N:ℕ):ℝ)*s):=by
  unfold baseScale dyScale
  rw [inv_pow,←Real.rpow_natCast,←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
lemma spreadConst_ge_one {D B M:ℕ}(hD:0<D)(hB:0<B):1≤spreadConst D B M:=by
  unfold spreadConst
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (spreadBeta_pos hD hB).le (Nat.cast_nonneg _))

lemma actual_exponential_absorb {B:ℕ}(hB:0<B){ε A:ℝ}(hε:0<ε)(hA:0≤A):
    ∀ᶠN:ℕ in atTop,A*((N:ℝ)+1)^10≤(baseScale B N)^(-ε):=by
  have hb:0<(B:ℝ)*ε:=mul_pos (by exact_mod_cast hB) hε
  obtain ⟨J,hJ⟩:=exists_threshold_exponential_domination (ε:=(B:ℝ)*ε) (A:=A*2^10) hb
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with N hN hN1
  have hNr:1≤(N:ℝ):=by exact_mod_cast hN1
  have H:=hJ N hN
  rw [baseScale_rpow_two]
  push_cast
  have he: -((B:ℝ)*(N:ℝ))*(-ε)=(N:ℝ)*((B:ℝ)*ε):=by ring
  rw [he]
  refine (show A*((N:ℝ)+1)^10≤A*2^10*(N:ℝ)^10 from ?_).trans H
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hA

lemma actual_projected_growth {B:ℕ}(hB:0<B){u t η c C:ℝ}(hGap:u<t-η)(hc:0<c):
    ∀ᶠN:ℕ in atTop,C*(baseScale B N)^(-u)<c*(baseScale B N)^(η-t):=by
  have hBu:(B:ℝ)*u<(B:ℝ)*(t-η):=mul_lt_mul_of_pos_left hGap (by exact_mod_cast hB)
  -- Use the proven ordinary exponential separation with midpoint
  -- chosen so its upper exponent is B(t−η).
  obtain ⟨J,hJ⟩:=cswz_projection_contradiction (u:=(B:ℝ)*u)
    (t:=2*((B:ℝ)*(t-η))-(B:ℝ)*u) (by linarith) hc (C2:=C)
  filter_upwards [eventually_ge_atTop J] with N hN
  have H:=hJ N hN
  simp_rw [baseScale_rpow_two]
  push_cast
  have e1: -((B:ℝ)*(N:ℝ))*(-u)=(N:ℝ)*((B:ℝ)*u):=by ring
  have e2: -((B:ℝ)*(N:ℝ))*(η-t)=(N:ℝ)*(((B:ℝ)*u+(2*((B:ℝ)*(t-η))-(B:ℝ)*u))/2):=by ring
  rw [e1,e2]
  exact H

/-- Strict threshold tiling with stages increasing only after all
finitely many required asymptotic inequalities become valid. -/
def thresholdSeq (L:ℕ→ℕ):ℕ→ℕ
  | 0 => max 1 (L 0)
  | a+1=>max (thresholdSeq L a+1) (L (a+1))
lemma thresholdSeq_strict (L:ℕ→ℕ):StrictMono (thresholdSeq L):=by
  apply strictMono_nat_of_lt_succ
  intro a
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
lemma thresholdSeq_le (L:ℕ→ℕ)(a:ℕ):L a≤thresholdSeq L a:=by
  cases a <;> exact le_max_right _ _
def stageCount (L:ℕ→ℕ)(N:ℕ):ℕ:=prefixCount (thresholdSeq L) (thresholdSeq_strict L) N
lemma stageCount_mono (L:ℕ→ℕ):Monotone (stageCount L):=by
  intro i j hij
  unfold stageCount
  apply Nat.find_min'
  exact hij.trans_lt (prefixCount_spec (thresholdSeq L) (thresholdSeq_strict L) j)
lemma stageCount_top (L:ℕ→ℕ):Tendsto (stageCount L) atTop atTop:=by
  rw [tendsto_atTop_atTop]
  intro i
  refine ⟨thresholdSeq L i,fun N hN=>?_⟩
  apply le_of_not_gt
  intro h
  have H:=prefixCount_spec (thresholdSeq L) (thresholdSeq_strict L) N
  exact H.not_le ((thresholdSeq_strict L).monotone h.le |>.trans hN)
def gapSchedule (B:ℕ)(L:ℕ→ℕ)(j:ℕ):ℕ:=max 1 (stageCount L (j/B))
lemma gapSchedule_pos (B:ℕ)(L:ℕ→ℕ)(j:ℕ):1≤gapSchedule B L j:=le_max_left _ _
lemma gapSchedule_mono (B:ℕ)(L:ℕ→ℕ):Monotone (gapSchedule B L):=fun i j h=>
  max_le_max le_rfl (stageCount_mono L (Nat.div_le_div_right h))
lemma gapSchedule_top {B:ℕ}(hB:0<B)(L:ℕ→ℕ):Tendsto (gapSchedule B L) atTop atTop:=by
  apply tendsto_atTop_mono (fun j=>le_max_right 1 (stageCount L (j/B)))
  apply (stageCount_top L).comp
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N*B,fun j hj=>?_⟩
  exact (Nat.le_div_iff_mul_le hB).mpr hj
lemma stageCount_threshold {L:ℕ→ℕ}{N:ℕ}(h:0<stageCount L N):
    L (stageCount L N-1)≤N:=by
  refine (thresholdSeq_le L _).trans ?_
  exact prefixCount_inside (thresholdSeq L) (thresholdSeq_strict L) N _ (Nat.sub_lt h (by norm_num))
lemma gapSchedule_base {B:ℕ}(hB:0<B)(L:ℕ→ℕ)(N:ℕ):
    gapSchedule B L (B*N)=max 1 (stageCount L N):=by
  unfold gapSchedule; rw [Nat.mul_div_cancel_left _ hB]

end
end R339.Actual
