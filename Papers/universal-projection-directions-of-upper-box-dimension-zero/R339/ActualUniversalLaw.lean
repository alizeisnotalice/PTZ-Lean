import R339.ActualExclusionBudgets
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def pairU {k:ℕ}(p:RationalPair k):NNReal:=Real.toNNReal (p.val.1:ℝ)
def pairT {k:ℕ}(p:RationalPair k):NNReal:=Real.toNNReal (p.val.2:ℝ)
lemma pairU_coe {k:ℕ}(p:RationalPair k):((pairU p:NNReal):ℝ)=(p.val.1:ℝ):=Real.coe_toNNReal _ (by exact_mod_cast p.property.1.le)
lemma pairT_coe {k:ℕ}(p:RationalPair k):((pairT p:NNReal):ℝ)=(p.val.2:ℝ):=Real.coe_toNNReal _ (by exact_mod_cast (p.property.1.trans p.property.2.1).le)
lemma pairU_pos {k:ℕ}(p:RationalPair k):0<(pairU p:ℝ):=by rw [pairU_coe];exact_mod_cast p.property.1
lemma pairUT_lt {k:ℕ}(p:RationalPair k):(pairU p:ℝ)<(pairT p:ℝ):=by rw [pairU_coe,pairT_coe];exact_mod_cast p.property.2.1
lemma pairTk_lt {k:ℕ}(p:RationalPair k):(pairT p:ℝ)<(k:ℝ):=by rw [pairT_coe];exact_mod_cast p.property.2.2

def LawPairProperty (k m B:ℕ)(gaps:ℕ→ℕ):Prop:=
  ∀p:RationalPair k,∀σ:Measure (Param (k+m)),IsProbabilityMeasure σ→
    σ (unitCube (k+m))ᶜ=0→Frostman σ (pairT p)→
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (pairU p:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ))

/-- Complete actual construction and all unit-cube Frostman sources.
The sole deep external dependency is the explicitly named finite-scale
CSWZ proposition, never asserted by axiom. All geometric, probabilistic,
measurable, countable and asymptotic bridges of the PTZ construction
have genuine proofs in the preceding modules. -/
theorem actual_universal_digit_law_of_CSWWZ {k m B:ℕ}(hk:0 < k)(hm:0 < m)(hB:3 ≤ B)
    (hExternal:CSWZDiscreteInput B k m):
    ∃gaps:ℕ→ℕ,(∀j,1 ≤ gaps j)∧Monotone gaps∧Tendsto gaps atTop atTop∧LawPairProperty k m B gaps:=by
  let D:=k*m
  have hD:0<D:=Nat.mul_pos hk hm
  let u:ℕ→NNReal:=fun i=>pairU (pairEnum hk i)
  let t:ℕ→NNReal:=fun i=>pairT (pairEnum hk i)
  let η:ℕ→ℝ:=fun i=>((t i:ℝ)-(u i:ℝ))/2
  have hη:∀i,0<η i:=fun i=>div_pos (sub_pos.mpr (pairUT_lt _)) (by norm_num)
  have hInput:∀M i:ℕ,∃ε c:ℝ,∃J:ℕ,0<ε∧0<c∧
      ∀N≥J,FiniteProjectionAt B k m N (spreadBeta D B M) ε c (t i) (η i):=by
    intro M i
    exact hExternal (spreadBeta D B M) (t i) (η i) (spreadBeta_pos hD (by omega))
      ((pairU_pos (pairEnum hk i)).trans (pairUT_lt _)) (pairTk_lt _) (hη i)
  choose ε c Jmin hε hc hProj using hInput
  let K:ℝ:=((2*(m+2)+1:ℕ):ℝ)^k
  have hΘ:∀a:ℕ,∃L:ℕ,∀N≥L,∀i∈Finset.range (a+1),
    Jmin (a+1) i≤N ∧ ((a+1:ℕ):ℝ)*spreadConst D B (a+1)*((N:ℝ)+1)^10≤(baseScale B N)^(-ε (a+1) i)∧
      K*(baseScale B N)^(-(u i:ℝ))<c (a+1) i*(baseScale B N)^(η i-(t i:ℝ)):=by
    intro a
    apply eventually_atTop.mp
    apply (eventually_all_finset (Finset.range (a+1))).mpr
    intro i hi
    have h1:=eventually_ge_atTop (Jmin (a+1) i)
    have h2:=actual_exponential_absorb (by omega:0<B) (hε (a+1) i)
      (A:=((a+1:ℕ):ℝ)*spreadConst D B (a+1)) (by unfold spreadConst;positivity)
    have h3:=actual_projected_growth (by omega:0<B) (u:=(u i:ℝ)) (t:=(t i:ℝ)) (η:=η i)
      (C:=K) (by unfold η;linarith [pairUT_lt (pairEnum hk i)]) (hc (a+1) i)
    exact h1.and (h2.and h3)
  choose L hL using hΘ
  let gaps:=gapSchedule B L
  have hg:∀j,1 ≤ gaps j:=gapSchedule_pos B L
  have hmono:Monotone gaps:=gapSchedule_mono B L
  have hTop:Tendsto gaps atTop atTop:=gapSchedule_top (by omega:0<B) L
  refine ⟨gaps,hg,hmono,hTop,?_⟩
  intro p σ hInst hσ hFrost
  letI:IsProbabilityMeasure σ:=hInst
  obtain ⟨C,hC,hFrost⟩:=hFrost
  obtain ⟨i,hi⟩:=pairEnum_surjective hk p
  have hUi:u i=pairU p:=by unfold u;rw [hi]
  have hTi:t i=pairT p:=by unfold t;rw [hi]
  choose M₀ hM₀ using exists_nat_ge (max (4*binSlope (k+m) B) (4*C.toReal*(2:ℝ)^(pairT p:ℝ)*binSlope (k+m) B))
  have hStages:∀ᶠ N:ℕ in atTop,max (i+1) M₀≤ stageCount L N:=(stageCount_top L).eventually_ge_atTop _
  apply actual_badLimsup_receiver (by omega:0<B)
  filter_upwards [hStages,eventually_ge_atTop (1:ℕ),actual_loss_bound (d:=k+m) (by omega:0<B)] with N hStage hN hLoss
  let M:=stageCount L N
  have hM:0<M:=by unfold M;omega
  have hMGap:gaps (B*N)=M:=by
    unfold gaps
    rw [gapSchedule_base (by omega:0<B)]
    exact max_eq_right (by omega:1≤M)
  have hMN:L (M-1)≤N:=stageCount_threshold hM
  have hI:i∈Finset.range ((M-1)+1):=by apply Finset.mem_range.mpr;omega
  have H:=hL (M-1) N hMN i hI
  rw [Nat.sub_add_cancel (by omega:1≤M),hUi,hTi] at H
  have hMreal:(M₀:ℝ)≤(M:ℝ):=by exact_mod_cast (show M₀≤M by omega)
  have hM1:4*binSlope (k+m) B≤(M:ℝ):=(le_max_left _ _).trans (hM₀.trans hMreal)
  have hM2:4*C.toReal*(2:ℝ)^(pairT p:ℝ)*binSlope (k+m) B≤(M:ℝ):=(le_max_right _ _).trans (hM₀.trans hMreal)
  have hBudgets:=actual_stage_budgets hD (by omega:0<B) (by omega:0<N) C (pairT p) (ε M i) hM1 hM2 H.2.1
  dsimp only at hBudgets
  have hFinite:=hProj M i N H.1
  rw [hTi] at hFinite
  have hFinite' : FiniteProjectionAt B k m N (spreadBeta D B (gaps (B*N))) (ε M i) (c M i) (pairT p) (η i):=by
    rw [hMGap]
    exact hFinite
  have h1:spreadConst D B (gaps (B*N))*(binNumber (k+m) B N:ℝ)/(captureThreshold N)≤ (baseScale B N)^(-ε M i):=by
    rw [hMGap]
    exact hBudgets.1
  exact actual_one_scale_exclusion hD hB gaps hg hmono σ hσ (pairU p) (pairT p) C hC hFrost
    N (binNumber (k+m) B N) (by omega:0<N) (binNumber_pos (by omega:0<B) (by omega:0<N))
    (ε M i) (c M i) (η i) hFinite' hLoss h1 hBudgets.2.1 hBudgets.2.2 H.2.2
end
end R339.Actual
