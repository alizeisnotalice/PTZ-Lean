import Caloric.ActualSelectionOldEntrance

/-! Actual physical delay charges on complete-tail first run and each
later selected run. Source-only; exact mathematical inequalities in
ENNReal, with genuine conditional selected-frame proof. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000

lemma selectionHazard_le_one (x:ℝ) : renewalHazardWeight x ≤ 1 := by
  unfold renewalHazardWeight
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_nonneg _))).trans_eq ENNReal.ofReal_one

lemma selection_sqrt_payment {r:ℝ} (hr:0≤r) (d W:ℝ≥0∞)
    (hBig:d≤ENNReal.ofReal (65536*r)*W) (hOne:d≤W) :
    d≤ENNReal.ofReal (256*√r)*W := by
  have hS:0≤256*√r:=by positivity
  have hSq:(256*√r)^2=65536*r:=by
    rw [mul_pow,Real.sq_sqrt hr];norm_num
  by_cases h:256*√r≤1
  · have hb:65536*r≤256*√r:=by
      rw [←hSq]
      nlinarith [mul_nonneg hS (sub_nonneg.mpr h)]
    exact hBig.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) W)
  · have hb:1≤256*√r:=le_of_not_ge h
    exact hOne.trans (by simpa only [ENNReal.ofReal_one,one_mul] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) W))

/-- First run payment with literal 2^8 sqrt(lambda/H). -/
theorem selection_first_run_payment {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f){H:ℝ}(hH:0<H):
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ s.val
    let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
    (∫⁻v,F v*renewalHazardWeight ((U v).toReal/H^2)∂renewalExperimentLaw n)≤
      ENNReal.ofReal (256*√(√(renewalListScale (2*K) a s.val)/H))*
      ∫⁻v,F v∂renewalExperimentLaw n:=by
  intro U F
  apply selection_sqrt_payment (by positivity : 0≤√(renewalListScale (2*K) a s.val)/H)
  · simpa only [mul_div_assoc] using selection_experiment_first_hazard_bound hK ha κ hC hCn hx₀ s f hf hH
  · apply lintegral_mono
    intro v
    have hv:F v*renewalHazardWeight ((U v).toReal/H^2)≤F v*1:=
      mul_le_mul_right (selectionHazard_le_one _) (F v)
    simpa only [mul_one] using hv

/-- Selected correction run from m to i. All prefix events include the
ACTUAL chosen index i at the previous contact; they are measurable in
that stopped Wiener past, exactly the requirement of the full frame law. -/
theorem selection_prefix_run_payment_open {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (P:List (Fin (n+1)))(m i:Fin (n+1))(hD:(P++[m,i]).Pairwise (fun a b=>b<a))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hOpenZero:∀w t,¬selectionTailOpen (2*K) a m.val w t→f (w,t)=0)
    {H:ℝ}(hH:0<H):
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ i.val
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m.val
    let W:=renewalActualChainWeight (B:=2*K) a κ C x₀ f (P++[m,i])
    (∫⁻v,W v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)∂renewalExperimentLaw n)≤
      ENNReal.ofReal (256*√(√(renewalListScale (2*K) a i.val)/H))*
      renewalActualChainMass (B:=2*K) a κ C x₀ f (P++[m,i]) := by
  intro U T W
  let L:=P++[m,i]
  let M:=renewalChainM L
  let I:=renewalChainI L
  have hA:=renewal_chain_arrays_last P m i hD
  have h:=selection_experiment_delay_bound hK ha κ hC hCn x₀
    (le_of_lt hA.2.2.2) (Nat.le_of_lt_succ m.isLt) M I hA.1 f hf hOpenZero hH
  let S : Fin (L.length-1)→RenewalExperiment n→ℝ≥0∞ :=
    fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
  let G : RenewalExperiment n→ℝ≥0∞ := {v|renewalElapsedFinite S T U v}.indicator
    (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
  have hG : G =ᵐ[renewalExperimentLaw n] W :=
    renewalActualChainWeight_finite_ae hK ha κ hC hCn x₀ f L m i
  have hEq : (fun v=>G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)) =ᵐ[renewalExperimentLaw n]
      (fun v=>W v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)) := by
    filter_upwards [hG] with v hv
    rw [hv]
  change (∫⁻v,G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2) ∂renewalExperimentLaw n)≤_
    *∫⁻v,G v∂renewalExperimentLaw n at h
  rw [lintegral_congr_ae hEq,lintegral_congr_ae hG] at h
  change _ ≤ _ * (∫⁻v,W v∂renewalExperimentLaw n)
  apply selection_sqrt_payment (by positivity : 0≤√(renewalListScale (2*K) a i.val)/H)
  · simpa only [mul_div_assoc] using h
  · apply lintegral_mono
    intro v
    have hv:W v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)≤W v*1:=
      mul_le_mul_right (selectionHazard_le_one _) (W v)
    simpa only [mul_one] using hv

/-- Exact pathwise subadditivity of the physical exponential defect
on concatenated nonnegative intervals. -/
theorem selectionHazard_add_le {u v:ℝ} (hu:0≤u) (hv:0≤v) :
    renewalHazardWeight (u+v)≤renewalHazardWeight u+renewalHazardWeight v := by
  have hU:0≤1-Real.exp (-u):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hV:0≤1-Real.exp (-v):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  unfold renewalHazardWeight
  rw [←ENNReal.ofReal_add hU hV]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_add,Real.exp_add]
  nlinarith [mul_nonneg hU hV]

/-- If at a finite current tail contact no older clock is open, that
contact is already in the complete original target. The actual first
hit of all clocks therefore equals the current first hit. -/
theorem selection_terminal_elapsed_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (v:RenewalExperiment n)(m:Fin (n+1))
    (hFin:renewalExperimentElapsed B a κ C x₀ m.val v≠⊤)
    (hTerminal:∀i,¬renewalActualStep (B:=B) a κ C x₀ v m i):
    renewalExperimentElapsed B a κ C x₀ 0 v=renewalExperimentElapsed B a κ C x₀ m.val v:=by
  let z:SpaceTime 1:=(renewalIncomingPoint κ C x₀ v,timeMake v.2.1)
  let p:=v.2.2.2
  let D:=renewalTailDomain B a v.1 C m.val
  let Ω:=renewalTailDomain B a v.1 C 0
  let T:=exitTime .forward D z p
  let t:=T.toNNReal
  have hT:T≠⊤:=hFin
  let y:=trajectory .forward z p t
  have hy:y∉D:=(exitTime_isLeast (renewalTailDomain_open B a _ hC m.val) hT).1
  have hc:=(renewalTailDomain_notMem_iff hB ha v.1 C m.val y).mp hy
  have hTime : timeValue y.2 = v.2.1+T.toReal := by
    simp [y,z,trajectory,clockTime,timeValue_make,t,ENNReal.toReal]
  have hOlder : ∀i:Fin (n+1), i<m → ¬renewalActualOpenAt
      ((v.2.1+T.toReal)/renewalListScale B a i.val) (v.1 i) := by
    intro i hi hOpen
    let A:Finset (Fin (n+1)):=Finset.univ.filter (fun k=>k<m ∧
      renewalActualOpenAt ((v.2.1+T.toReal)/renewalListScale B a k.val) (v.1 k))
    have hA:A.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hOpen⟩⟩
    let k:=A.min' hA
    have hk: k<m ∧ renewalActualOpenAt ((v.2.1+T.toReal)/renewalListScale B a k.val) (v.1 k):=
      (Finset.mem_filter.mp (A.min'_mem hA)).2
    apply hTerminal k
    refine ⟨hk.1,hk.2,?_⟩
    intro b hb hbo
    have hMem:b∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.trans hk.1,hbo⟩
    exact (not_le_of_gt hb) (A.min'_le b hMem)
  have hFull:y∉Ω:=by
    apply (renewalTailDomain_notMem_iff hB ha v.1 C 0 y).mpr
    refine ⟨hc.1,?_⟩
    intro i _
    by_cases hi:i<m
    · rw [hTime]
      exact hOlder i hi
    · exact hc.2 i (le_of_not_gt hi)
  have hUpper:exitTime .forward Ω z p≤T:=by
    rw [←ENNReal.coe_toNNReal hT]
    exact (exitTime_le_iff_hit (renewalTailDomain_open B a _ hC 0) z p t).mpr ⟨t,le_rfl,hFull⟩
  exact le_antisymm hUpper (renewalExperimentElapsed_nested hB ha κ hC x₀ (Nat.zero_le m.val) v)

end Caloric.Actual
