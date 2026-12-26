import R256.ActualIntervalLux
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Absolute continuity of the actual critical Luxemburg variation on
short real intervals, from its actual finite integral envelope. This is a
deterministic receiver: no stochastic martingale conclusion assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def psiDoublingConstant : ℝ := max 1 (4*(1+Real.log 2)/((3/4)/(1+Real.log 2)))

theorem psiDoublingConstant_one_le : 1≤psiDoublingConstant := le_max_left _ _

theorem psi_doubling (u : ℝ) (hu : 0≤u) :
    orliczPsi (2*u)≤psiDoublingConstant*orliczPsi u := by
  rcases eq_or_lt_of_le hu with rfl|hu'
  · simp
  let A : ℝ := 1+Real.log 2
  let c : ℝ := (3/4)/A
  have hA : 0<A := by dsimp [A]; linarith [Real.log_pos (by norm_num : 1<(2:ℝ))]
  have hc : 0<c := by dsimp [c]; positivity
  have hu2 : 0<2*u := by positivity
  have hLu := orliczL_pos hu'
  have hL2 := orliczL_pos hu2
  have hhalf := orliczL_half_le hu2
  rw [show 2*u/2=u by ring] at hhalf
  have hhalf' : orliczL u≤A*orliczL (2*u) := hhalf
  have hcomp : (2*u)^2/orliczL (2*u)≤(4*A)*(u^2/orliczL u) := by
    apply (div_le_iff₀ hL2).2
    calc
      _ = 4*u^2 := by ring
      _ = (4*u^2/orliczL u)*orliczL u := by field_simp
      _ ≤ (4*u^2/orliczL u)*(A*orliczL (2*u)) :=
        mul_le_mul_of_nonneg_left hhalf' (by positivity)
      _ = _ := by ring
  have hlower : c*(u^2/orliczL u)≤orliczPsi u := orliczPsi_ge hu'
  have hcK : 4*A/c≤psiDoublingConstant := le_max_right _ _
  calc
    _ ≤ (2*u)^2/orliczL (2*u) := orliczPsi_le hu2
    _ ≤ (4*A)*(u^2/orliczL u) := hcomp
    _ = (4*A/c)*(c*(u^2/orliczL u)) := by field_simp; ring
    _ ≤ (4*A/c)*orliczPsi u := mul_le_mul_of_nonneg_left hlower (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcK (psi_nonneg hu)

theorem psi_doubling_iterate (u : ℝ) (hu : 0≤u) (N : ℕ) :
    orliczPsi ((2:ℝ)^N*u)≤psiDoublingConstant^N*orliczPsi u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (2:ℝ)^(N+1)*u=2*((2:ℝ)^N*u) by rw [pow_succ]; ring]
    calc
      _ ≤ psiDoublingConstant*orliczPsi ((2:ℝ)^N*u) := psi_doubling _ (by positivity)
      _ ≤ psiDoublingConstant*(psiDoublingConstant^N*orliczPsi u) :=
        mul_le_mul_of_nonneg_left ih (zero_le_one.trans psiDoublingConstant_one_le)
      _ = _ := by rw [pow_succ]; ring

/-- Genuine all-u enlargement, for every positive Luxemburg normalization. -/
theorem psi_all_scale (t : ℝ) (ht : 0<t) :
    ∃ K : ℝ,1≤K ∧ ∀ u≥0,orliczPsi (u/t)≤K*orliczPsi u := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : 1<(2:ℝ))
  refine ⟨psiDoublingConstant^N,one_le_pow₀ psiDoublingConstant_one_le,fun u hu=>?_⟩
  have hb : u/t≤(2:ℝ)^N*u := by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hN.le hu
  exact (actual_psi_monotone (show u/t∈Ici 0 from div_nonneg hu ht.le)
    (show (2:ℝ)^N*u∈Ici 0 from mul_nonneg (by positivity) hu) hb).trans (psi_doubling_iterate u hu N)

theorem scaled_allocationPhi_le (m : ℝ→H) {t K : ℝ} (hK : 0≤K)
    (h : ∀ u≥0,orliczPsi (u/t)≤K*orliczPsi u) (x : ℝ) :
    allocationPhi (fun u=>orliczPsi (u/t)) m x≤ENNReal.ofReal K*allocationPhi orliczPsi m x := by
  unfold allocationPhi
  refine iSup_le (fun k=>iSup_le (fun s=>iSup_le (fun v=>?_)))
  have henv : windowTermPhi orliczPsi m k s v x≤
      ⨆ k : ℕ,⨆ s : Icc (0:ℝ) 1,⨆ v : Icc (0:ℝ) 1,windowTermPhi orliczPsi m k s v x :=
    le_iSup_of_le k (le_iSup_of_le s (le_iSup_of_le v le_rfl))
  apply le_trans _ (mul_le_mul_left' henv _)
  unfold windowTermPhi
  split_ifs with hw
  · rw [←ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left (h _ (norm_nonneg (m v-m s))) (show 0≤(2:ℝ)^k by positivity)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using H
  · exact bot_le

/-- Real measure-theoretic uniform small-set integral. This proof is
independent of any stochastic hypothesis and handles unbounded densities. -/
theorem actual_lintegral_small_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω→ℝ≥0∞) (hf : Measurable f) (hfin : (∫⁻ x,f x ∂μ)≠⊤)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ S : Set Ω,μ S≤ENNReal.ofReal δ →
      ∫⁻ x in S,f x ∂μ ≤ ENNReal.ofReal ε := by
  let F := fun n : ℕ=>fun x=>if (n:ℝ≥0∞)<f x then f x else 0
  have hFm (n : ℕ) : Measurable (F n) := hf.piecewise (measurableSet_lt measurable_const hf) measurable_const
  have hFle (n : ℕ) : ∀ᵐ x ∂μ,F n x≤f x := Eventually.of_forall (fun x=>by unfold F; split_ifs <;> simp)
  have hpoint : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hf hfin] with x hx
    obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hx.ne
    have hEq : (fun n=>F n x)=ᶠ[atTop] (fun _ : ℕ=>(0:ℝ≥0∞)) := by
      change ∀ᶠ n in atTop,F n x=0
      rw [eventually_atTop]
      refine ⟨N,fun n hn=>?_⟩
      have H : f x≤(n:ℝ≥0∞) := hN.le.trans (by exact_mod_cast hn)
      simp [F,not_lt_of_ge H]
    exact tendsto_const_nhds.congr' hEq.symm
  have hT : Tendsto (fun n=>∫⁻ x,F n x ∂μ) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence f hFm hFle hfin hpoint
    simpa using H
  have hev := (tendsto_order.1 hT).2 (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let δ := ε/(2*(N+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun S hS=>?_⟩
  have hbound (x : Ω) : f x≤(N:ℝ≥0∞)+F N x := by
    unfold F
    split_ifs with H
    · exact le_add_left (le_refl _)
    · simpa using le_of_not_gt H
  have hNδ : (N:ℝ≥0∞)*ENNReal.ofReal δ≤ENNReal.ofReal (ε/2) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  calc
    _ ≤ ∫⁻ x in S,(N:ℝ≥0∞)+F N x ∂μ := lintegral_mono hbound
    _ = (N:ℝ≥0∞)*μ S+∫⁻ x in S,F N x ∂μ := by
      rw [lintegral_add_left measurable_const,setLIntegral_const]
    _ ≤ (N:ℝ≥0∞)*ENNReal.ofReal δ+∫⁻ x,F N x ∂μ :=
      add_le_add (mul_le_mul_left' hS _) (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ ≤ ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) := add_le_add hNδ (hN N le_rfl).le
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

theorem lengthPhi_subinterval_partition (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {n : ℕ}
    {a b : ℝ} (ha : 0≤a) (hb : b≤1)
    (π : Fin (n+1) → ℝ) (hπ : StrictMono π) (hmem : ∀ i, π i ∈ Icc a b) :
    (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖)) ≤
      2 * ∫⁻ x in Icc a b, allocationPhi Φ m x := by
  calc (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖))
      ≤ ∑ i : Fin n, 2 * ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        apply Finset.sum_le_sum
        intro i hi
        exact lengthPhi_interval Φ hΦ m (ha.trans (hmem i.castSucc).1) ((hmem i.succ).2.trans hb) (hπ (Fin.castSucc_lt_succ i))
    _ = 2 * ∑ i : Fin n, ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        rw [Finset.mul_sum]
    _ = 2 * ∫⁻ x in ⋃ i : Fin n, Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        congr 1
        rw [lintegral_iUnion (fun i => measurableSet_Ioo)]
        · rw [tsum_fintype]
        · intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : i.succ ≤ j.castSucc := by
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hx.2.trans' hy.1)
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : j.succ ≤ i.castSucc := by
              change j.val + 1 ≤ i.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hy.2.trans' hx.1)
    _ ≤ _ := by
        apply mul_le_mul_left'
        apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨(hmem i.castSucc).1.trans hi.1.le,hi.2.le.trans (hmem i.succ).2⟩

/-- Uniform short-window vanishing of the actual Luxemburg variation,
for every path with finite true allocation envelope. This is stronger
than mere finiteness of the variation and supplies first-crossing
continuity in the stochastic proof. -/
theorem actual_short_intervalLux (m : ℝ→H)
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤) :
    ∀ t>0,∃ δ>0,∀ a b : ℝ,0≤a→a≤b→b≤1→b-a≤δ →
      intervalLux orliczPsi m a b≤ENNReal.ofReal t := by
  intro t ht
  obtain ⟨K,hK,hscale⟩ := psi_all_scale t ht
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F := allocationPhi (fun u=>orliczPsi (u/t)) m
  have hFm : Measurable F := measurable_allocationPhi _ _
  have hfs : (∫⁻ x,F x ∂μ)≠⊤ := by
    have hle : ∫⁻ x,F x ∂μ ≤ ENNReal.ofReal K*∫⁻ x,allocationPhi orliczPsi m x ∂μ := by
      rw [←lintegral_const_mul _ (measurable_allocationPhi _ _)]
      exact lintegral_mono (scaled_allocationPhi_le m (zero_le_one.trans hK) hscale)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  obtain ⟨δ,hδ,hsmall⟩ := actual_lintegral_small_set μ F hFm hfs (1/2) (by norm_num)
  refine ⟨δ,hδ,fun a b ha hab hb hlen=>?_⟩
  have hS : Icc a b⊆Icc (0:ℝ) 1 := fun x hx=>⟨ha.trans hx.1,hx.2.trans hb⟩
  have hμ : μ (Icc a b)≤ENNReal.ofReal δ := by
    unfold μ
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hS,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hlen
  have hI := hsmall (Icc a b) hμ
  have hI' : ∫⁻ z in Icc a b,F z≤ENNReal.ofReal (1/2) := by
    unfold μ at hI
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hS] at hI
    exact hI
  apply intervalLux_le_of_partitions_modular _ m ht
  intro n π hπ hmem
  have H := lengthPhi_subinterval_partition (fun u=>orliczPsi (u/t))
    (fun u hu=>psi_nonneg (div_nonneg hu ht.le)) m ha hb π hπ hmem
  change (∑ i : Fin n,ENNReal.ofReal (orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t)))≤
    2*∫⁻ z in Icc a b,F z at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>psi_nonneg (div_nonneg (norm_nonneg _) ht.le))] at H
  have h2 : 2*ENNReal.ofReal (1/2)=1 := by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp (H.trans (h2 ▸ mul_le_mul_left' hI' 2))

/-- Finiteness and uniform continuity of the accumulated path variation,
using only the integrated allocation envelope and actual path continuity. -/
theorem actual_accumulated_intervalLux_continuous (m : ℝ→H)
    (hm : ContinuousOn m (Icc 0 1))
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤) :
    (∀ t∈Icc (0:ℝ) 1,intervalLux orliczPsi m 0 t≠⊤) ∧
      UniformContinuousOn (fun t=>(intervalLux orliczPsi m 0 t).toReal) (Icc 0 1) := by
  have hfull : intervalLux orliczPsi m 0 1≠⊤ := by
    rw [intervalLux_unit]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (actual_continuousLux_unit m (ENNReal.mul_ne_top (by norm_num) hfin))
  have hfinite (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : intervalLux orliczPsi m 0 t≠⊤ :=
    ne_top_of_le_ne_top hfull (intervalLux_mono _ m (fun x hx=>⟨hx.1,hx.2.trans ht.2⟩))
  refine ⟨hfinite,?_⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hshort⟩ := actual_short_intervalLux m hfin (ε/2) (by positivity)
  refine ⟨δ,hδ,fun x hx y hy hdist=>?_⟩
  have hdir (a b : ℝ) (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
      (hab : a≤b) (hlen : b-a≤δ) :
      dist (intervalLux orliczPsi m 0 a).toReal (intervalLux orliczPsi m 0 b).toReal<ε := by
    let U := intervalLux orliczPsi m 0 a
    let V := intervalLux orliczPsi m 0 b
    have hUV : U≤V := intervalLux_mono _ m (fun z hz=>⟨hz.1,hz.2.trans hab⟩)
    have hV : V≤U+ENNReal.ofReal (ε/2) :=
      (intervalLux_subadditive m ha.1 hab (hm.mono (fun z hz=>⟨hz.1,hz.2.trans hb.2⟩))).trans
        (add_le_add_left (hshort a b ha.1 hab hb.2 hlen) _)
    have hUR : U.toReal≤V.toReal := ENNReal.toReal_mono (hfinite _ hb) hUV
    have hVR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite _ ha,ENNReal.ofReal_ne_top⟩) hV
    rw [ENNReal.toReal_add (hfinite _ ha) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hVR
    change dist U.toReal V.toReal<ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hUR)]
    linarith
  rcases le_total x y with hxy|hyx
  · exact hdir x y hx hy hxy (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at hdist; linarith)
  · rw [dist_comm]
    exact hdir y x hy hx hyx (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist; linarith)

end
end R256.Actual
