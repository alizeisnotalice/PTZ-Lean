import Caloric.ActualBrownianTail
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Algebra.Order.Floor.Semiring

/-! Continuous Brownian modification from actual raw Gaussian law.
No Chentsov theorem is assumed. The nested base-64 grid gives pointwise
Cauchy, locally controlled errors and true continuity. Draft source. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def dyadIndex (k : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ)*(64:ℝ)^k⌋₊

def dyadApprox (k : ℕ) (ω : RawBrownian) (t : ℝ≥0) : ℝ :=
  rawEval (dyadNode k (dyadIndex k t)) ω

theorem dyadApprox_measurable (k : ℕ) (t : ℝ≥0) :
    Measurable (fun ω=>dyadApprox k ω t) := rawEval_measurable _

theorem dyadThreshold_succ (k : ℕ) : dyadThreshold (k+1)=dyadThreshold k/2 := by
  unfold dyadThreshold
  rw [pow_succ]
  ring

theorem dyadThreshold_tendsto : Tendsto dyadThreshold atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadMesh_coe (k : ℕ) : (dyadMesh k:ℝ)=((64:ℝ)^k)⁻¹ := by
  unfold dyadMesh
  push_cast
  rw [one_div,inv_pow]

theorem dyadIndex_le_block {N k : ℕ} {t : ℝ≥0} (ht : t≤(N:ℝ≥0)) :
    dyadIndex k t≤N*64^k := by
  unfold dyadIndex
  have hh : (t:ℝ)*(64:ℝ)^k≤(N:ℝ)*64^k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have hf := Nat.floor_le (by positivity : 0≤(t:ℝ)*(64:ℝ)^k)
  exact_mod_cast hf.trans hh

theorem dyadIndex_nested_bounds (k : ℕ) (t : ℝ≥0) :
    64*dyadIndex k t≤dyadIndex (k+1) t ∧
      dyadIndex (k+1) t<64*(dyadIndex k t+1) := by
  let u : ℝ := (t:ℝ)*(64:ℝ)^k
  have hu : 0≤u := by unfold u; positivity
  have he : (t:ℝ)*(64:ℝ)^(k+1)=64*u := by unfold u;rw [pow_succ];ring
  unfold dyadIndex
  rw [he]
  change 64*⌊u⌋₊≤⌊64*u⌋₊ ∧ ⌊64*u⌋₊<64*(⌊u⌋₊+1)
  constructor
  · apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hu) (by norm_num)
  · apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one u) (by norm_num)

theorem dyadNode_error (k : ℕ) (t : ℝ≥0) :
    nndist (dyadNode k (dyadIndex k t):ℝ) (t:ℝ)≤dyadMesh k := by
  have hpos : 0<(64:ℝ)^k := by positivity
  have hmesh := dyadMesh_coe k
  have h₁ : (dyadIndex k t:ℝ)≤(t:ℝ)*(64:ℝ)^k :=
    Nat.floor_le (by positivity)
  have h₂ : (t:ℝ)*(64:ℝ)^k<(dyadIndex k t:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hlow : (dyadNode k (dyadIndex k t):ℝ)≤t := by
    unfold dyadNode
    push_cast
    rw [hmesh,←div_eq_mul_inv]
    exact (div_le_iff₀ hpos).mpr h₁
  have hhigh : (t:ℝ)-(dyadNode k (dyadIndex k t):ℝ)≤(dyadMesh k:ℝ) := by
    unfold dyadNode
    push_cast
    rw [hmesh]
    rw [←one_div]
    apply (le_div_iff₀ hpos).mpr
    field_simp [hpos.ne']
    linarith
  apply NNReal.coe_le_coe.mp
  rw [coe_nndist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hlow)]
  linarith

/-- Deterministic finite chaining across at most d adjacent grid sites. -/
theorem adjacent_chain (f : ℕ→ℝ) (i d : ℕ) {r : ℝ}
    (h : ∀ j<d,|f (i+j+1)-f (i+j)|≤r) :
    |f (i+d)-f i|≤(d:ℝ)*r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := h d (by omega)
    have hh := ih (fun j hj=>h j (by omega))
    calc
      _ ≤ |f (i+d+1)-f (i+d)|+|f (i+d)-f i| := by
        simpa [Nat.add_assoc] using abs_sub_le (f (i+d+1)) (f (i+d)) (f i)
      _ ≤ r+(d:ℝ)*r := add_le_add hd hh
      _ = _ := by push_cast;ring

theorem dyadGood_eventually_steps {ω : RawBrownian} (hg : ω∈dyadGood) (N : ℕ) :
    ∃ K : ℕ,∀ k≥K,∀ i<N*64^k,
      |rawEval (dyadNode k (i+1)) ω-rawEval (dyadNode k i) ω|≤dyadThreshold k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hg N)
  refine ⟨K,fun k hk i hi=>?_⟩
  by_contra! hbad
  exact (hK k hk) (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
    ⟨Finset.mem_range.mpr hi,hbad.le⟩⟩)

theorem dyadApprox_step {ω : RawBrownian} {N k : ℕ} {t : ℝ≥0}
    (ht : t≤(N:ℝ≥0))
    (h : ∀ i<N*64^(k+1),
      |rawEval (dyadNode (k+1) (i+1)) ω-rawEval (dyadNode (k+1) i) ω|
        ≤dyadThreshold (k+1)) :
    |dyadApprox (k+1) ω t-dyadApprox k ω t|≤64*dyadThreshold (k+1) := by
  let i := 64*dyadIndex k t
  let l := dyadIndex (k+1) t
  let f (j : ℕ) := rawEval (dyadNode (k+1) j) ω
  have hb := dyadIndex_nested_bounds k t
  have hil : i≤l := hb.1
  have hd : l-i≤64 := by unfold i l;omega
  have hl := dyadIndex_le_block (k:=k+1) ht
  have hchain := adjacent_chain f i (l-i) (r:=dyadThreshold (k+1)) (fun j hj=>by
    have hsum : i+j<N*64^(k+1) := by omega
    exact h (i+j) hsum)
  rw [Nat.add_sub_of_le hil] at hchain
  have hi : f i=dyadApprox k ω t := by
    unfold f i dyadApprox
    rw [dyadNode_nested]
  have he : f l=dyadApprox (k+1) ω t := rfl
  rw [hi,he] at hchain
  exact hchain.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
    (dyadThreshold_pos _).le)

theorem dyadApprox_tail {ω : RawBrownian} {N K k l : ℕ} {t : ℝ≥0}
    (ht : t≤(N:ℝ≥0)) (hK : K≤k) (hkl : k≤l)
    (h : ∀ j≥K,∀ i<N*64^j,
      |rawEval (dyadNode j (i+1)) ω-rawEval (dyadNode j i) ω|≤dyadThreshold j) :
    |dyadApprox l ω t-dyadApprox k ω t|≤64*(dyadThreshold k-dyadThreshold l) := by
  induction l with
  | zero =>
    have hk : k=0 := by omega
    subst k
    simp
  | succ l ih =>
    by_cases hk : k=l+1
    · subst k; simp
    · have hkl' : k≤l := by omega
      have hh := dyadApprox_step ht (h (l+1) (by omega))
      calc
        _ ≤ |dyadApprox (l+1) ω t-dyadApprox l ω t|+
            |dyadApprox l ω t-dyadApprox k ω t| := abs_sub_le _ _ _
        _ ≤ 64*dyadThreshold (l+1)+64*(dyadThreshold k-dyadThreshold l) :=
          add_le_add hh (ih hkl')
        _ = _ := by rw [dyadThreshold_succ];ring

theorem dyadApprox_cauchy {ω : RawBrownian} (hg : ω∈dyadGood) (t : ℝ≥0) :
    CauchySeq (fun k=>dyadApprox k ω t) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t:ℝ)
  have ht : t≤(N:ℝ≥0) := by exact_mod_cast hN.le
  obtain ⟨K,hK⟩ := dyadGood_eventually_steps hg N
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have hT : Tendsto (fun k=>64*dyadThreshold k) atTop (𝓝 0) := by
    simpa using dyadThreshold_tendsto.const_mul (64:ℝ)
  obtain ⟨k,hk⟩ := ((eventually_ge_atTop K).and
    ((tendsto_order.1 hT).2 ε hε)).exists
  refine ⟨k,?_⟩
  intro l hl
  have htail := dyadApprox_tail ht hk.1 hl hK
  rw [Real.dist_eq]
  exact htail.trans_lt (by linarith [hk.2,(dyadThreshold_pos l).le])

def dyadLimit (ω : RawBrownian) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun k=>dyadApprox k ω t)

theorem dyadLimit_tendsto {ω : RawBrownian} (hg : ω∈dyadGood) (t : ℝ≥0) :
    Tendsto (fun k=>dyadApprox k ω t) atTop (𝓝 (dyadLimit ω t)) :=
  (dyadApprox_cauchy hg t).tendsto_limUnder

theorem dyadLimit_error {ω : RawBrownian} (hg : ω∈dyadGood) {N K k : ℕ} {t : ℝ≥0}
    (ht : t≤(N:ℝ≥0)) (hK : K≤k)
    (h : ∀ j≥K,∀ i<N*64^j,
      |rawEval (dyadNode j (i+1)) ω-rawEval (dyadNode j i) ω|≤dyadThreshold j) :
    |dyadLimit ω t-dyadApprox k ω t|≤64*dyadThreshold k := by
  have hT := ((dyadLimit_tendsto hg t).sub_const (dyadApprox k ω t)).abs
  apply le_of_tendsto hT
  filter_upwards [eventually_ge_atTop k] with l hl
  have hh := dyadApprox_tail ht hK hl h
  exact hh.trans (by linarith [(dyadThreshold_pos l).le])

/-- Two lattice floor labels differ by at most one if their times are
less than one mesh apart, on the actual real nonnegative line. -/
theorem dyadApprox_close {ω : RawBrownian} {N k : ℕ} {s t : ℝ≥0}
    (hs : s≤(N:ℝ≥0)) (ht : t≤(N:ℝ≥0))
    (hclose : dist s t<(dyadMesh k:ℝ))
    (h : ∀ i<N*64^k,
      |rawEval (dyadNode k (i+1)) ω-rawEval (dyadNode k i) ω|≤dyadThreshold k) :
    |dyadApprox k ω s-dyadApprox k ω t|≤dyadThreshold k := by
  have ho : ∀ {u v : ℝ≥0},u≤v→dist u v<(dyadMesh k:ℝ)→
      dyadIndex k u≤dyadIndex k v ∧ dyadIndex k v≤dyadIndex k u+1 := by
    intro u v huv hd
    have hpow : 0<(64:ℝ)^k := by positivity
    have hm : (dyadMesh k:ℝ)*((64:ℝ)^k)=1 := by rw [dyadMesh_coe,inv_mul_cancel₀ hpow.ne']
    have hdist : (v:ℝ)-(u:ℝ)<(dyadMesh k:ℝ) := by
      change |(u:ℝ)-(v:ℝ)|<_ at hd
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast huv))] at hd
      linarith
    have hmul := mul_lt_mul_of_pos_right hdist hpow
    rw [hm,sub_mul] at hmul
    constructor
    · unfold dyadIndex
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast huv) hpow.le)
    · have hf : (u:ℝ)*(64:ℝ)^k<(dyadIndex k u:ℝ)+1 := Nat.lt_floor_add_one _
      have hflt : (v:ℝ)*(64:ℝ)^k<(dyadIndex k u:ℝ)+2 := by linarith
      have hh : dyadIndex k v<dyadIndex k u+2 := by
        unfold dyadIndex
        apply (Nat.floor_lt (by positivity)).mpr
        simpa [dyadIndex] using hflt
      omega
  have hordered : ∀ {u v : ℝ≥0},u≤v→v≤(N:ℝ≥0)→dist u v<(dyadMesh k:ℝ)→
      |dyadApprox k ω v-dyadApprox k ω u|≤dyadThreshold k := by
    intro u v huv hv hd
    obtain ⟨hlo,hhi⟩ := ho huv hd
    by_cases he : dyadIndex k v=dyadIndex k u
    · simp [dyadApprox,he,(dyadThreshold_pos k).le]
    · have he' : dyadIndex k v=dyadIndex k u+1 := by omega
      have hlim := dyadIndex_le_block (k:=k) hv
      have hstep := h (dyadIndex k u) (by omega)
      simpa [dyadApprox,he'] using hstep
  rcases le_total s t with hst|hts
  · rw [abs_sub_comm]
    exact hordered hst ht hclose
  · exact hordered hts hs (by rwa [dist_comm])

theorem dyadLimit_continuous {ω : RawBrownian} (hg : ω∈dyadGood) :
    Continuous (dyadLimit ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((t:ℝ)+1)
  have ht : t≤(N:ℝ≥0) := by exact_mod_cast (show (t:ℝ)≤N by linarith)
  obtain ⟨K,hK⟩ := dyadGood_eventually_steps hg N
  have hT : Tendsto (fun k=>129*dyadThreshold k) atTop (𝓝 0) := by
    simpa using dyadThreshold_tendsto.const_mul (129:ℝ)
  obtain ⟨k,hkk⟩ := ((eventually_ge_atTop K).and
    ((tendsto_order.1 hT).2 ε hε)).exists
  let δ := min 1 (dyadMesh k:ℝ)
  have hδ : 0<δ := lt_min (by norm_num) (by exact_mod_cast dyadMesh_pos k)
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hmesh : dist s t<(dyadMesh k:ℝ) := hs.trans_le (min_le_right _ _)
  have h1 : dist s t<1 := hs.trans_le (min_le_left _ _)
  have hsN : s≤(N:ℝ≥0) := by
    change |(s:ℝ)-(t:ℝ)|<1 at h1
    have hh := (abs_lt.mp h1).2
    exact_mod_cast (show (s:ℝ)≤N by linarith)
  have he₁ := dyadLimit_error hg hsN hkk.1 hK
  have he₂ := dyadLimit_error hg ht hkk.1 hK
  have hclose := dyadApprox_close hsN ht hmesh (hK k hkk.1)
  rw [Real.dist_eq]
  calc
    _ ≤ |dyadLimit ω s-dyadApprox k ω s|+|dyadApprox k ω s-dyadApprox k ω t|+
        |dyadApprox k ω t-dyadLimit ω t| := by
      calc
        _ ≤ |dyadLimit ω s-dyadApprox k ω s|+
            |dyadApprox k ω s-dyadLimit ω t| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [abs_sub_le (dyadApprox k ω s) (dyadApprox k ω t) (dyadLimit ω t)]
    _ ≤ 129*dyadThreshold k := by rw [abs_sub_comm (dyadApprox k ω t)];linarith
    _ < ε := hkk.2

/-- All paths now continuous. We only fill the null bad event by the
zero path, preserving every finite-dimensional law. -/
def regularRealPath (ω : RawBrownian) : C(ℝ≥0,ℝ) := by
  classical
  exact if hg : ω∈dyadGood then ⟨dyadLimit ω,dyadLimit_continuous hg⟩ else 0

theorem regularRealPath_eval_measurable (t : ℝ≥0) :
    Measurable (fun ω=>regularRealPath ω t) := by
  classical
  let F (k : ℕ) (ω : RawBrownian) : ℝ :=
    if ω∈dyadGood then dyadApprox k ω t else 0
  have hf (k : ℕ) : Measurable (F k) :=
    Measurable.ite dyadGood_measurable (dyadApprox_measurable k t) measurable_const
  apply measurable_of_tendsto_metrizable hf
  apply tendsto_pi_nhds.2
  intro ω
  by_cases hg : ω∈dyadGood
  · simpa [F,regularRealPath,hg] using dyadLimit_tendsto hg t
  · simpa [F,regularRealPath,hg] using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

theorem regularRealPath_measurable : Measurable regularRealPath :=
  ContinuousMap.measurable_iff_eval.mpr regularRealPath_eval_measurable


/-- Fixed-time approximation errors satisfy the same genuine Gaussian
bound; the limit therefore agrees almost surely with the original
coordinate at each specified real time. -/
theorem fixedTime_bad_mass (t : ℝ≥0) (k : ℕ) :
    rawBrownianMeasure {ω | dyadThreshold k≤|dyadApprox k ω t-rawEval t ω|}
      ≤96*(1/4096:ℝ≥0∞)^k := by
  have hl := rawBrownian_increment_law (dyadNode k (dyadIndex k t)) t
  have h := dyadNode_error k t
  have hr : ((nndist (dyadNode k (dyadIndex k t)) t):ℝ)≤(dyadMesh k:ℝ) := by
    exact_mod_cast h
  have hh := gaussian_abs_tail_power hl (dyadThreshold_pos k)
    (show 0<(dyadMesh k:ℝ) by exact_mod_cast dyadMesh_pos k) hr
  have he : 96*((dyadMesh k:ℝ)/dyadThreshold k^2)^3=96*(1/4096:ℝ)^k := by
    unfold dyadMesh dyadThreshold
    push_cast
    have hquot : (1/64:ℝ)^k/((1/2:ℝ)^k)^2=(1/16:ℝ)^k := by
      rw [←pow_mul,Nat.mul_comm k 2,pow_mul,←div_pow]
      norm_num
    rw [hquot,←pow_mul,Nat.mul_comm k 3,pow_mul]
    norm_num
  rw [he] at hh
  have hreal := ENNReal.ofReal_le_ofReal hh
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul (by norm_num : 0≤(96:ℝ)),
    ENNReal.ofReal_pow (by norm_num : 0≤(1/4096:ℝ))] at hreal
  simpa [dyadApprox] using hreal

theorem fixedTime_ae_tendsto (t : ℝ≥0) :
    ∀ᵐ ω ∂rawBrownianMeasure,
      Tendsto (fun k=>dyadApprox k ω t) atTop (𝓝 (rawEval t ω)) := by
  let A (k : ℕ) := {ω : RawBrownian | dyadThreshold k≤|dyadApprox k ω t-rawEval t ω|}
  have hs : (∑' k : ℕ,rawBrownianMeasure (A k))≠∞ := by
    have hh := ENNReal.tsum_le_tsum (fixedTime_bad_mass t)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at hh
    have hi : (1-(1/4096:ℝ≥0∞))≠0 := by
      rw [ne_eq,tsub_eq_zero_iff_le]
      norm_num
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr hi)) hh
  filter_upwards [ae_finite_setOfPred_mem (s:=A) hs] with ω hw
  have he : ∀ᶠ k in atTop,ω∉A k := by
    simpa [Nat.cofinite_eq_atTop] using hw.eventually_cofinite_notMem
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_ dyadThreshold_tendsto
  filter_upwards [he] with k hk
  rw [Real.dist_eq]
  exact (lt_of_not_ge hk).le

theorem regularRealPath_modification (t : ℝ≥0) :
    (fun ω=>regularRealPath ω t)=ᵐ[rawBrownianMeasure] rawEval t := by
  filter_upwards [dyadGood_ae,fixedTime_ae_tendsto t] with ω hg hT
  have hh := tendsto_nhds_unique (dyadLimit_tendsto hg t) hT
  simpa [regularRealPath,hg] using hh

/-- Actual probability on genuine continuous path space. -/
def realWienerMeasure : Measure C(ℝ≥0,ℝ) :=
  Measure.map regularRealPath rawBrownianMeasure

instance : IsProbabilityMeasure realWienerMeasure := by
  unfold realWienerMeasure
  exact (Measure.isProbabilityMeasure_map_iff regularRealPath_measurable.aemeasurable).2 inferInstance

theorem realWiener_brownian :
    IsBrownianReal (fun t (p : C(ℝ≥0,ℝ))=>p t) realWienerMeasure := by
  constructor
  · constructor
    intro I
    have hEval : Measurable (fun p : C(ℝ≥0,ℝ)=>I.restrict (fun t=>p t)) :=
      measurable_pi_iff.mpr (fun i=>ContinuousMap.measurable_eval (i:ℝ≥0))
    refine ⟨hEval.aemeasurable,?_⟩
    unfold realWienerMeasure
    rw [Measure.map_map hEval regularRealPath_measurable]
    have he : (fun ω=>I.restrict (fun t=>regularRealPath ω t))
        =ᵐ[rawBrownianMeasure] (fun ω=>I.restrict (rawEval · ω)) := by
      have h : ∀ᵐ ω ∂rawBrownianMeasure,∀ i : I,regularRealPath ω i=rawEval i ω :=
        ae_all_iff.mpr (fun i=>regularRealPath_modification i)
      filter_upwards [h] with ω hω
      exact funext hω
    change Measure.map (fun ω=>I.restrict (fun t=>regularRealPath ω t)) rawBrownianMeasure=_
    rw [Measure.map_congr he]
    exact (rawBrownian_preBrownian.hasLaw I).map_eq
  · exact ae_of_all _ fun p=>p.continuous

end Caloric.Actual
