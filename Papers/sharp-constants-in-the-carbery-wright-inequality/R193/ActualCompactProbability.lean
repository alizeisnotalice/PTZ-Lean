import R193.ActualLogConcavePL
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Actual compact space probability measures realized as normalized,
positive weak-dual states using Banach–Alaoglu and Riesz–Markov.
This is a mathematical compactness input for localization, not a model
assuming the existence of an extremizing geometric measure. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal CompactlySupported
noncomputable section

namespace CompactProbability

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev StateDual (X : Type*) [MetricSpace X] [CompactSpace X] := WeakDual ℝ C(X,ℝ)

/-- Actual positive normalized weak-dual states in the unit ball. -/
def states : Set (StateDual X) :=
  {Λ | ‖WeakDual.toNormedDual Λ‖≤1 ∧ Λ (1:C(X,ℝ))=1 ∧
    ∀ f:C(X,ℝ), 0≤f → 0≤Λ f}

theorem states_compact : IsCompact (states : Set (StateDual X)) := by
  let B : Set (StateDual X) := WeakDual.toNormedDual ⁻¹' Metric.closedBall 0 1
  have hB : IsCompact B := WeakDual.isCompact_closedBall ℝ (0:NormedSpace.Dual ℝ C(X,ℝ)) 1
  let N : Set (StateDual X) := {Λ | Λ (1:C(X,ℝ))=1}
  have hN : IsClosed N := isClosed_eq (WeakDual.eval_continuous (1:C(X,ℝ))) continuous_const
  let P : Set (StateDual X) := ⋂ f : {f:C(X,ℝ) // 0≤f}, {Λ | 0≤Λ f.val}
  have hP : IsClosed P := isClosed_iInter (fun f=>isClosed_le continuous_const (WeakDual.eval_continuous f.val))
  have he : (states : Set (StateDual X))=B∩(N∩P) := by
    ext Λ
    simp only [states,B,N,P,mem_setOf_eq,mem_inter_iff,mem_preimage,Metric.mem_closedBall,
      dist_zero_right,mem_iInter,Subtype.forall]
  rw [he]
  exact hB.inter_right (hN.inter hP)

def stateCCLinear (Λ : StateDual X) : C_c(X,ℝ)→ₗ[ℝ]ℝ where
  toFun f := Λ f.toContinuousMap
  map_add' f g := by
    change Λ (f.toContinuousMap+g.toContinuousMap)=Λ f.toContinuousMap+Λ g.toContinuousMap
    exact map_add _ _ _
  map_smul' a f := by
    change Λ (a•f.toContinuousMap)=a•Λ f.toContinuousMap
    exact map_smul _ _ _

theorem stateCCLinear_pos {Λ : StateDual X} (hΛ : Λ∈(states : Set (StateDual X))) :
    ∀ f:C_c(X,ℝ), 0≤f → 0≤stateCCLinear Λ f := by
  intro f hf
  exact hΛ.2.2 f.toContinuousMap hf

def stateMeasure (Λ : StateDual X) (hΛ : Λ∈(states : Set (StateDual X))) : Measure X :=
  RealRMK.rieszMeasure (stateCCLinear_pos hΛ)

theorem stateMeasure_integral (Λ : StateDual X) (hΛ : Λ∈(states : Set (StateDual X)))
    (f : C(X,ℝ)) : ∫ x, f x ∂stateMeasure Λ hΛ=Λ f := by
  let g : C_c(X,ℝ) := ⟨f,HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (stateCCLinear_pos hΛ) g

theorem stateMeasure_probability (Λ : StateDual X) (hΛ : Λ∈(states : Set (StateDual X))) :
    IsProbabilityMeasure (stateMeasure Λ hΛ) := by
  have h := stateMeasure_integral Λ hΛ (1:C(X,ℝ))
  rw [hΛ.2.1] at h
  have h' : (stateMeasure Λ hΛ).real univ=1 := by simpa [integral_const,smul_eq_mul] using h
  constructor
  have hf : stateMeasure Λ hΛ univ≠⊤ := by
    intro he
    simp [measureReal_def,he] at h'
  exact (ENNReal.toReal_eq_toReal_iff' hf ENNReal.one_ne_top).1 (by simpa [measureReal_def] using h')

/-- Actual integral functional of any probability on a compact metric
space. Sup norm bound gives a continuous linear functional. -/
def probabilityFunctional (μ : Measure X) [IsProbabilityMeasure μ] : NormedSpace.Dual ℝ C(X,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f=>∫ x, f x ∂μ
      map_add' := fun f g=>integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace g))
      map_smul' := fun a f=>by
        change (∫ x, a•f x ∂μ)=a•∫ x, f x ∂μ
        exact integral_smul a _ }
    1 (fun f=>by
      have hf : Integrable (fun x=>f x) μ := f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)
      calc
        ‖∫ x, f x ∂μ‖≤∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
        _≤∫ _, ‖f‖ ∂μ := integral_mono hf.norm (integrable_const ‖f‖)
          (fun x=>ContinuousMap.norm_coe_le_norm f x)
        _=1*‖f‖ := by simp)

def probabilityState (μ : Measure X) [IsProbabilityMeasure μ] : StateDual X :=
  NormedSpace.Dual.toWeakDual (probabilityFunctional μ)

theorem probabilityState_apply (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X,ℝ)) :
    probabilityState μ f=∫ x, f x ∂μ := rfl

theorem probabilityState_mem (μ : Measure X) [IsProbabilityMeasure μ] :
    probabilityState μ∈(states : Set (StateDual X)) := by
  refine ⟨?_,?_,?_⟩
  · change ‖probabilityFunctional μ‖≤1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f=>by
      change ‖∫ x, f x ∂μ‖≤1*‖f‖
      have hf : Integrable (fun x=>f x) μ := f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono hf.norm (integrable_const ‖f‖) (fun x=>ContinuousMap.norm_coe_le_norm f x)).trans_eq (by simp)))
  · rw [probabilityState_apply]
    simp
  · intro f hf
    rw [probabilityState_apply]
    exact integral_nonneg hf

abbrev State (X : Type*) [MetricSpace X] [CompactSpace X] :=
  {Λ:StateDual X // Λ∈(states : Set (StateDual X))}

instance : CompactSpace (State X) := isCompact_iff_compactSpace.mp states_compact

def law (Λ : State X) : Measure X := stateMeasure Λ.1 Λ.2

instance (Λ : State X) : IsProbabilityMeasure (law Λ) := stateMeasure_probability Λ.1 Λ.2

theorem law_integral (Λ : State X) (f : C(X,ℝ)) :
    ∫ x, f x ∂law Λ=Λ.1 f := stateMeasure_integral Λ.1 Λ.2 f

theorem state_evaluation_continuous (f : C(X,ℝ)) : Continuous (fun Λ : State X=>Λ.1 f) :=
  (WeakDual.eval_continuous f).comp continuous_subtype_val

def cutoffClosed (A : Set X) (N : ℕ) : C(X,ℝ) := by
  classical
  exact if A.Nonempty then
    ⟨fun x=>max (1-(N:ℝ)*Metric.infDist x A) 0,
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt A))).max continuous_const⟩
  else 0

theorem cutoffClosed_bounds (A : Set X) (N : ℕ) (x : X) :
    0≤cutoffClosed A N x ∧ cutoffClosed A N x≤1 := by
  unfold cutoffClosed
  split_ifs with h
  · change 0≤max (1-(N:ℝ)*Metric.infDist x A) 0 ∧ max (1-(N:ℝ)*Metric.infDist x A) 0≤1
    exact ⟨le_max_right _ _,max_le (by nlinarith [mul_nonneg (Nat.cast_nonneg N) (Metric.infDist_nonneg (x:=x) (s:=A))]) zero_le_one⟩
  · simp

theorem cutoffClosed_majorant (A : Set X) (N : ℕ) (x : X) :
    A.indicator (fun _=>1) x≤cutoffClosed A N x := by
  by_cases hx : x∈A
  · rw [indicator_of_mem hx,cutoffClosed,if_pos ⟨x,hx⟩]
    change 1≤max (1-(N:ℝ)*Metric.infDist x A) 0
    rw [Metric.infDist_zero_of_mem hx,mul_zero,sub_zero,max_eq_left zero_le_one]
  · rw [indicator_of_notMem hx]
    exact (cutoffClosed_bounds A N x).1

theorem cutoffClosed_limit {A : Set X} (hA : IsClosed A) (x : X) :
    Tendsto (fun N : ℕ=>cutoffClosed A N x) atTop (𝓝 (A.indicator (fun _=>1) x)) := by
  by_cases hx : x∈A
  · have h : ∀ N, cutoffClosed A N x=1 := fun N=>by
      rw [cutoffClosed,if_pos ⟨x,hx⟩]
      change max (1-(N:ℝ)*Metric.infDist x A) 0=1
      simp [Metric.infDist_zero_of_mem hx]
    simp only [indicator_of_mem hx,h]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem hx]
    by_cases hne : A.Nonempty
    · have hpos : 0<Metric.infDist x A := (hA.notMem_iff_infDist_pos hne).1 hx
      obtain ⟨N,hN⟩ := exists_nat_ge (1/Metric.infDist x A)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with M hMN
      rw [cutoffClosed,if_pos hne]
      change (0:ℝ)=max (1-(M:ℝ)*Metric.infDist x A) 0
      have hle : 1≤(M:ℝ)*Metric.infDist x A :=
        (div_le_iff₀ hpos).1 (hN.trans (by exact_mod_cast hMN))
      rw [max_eq_right (by linarith)]
    · simp [cutoffClosed,hne]

theorem cutoffClosed_integrals {A : Set X} (hA : IsClosed A) (Λ : State X) :
    Tendsto (fun N : ℕ=>Λ.1 (cutoffClosed A N)) atTop (𝓝 ((law Λ).real A)) := by
  have hlim : Tendsto (fun N : ℕ=>∫ x, cutoffClosed A N x ∂law Λ) atTop
      (𝓝 (∫ x, A.indicator (fun _=>(1:ℝ)) x ∂law Λ)) :=
    tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun N=>(cutoffClosed A N).continuous.aestronglyMeasurable)
      (integrable_const _) (fun N=>ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (cutoffClosed_bounds A N x).1]
        exact (cutoffClosed_bounds A N x).2)
      (ae_of_all _ (cutoffClosed_limit hA))
  rw [integral_indicator hA.measurableSet,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at hlim
  simpa only [law_integral] using hlim

theorem cutoffClosed_integral_majorant {A : Set X} (hA : IsClosed A) (Λ : State X) (N : ℕ) :
    (law Λ).real A≤Λ.1 (cutoffClosed A N) := by
  have h := integral_mono (μ:=law Λ)
    ((integrable_const (1:ℝ)).indicator hA.measurableSet)
    ((cutoffClosed A N).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (cutoffClosed_majorant A N)
  rw [integral_indicator hA.measurableSet,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,
    law_integral] at h
  exact h

/-- Actual weak-dual upper semicontinuity of the mass of any closed set:
all closed superlevel sets are closed within the compact state space. -/
theorem mass_closed_superlevel {A : Set X} (hA : IsClosed A) (t : ℝ) :
    IsClosed {Λ : State X | t≤(law Λ).real A} := by
  have he : {Λ : State X | t≤(law Λ).real A}=⋂ N : ℕ, {Λ : State X | t≤Λ.1 (cutoffClosed A N)} := by
    ext Λ
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · exact fun h N=>h.trans (cutoffClosed_integral_majorant hA Λ N)
    · exact fun h=>ge_of_tendsto (cutoffClosed_integrals hA Λ) (Eventually.of_forall h)
  rw [he]
  exact isClosed_iInter (fun N=>isClosed_le continuous_const (state_evaluation_continuous (cutoffClosed A N)))

theorem probability_cutoff_integrals {A : Set X} (hA : IsClosed A) (μ : Measure X)
    [IsProbabilityMeasure μ] : Tendsto (fun N : ℕ=>∫ x, cutoffClosed A N x ∂μ) atTop (𝓝 (μ.real A)) := by
  have hlim : Tendsto (fun N : ℕ=>∫ x, cutoffClosed A N x ∂μ) atTop
      (𝓝 (∫ x, A.indicator (fun _=>(1:ℝ)) x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun N=>(cutoffClosed A N).continuous.aestronglyMeasurable)
      (integrable_const _) (fun N=>ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (cutoffClosed_bounds A N x).1]
        exact (cutoffClosed_bounds A N x).2)
      (ae_of_all _ (cutoffClosed_limit hA))
  rw [integral_indicator hA.measurableSet,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at hlim
  exact hlim

def ofProbability (μ : Measure X) [IsProbabilityMeasure μ] : State X :=
  ⟨probabilityState μ,probabilityState_mem μ⟩

/-- The compact-state representation recovers the *same* true measure;
closed-set cutoffs and inner regularity give uniqueness. -/
theorem law_ofProbability (μ : Measure X) [IsProbabilityMeasure μ] : law (ofProbability μ)=μ := by
  have hclosed : ∀ A : Set X, IsClosed A → law (ofProbability μ) A=μ A := by
    intro A hA
    have h1 := cutoffClosed_integrals hA (ofProbability μ)
    have h2 := probability_cutoff_integrals hA μ
    have h1' : Tendsto (fun N : ℕ=>∫ x, cutoffClosed A N x ∂μ) atTop
        (𝓝 ((law (ofProbability μ)).real A)) := h1
    have h := tendsto_nhds_unique h1' h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  ext A hA
  rw [hA.measure_eq_iSup_isCompact (law (ofProbability μ)),hA.measure_eq_iSup_isCompact μ]
  apply iSup_congr
  intro B
  apply iSup_congr
  intro _
  apply iSup_congr
  intro hB
  exact hclosed B hB.isClosed

/-- Closed superlevel constraints on a nonempty compact family have an
actual maximizer. The proof uses directed compact intersection, requiring
neither sequential metrizability nor an unproved Prokhorov theorem. -/
theorem exists_maximizer_of_closed_superlevels {S : Set (State X)} (hS : IsClosed S)
    (hSn : S.Nonempty) (f : State X→ℝ)
    (hf : ∀ r, IsClosed {x | r≤f x}) :
    ∃ x∈S, ∀ y∈S, f y≤f x := by
  letI : Nonempty S := hSn.to_subtype
  let T : S→Set (State X) := fun x=>S∩{z | f x.val≤f z}
  have hTn : ∀ x, (T x).Nonempty := fun x=>⟨x.val,x.2,show f x.val≤f x.val from le_rfl⟩
  have hTc : ∀ x, IsClosed (T x) := fun x=>hS.inter (hf (f x.val))
  have hTd : Directed (· ⊇ ·) T := by
    intro x y
    rcases le_total (f x.val) (f y.val) with h|h
    · exact ⟨y,(fun z hz=>⟨hz.1,h.trans hz.2⟩),subset_rfl⟩
    · exact ⟨x,subset_rfl,(fun z hz=>⟨hz.1,h.trans hz.2⟩)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hTd hTn
    (fun x=>(hTc x).isCompact) hTc
  have hzS : z∈S := ((mem_iInter.mp hz) (hSn.to_subtype.some)).1
  exact ⟨z,hzS,fun y hy=>((mem_iInter.mp hz) (⟨y,hy⟩:S)).2⟩

end CompactProbability

end
end R193.Actual
