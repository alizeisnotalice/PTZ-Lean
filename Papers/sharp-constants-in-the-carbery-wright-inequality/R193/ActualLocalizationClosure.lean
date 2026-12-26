import R193.ActualCompactProbability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Thickening

/-! Closedness of actual log-concave probability laws on a compact
ambient support. The constraints below use true measures and the
weak-dual compact state space, not abstract measure-valued variables. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise
noncomputable section

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

def ambientLaw (Λ : State K) : Measure (RealCoords n) := (law Λ).map Subtype.val
instance (Λ : State K) : IsProbabilityMeasure (ambientLaw Λ) :=
  isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem ambientLaw_real (Λ : State K) {A : Set (RealCoords n)} (hA : MeasurableSet A) :
    (ambientLaw Λ).real A=(law Λ).real (Subtype.val ⁻¹' A) := by
  rw [ambientLaw,measureReal_def,Measure.map_apply measurable_subtype_coe hA]
  rfl

theorem ambient_mass_closed_superlevel {A : Set (RealCoords n)} (hA : IsClosed A) (t : ℝ) :
    IsClosed {Λ : State K | t≤(ambientLaw Λ).real A} := by
  simp_rw [ambientLaw_real _ hA.measurableSet]
  exact mass_closed_superlevel (hA.preimage continuous_subtype_val) t

theorem ambient_mass_open_sublevel {U : Set (RealCoords n)} (hU : IsOpen U) (t : ℝ) :
    IsClosed {Λ : State K | (ambientLaw Λ).real U≤t} := by
  have he : {Λ : State K | (ambientLaw Λ).real U≤t} =
      {Λ : State K | 1-t≤(ambientLaw Λ).real Uᶜ} := by
    ext Λ
    have h := measureReal_add_measureReal_compl (μ:=ambientLaw Λ) hU.measurableSet
    rw [measureReal_univ_eq_one] at h
    simp only [mem_setOf_eq]
    constructor <;> intro hh <;> linarith
  rw [he]
  exact ambient_mass_closed_superlevel hU.isClosed_compl _

/-- One mixed open/open/closed level constraint is actually closed.
The threshold representation avoids any unproved weak convergence
characterization of nonlinear probability expressions. -/
theorem ambient_open_open_closed_mix_closed {U V W : Set (RealCoords n)}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsClosed W)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    IsClosed {Λ : State K | ((ambientLaw Λ).real U)^a*((ambientLaw Λ).real V)^b≤(ambientLaw Λ).real W} := by
  let S := {Λ : State K | ((ambientLaw Λ).real U)^a*((ambientLaw Λ).real V)^b≤(ambientLaw Λ).real W}
  let test (p q : ℝ≥0) : Set (State K) :=
    {Λ | (ambientLaw Λ).real U≤p}∪({Λ | (ambientLaw Λ).real V≤q}∪
      {Λ | (p:ℝ)^a*(q:ℝ)^b≤(ambientLaw Λ).real W})
  have he : S=⋂ p : ℝ≥0, ⋂ q : ℝ≥0, test p q := by
    ext Λ
    simp only [S,test,mem_setOf_eq,mem_iInter,mem_union]
    constructor
    · intro H p q
      by_cases hp : (ambientLaw Λ).real U≤p
      · exact Or.inl hp
      · by_cases hq : (ambientLaw Λ).real V≤q
        · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr ((mul_le_mul (Real.rpow_le_rpow p.coe_nonneg (le_of_not_ge hp) ha.le)
            (Real.rpow_le_rpow q.coe_nonneg (le_of_not_ge hq) hb.le)
            (Real.rpow_nonneg q.coe_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)).trans H))
    · intro H
      by_contra! Hbad
      let u := (ambientLaw Λ).real U
      let v := (ambientLaw Λ).real V
      let w := (ambientLaw Λ).real W
      let R := u^a*v^b
      have Hbad' : w<R := Hbad
      have hw : 0≤w := measureReal_nonneg
      have hR : 0<R := hw.trans_lt Hbad'
      have hu : 0<u := by
        by_contra! hn
        have hz : u=0 := le_antisymm hn measureReal_nonneg
        dsimp [R] at hR
        rw [hz,Real.zero_rpow ha.ne',zero_mul] at hR
        exact lt_irrefl _ hR
      have hv : 0<v := by
        by_contra! hn
        have hz : v=0 := le_antisymm hn measureReal_nonneg
        dsimp [R] at hR
        rw [hz,Real.zero_rpow hb.ne',mul_zero] at hR
        exact lt_irrefl _ hR
      let η := (1+w/R)/2
      have hη : 0<η := by dsimp [η]; positivity
      have hη1 : η<1 := by
        have h := (div_lt_one hR).2 Hbad'
        dsimp [η]
        linarith
      let p : ℝ≥0 := ⟨η*u,mul_nonneg hη.le hu.le⟩
      let q : ℝ≥0 := ⟨η*v,mul_nonneg hη.le hv.le⟩
      have hpu : (p:ℝ)<u := by dsimp [p]; nlinarith
      have hqv : (q:ℝ)<v := by dsimp [q]; nlinarith
      have hge := (H p q).resolve_left (not_le_of_gt hpu) |>.resolve_left (not_le_of_gt hqv)
      have hpq : (p:ℝ)^a*(q:ℝ)^b=η*R := by
        dsimp [p,q,R]
        rw [Real.mul_rpow hη.le hu.le,Real.mul_rpow hη.le hv.le,mul_mul_mul_comm,
          ←Real.rpow_add hη,hab,Real.rpow_one]
      have hh : w<η*R := by
        have hηR : η*R=(R+w)/2 := by dsimp [η]; field_simp <;> ring
        rw [hηR]
        linarith
      exact (not_le_of_gt hh) (by rwa [hpq] at hge)
  rw [show {Λ : State K | ((ambientLaw Λ).real U)^a*((ambientLaw Λ).real V)^b≤(ambientLaw Λ).real W}=S from rfl,he]
  exact isClosed_iInter fun p=>isClosed_iInter fun q=>
    (ambient_mass_open_sublevel hU _).union
      ((ambient_mass_open_sublevel hV _).union (ambient_mass_closed_superlevel hW _))

def logConcaveOpenTests (Λ : State K) : Prop :=
  ∀ (U V W : Set (RealCoords n)), IsOpen U → IsOpen V → IsClosed W →
    ∀ a b : ℝ, 0<a → 0<b → a+b=1 → a•U+b•V⊆W →
    ((ambientLaw Λ).real U)^a*((ambientLaw Λ).real V)^b≤(ambientLaw Λ).real W

theorem logConcaveOpenTests_closed :
    IsClosed {Λ : State K | logConcaveOpenTests Λ} := by
  have he : {Λ : State K | logConcaveOpenTests Λ} =
    ⋂ U : Set (RealCoords n), ⋂ V : Set (RealCoords n), ⋂ W : Set (RealCoords n),
    ⋂ (_ : IsOpen U), ⋂ (_ : IsOpen V), ⋂ (_ : IsClosed W),
    ⋂ a : ℝ, ⋂ b : ℝ, ⋂ (_ : 0<a), ⋂ (_ : 0<b), ⋂ (_ : a+b=1), ⋂ (_ : a•U+b•V⊆W),
      {Λ : State K | ((ambientLaw Λ).real U)^a*((ambientLaw Λ).real V)^b≤(ambientLaw Λ).real W} := by
    ext Λ
    simp [logConcaveOpenTests]
  rw [he]
  exact isClosed_iInter fun U=>isClosed_iInter fun V=>isClosed_iInter fun W=>
    isClosed_iInter fun hU=>isClosed_iInter fun hV=>isClosed_iInter fun hW=>
    isClosed_iInter fun a=>isClosed_iInter fun b=>isClosed_iInter fun ha=>
    isClosed_iInter fun hb=>isClosed_iInter fun hab=>isClosed_iInter fun _=>
      ambient_open_open_closed_mix_closed hU hV hW ha hb hab

theorem actual_logConcave_imp_openTests (Λ : State K) (hμ : LogConcaveMeasure (ambientLaw Λ)) :
    logConcaveOpenTests Λ := by
  intro U V W hU hV hW a b ha hb hab hsub
  have h := logConcave_measurable_mix hμ hU.measurableSet hV.measurableSet hb
    (show b<1 by linarith) (show (1-b)•U+b•V⊆W by rwa [show 1-b=a by linarith])
  simpa [show 1-b=a by linarith] using h

theorem convex_mix_thickening_subset {A B : Set (RealCoords n)}
    {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    a • Metric.thickening ε A+b • Metric.thickening ε B ⊆
      Metric.cthickening ε (a•A+b•B) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_smul_set.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_smul_set.mp hy
  obtain ⟨x,hx,hux⟩ := Metric.mem_thickening_iff.mp hu
  obtain ⟨y,hy,hvy⟩ := Metric.mem_thickening_iff.mp hv
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨a•x+b•y,add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy),?_⟩
  rw [dist_eq_norm,show a•u+b•v-(a•x+b•y)=a•(u-x)+b•(v-y) by rw [smul_sub,smul_sub]; abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le,←dist_eq_norm,←dist_eq_norm]
  have h1 := mul_lt_mul_of_pos_left hux ha
  have h2 := mul_lt_mul_of_pos_left hvy hb
  have he : a*ε+b*ε=ε := by rw [←add_mul,hab,one_mul]
  linarith

theorem openTests_imp_actual_logConcave (Λ : State K) (hμ : logConcaveOpenTests Λ) :
    LogConcaveMeasure (ambientLaw Λ) := by
  intro A B hA hB s hs hs1
  let C := (1-s)•A+s•B
  have hC : IsCompact C := (hA.smul (1-s)).add (hB.smul s)
  have H : ∀ ε>0, ((ambientLaw Λ).real A)^(1-s)*((ambientLaw Λ).real B)^s≤
      (ambientLaw Λ).real (Metric.cthickening ε C) := by
    intro ε hε
    have h := hμ (Metric.thickening ε A) (Metric.thickening ε B) (Metric.cthickening ε C)
      Metric.isOpen_thickening Metric.isOpen_thickening Metric.isClosed_cthickening
      (1-s) s (sub_pos.mpr hs1) hs (by ring)
      (convex_mix_thickening_subset (sub_pos.mpr hs1) hs (by ring))
    exact (mul_le_mul (Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono (Metric.self_subset_thickening hε A)) (by linarith))
      (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (Metric.self_subset_thickening hε B)) hs.le)
      (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)).trans h
  have hlim := tendsto_measure_cthickening_of_isClosed (μ:=ambientLaw Λ)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ hC.isClosed
  have hlimR : Tendsto (fun ε : ℝ=>(ambientLaw Λ).real (Metric.cthickening ε C)) (𝓝 0)
      (𝓝 ((ambientLaw Λ).real C)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ C)).comp hlim
  have hlimR' := hlimR.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply ge_of_tendsto hlimR'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact H ε hε

/-- The genuine set of compact-support log-concave probability states is
closed, and therefore compact. This gives the exact topological input
for a maximizer argument in geometric localization. -/
theorem actual_logConcave_states_closed :
    IsClosed {Λ : State K | LogConcaveMeasure (ambientLaw Λ)} := by
  have he : {Λ : State K | LogConcaveMeasure (ambientLaw Λ)}=
      {Λ : State K | logConcaveOpenTests Λ} := by
    ext Λ
    exact ⟨actual_logConcave_imp_openTests Λ,openTests_imp_actual_logConcave Λ⟩
  rw [he]
  exact logConcaveOpenTests_closed

theorem actual_logConcave_states_compact :
    IsCompact {Λ : State K | LogConcaveMeasure (ambientLaw Λ)} :=
  actual_logConcave_states_closed.isCompact

def coordinateMap (i : Fin n) : C(K,ℝ) :=
  ⟨fun x=>x.val i,(continuous_apply i).comp continuous_subtype_val⟩

def stateMean (Λ : State K) : RealCoords n := fun i=>Λ.1 (coordinateMap i)

def meanEnergy (Λ : State K) : ℝ := ∑ i : Fin n, (stateMean Λ i)^2

theorem meanEnergy_continuous : Continuous (meanEnergy : State K→ℝ) := by
  unfold meanEnergy
  apply continuous_finset_sum
  intro i hi
  exact (state_evaluation_continuous (coordinateMap i)).pow 2

/-- Actual extremal law maximizing the closed source mass subject to one
closed receiver-mass lower constraint, then maximizing squared barycenter.
All compactness and closure inputs have been constructed above. -/
theorem actual_localization_maximizer {F E : Set (RealCoords n)} (hF : IsClosed F)
    (hE : IsClosed E) (q : ℝ) (Λ0 : State K) (h0 : LogConcaveMeasure (ambientLaw Λ0))
    (hq0 : q≤(ambientLaw Λ0).real E) :
    ∃ Λ : State K, LogConcaveMeasure (ambientLaw Λ) ∧ q≤(ambientLaw Λ).real E ∧
      (∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F) ∧
      (∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F=(ambientLaw Λ).real F → meanEnergy Λ'≤meanEnergy Λ) := by
  let S : Set (State K) := {Λ | LogConcaveMeasure (ambientLaw Λ) ∧ q≤(ambientLaw Λ).real E}
  have hS : IsClosed S := actual_logConcave_states_closed.inter (ambient_mass_closed_superlevel hE q)
  have hSn : S.Nonempty := ⟨Λ0,h0,hq0⟩
  obtain ⟨Λ1,hΛ1,hmax⟩ := exists_maximizer_of_closed_superlevels hS hSn
    (fun Λ=>(ambientLaw Λ).real F) (ambient_mass_closed_superlevel hF)
  let S' := S∩{Λ | (ambientLaw Λ1).real F≤(ambientLaw Λ).real F}
  have hS' : IsCompact S' := (hS.inter (ambient_mass_closed_superlevel hF _)).isCompact
  have hS'n : S'.Nonempty := ⟨Λ1,hΛ1,show (ambientLaw Λ1).real F≤(ambientLaw Λ1).real F from le_rfl⟩
  obtain ⟨Λ,hΛ,hmaxE⟩ := hS'.exists_isMaxOn hS'n meanEnergy_continuous.continuousOn
  refine ⟨Λ,hΛ.1.1,hΛ.1.2,?_,?_⟩
  · intro Λ' hΛ' hq'
    exact (hmax Λ' ⟨hΛ',hq'⟩).trans hΛ.2
  · intro Λ' hΛ' hq' hF'
    have hΛ'S' : Λ'∈S' := ⟨⟨hΛ',hq'⟩,(show (ambientLaw Λ1).real F≤(ambientLaw Λ').real F by rw [hF']; exact hΛ.2)⟩
    exact hmaxE hΛ'S'

end CompactProbability

end
end R193.Actual
