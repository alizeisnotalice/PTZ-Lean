import R193.ActualFullLogConcaveGeometry

/-! Actual positive-concavity probabilities, normalized convex restrictions,
and compact extremizers. This preserves the exact 1/n power instead of
replacing normalized volume by generic log-concavity. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

def PowerConcaveMeasure {n : ℕ} (σ : ℝ) (μ : Measure (RealCoords n)) : Prop :=
  ∀ (A B C : Set (RealCoords n)), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    0<μ.real A → 0<μ.real B →
    ∀ s : ℝ, 0<s → s<1 → (1-s)•A+s•B⊆C →
      (1-s)*(μ.real A)^σ+s*(μ.real B)^σ≤(μ.real C)^σ

theorem normalizedVolume_powerConcave {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)}
    (hK : IsConvexBody K) : PowerConcaveMeasure (1/(n:ℝ)) (normalizedVolume K) := by
  intro A B C hA hB hC hAp hBp s hs hs1 hsub
  exact actual_body_measurable_power_mix hn hK hA hB hAp hBp hC hs.le hs1.le hsub

theorem powerConcave_imp_logConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ)
    (hμ : PowerConcaveMeasure σ μ) : LogConcaveMeasure μ := by
  intro A B hA hB s hs hs1
  let C := (1-s)•A+s•B
  have hC : IsCompact C := (hA.smul (1-s)).add (hB.smul s)
  by_cases ha : μ.real A=0
  · rw [ha,Real.zero_rpow (by linarith : 1-s≠0),zero_mul]
    exact measureReal_nonneg
  by_cases hb : μ.real B=0
  · rw [hb,Real.zero_rpow hs.ne',mul_zero]
    exact measureReal_nonneg
  have ha' : 0<μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
  have hb' : 0<μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
  have H := hμ A B C hA.measurableSet hB.measurableSet hC.measurableSet ha' hb' s hs hs1 subset_rfl
  have H' := (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs1.le) hs.le
    (Real.rpow_nonneg ha'.le σ) (Real.rpow_nonneg hb'.le σ) (show 1-s+s=1 by ring)).trans H
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg ha'.le _) (Real.rpow_nonneg hb'.le _))
    measureReal_nonneg hσ).1
  rw [Real.mul_rpow (Real.rpow_nonneg ha'.le _) (Real.rpow_nonneg hb'.le _),
    ←Real.rpow_mul ha'.le,←Real.rpow_mul hb'.le,mul_comm (1-s) σ,mul_comm s σ,
    Real.rpow_mul ha'.le,Real.rpow_mul hb'.le]
  exact H'

theorem normalizedRestriction_powerConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hμ : PowerConcaveMeasure σ μ)
    {K : Set (RealCoords n)} (hK : MeasurableSet K) (hc : Convex ℝ K) (hpos : 0<μ K) :
    PowerConcaveMeasure σ (normalizedRestriction μ K) := by
  intro A B C hA hB hC hAp hBp s hs hs1 H
  have hmix : (1-s)•(A∩K)+s•(B∩K)⊆C∩K := by
    intro x hx
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := mem_add.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hY
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hZ
    exact ⟨H (add_mem_add (smul_mem_smul_set hy.1) (smul_mem_smul_set hz.1)),
      hc hy.2 hz.2 (sub_nonneg.mpr hs1.le) hs.le (by ring)⟩
  have hKpos : 0<μ.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [normalizedRestriction_real μ hA] at hAp
  rw [normalizedRestriction_real μ hB] at hBp
  have ha := (div_pos_iff.mp hAp).resolve_right (fun H=>not_lt_of_ge hKpos.le H.2) |>.1
  have hb := (div_pos_iff.mp hBp).resolve_right (fun H=>not_lt_of_ge hKpos.le H.2) |>.1
  have H := hμ (A∩K) (B∩K) (C∩K) (hA.inter hK) (hB.inter hK) (hC.inter hK) ha hb s hs hs1 hmix
  rw [normalizedRestriction_real μ hA,normalizedRestriction_real μ hB,normalizedRestriction_real μ hC,
    Real.div_rpow measureReal_nonneg hKpos.le,Real.div_rpow measureReal_nonneg hKpos.le,
    Real.div_rpow measureReal_nonneg hKpos.le]
  have H' := div_le_div_of_nonneg_right H (Real.rpow_nonneg hKpos.le σ)
  convert H' using 1 <;> ring

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

def PowerOpenTests (σ : ℝ) (Λ : State K) : Prop :=
  ∀ (U V W : Set (RealCoords n)), IsOpen U → IsOpen V → IsClosed W →
    ∀ a b : ℝ, 0<a → 0<b → a+b=1 → a•U+b•V⊆W →
    ∀ p q : ℝ, 0<p → 0<q →
    p<(ambientLaw Λ).real U → q<(ambientLaw Λ).real V →
      (a*p^σ+b*q^σ)^(1/σ)≤(ambientLaw Λ).real W

theorem powerOpenTests_closed (σ : ℝ) :
    IsClosed {Λ : State K | PowerOpenTests σ Λ} := by
  have he : {Λ : State K | PowerOpenTests σ Λ} =
    ⋂ U : Set (RealCoords n), ⋂ V : Set (RealCoords n), ⋂ W : Set (RealCoords n),
    ⋂ (_ : IsOpen U), ⋂ (_ : IsOpen V), ⋂ (_ : IsClosed W),
    ⋂ a : ℝ, ⋂ b : ℝ, ⋂ (_ : 0<a), ⋂ (_ : 0<b), ⋂ (_ : a+b=1), ⋂ (_ : a•U+b•V⊆W),
    ⋂ p : ℝ, ⋂ q : ℝ, ⋂ (_ : 0<p), ⋂ (_ : 0<q),
      {Λ : State K | (ambientLaw Λ).real U≤p}∪({Λ | (ambientLaw Λ).real V≤q}∪
        {Λ | (a*p^σ+b*q^σ)^(1/σ)≤(ambientLaw Λ).real W}) := by
    ext Λ
    simp only [PowerOpenTests,mem_setOf_eq,mem_iInter,mem_union]
    constructor
    · intro h U V W hU hV hW a b ha hb hab hsub p q hp hq
      rcases le_or_gt ((ambientLaw Λ).real U) p with H|H
      · exact Or.inl H
      rcases le_or_gt ((ambientLaw Λ).real V) q with H'|H'
      · exact Or.inr (Or.inl H')
      exact Or.inr (Or.inr (h U V W hU hV hW a b ha hb hab hsub p q hp hq H H'))
    · intro h U V W hU hV hW a b ha hb hab hsub p q hp hq hpu hqv
      exact ((h U V W hU hV hW a b ha hb hab hsub p q hp hq).resolve_left (not_le_of_gt hpu)).resolve_left (not_le_of_gt hqv)
  rw [he]
  exact isClosed_iInter fun U=>isClosed_iInter fun V=>isClosed_iInter fun W=>
    isClosed_iInter fun hU=>isClosed_iInter fun hV=>isClosed_iInter fun hW=>
    isClosed_iInter fun a=>isClosed_iInter fun b=>isClosed_iInter fun ha=>
    isClosed_iInter fun hb=>isClosed_iInter fun hab=>isClosed_iInter fun _=>
    isClosed_iInter fun p=>isClosed_iInter fun q=>isClosed_iInter fun _=>isClosed_iInter fun _=>
      (ambient_mass_open_sublevel hU _).union
        ((ambient_mass_open_sublevel hV _).union (ambient_mass_closed_superlevel hW _))

theorem powerConcave_imp_openTests {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (hΛ : PowerConcaveMeasure σ (ambientLaw Λ)) : PowerOpenTests σ Λ := by
  intro U V W hU hV hW a b ha hb hab hsub p q hp hq hpu hqv
  have H := hΛ U V W hU.measurableSet hV.measurableSet hW.measurableSet
    (hp.trans hpu) (hq.trans hqv) b hb (by linarith) (by rwa [show 1-b=a by linarith])
  rw [show 1-b=a by linarith] at H
  have H' := (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hpu.le hσ.le) ha.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hqv.le hσ.le) hb.le)).trans H
  have H'' := Real.rpow_le_rpow (add_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hp.le _))
    (mul_nonneg hb.le (Real.rpow_nonneg hq.le _))) H' (by positivity : 0≤1/σ)
  rw [←Real.rpow_mul measureReal_nonneg,show σ*(1/σ)=1 by field_simp,Real.rpow_one] at H''
  exact H''

/-- Strict lower thresholds imply the actual open-open-closed power
inequality; positivity of the two source probabilities is essential. -/
theorem powerOpenTests_mix {σ : ℝ} (hσ : 0<σ) (Λ : State K) (H : PowerOpenTests σ Λ)
    {U V W : Set (RealCoords n)} (hU : IsOpen U) (hV : IsOpen V) (hW : IsClosed W)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) (hsub : a•U+b•V⊆W)
    (hUp : 0<(ambientLaw Λ).real U) (hVp : 0<(ambientLaw Λ).real V) :
    a*((ambientLaw Λ).real U)^σ+b*((ambientLaw Λ).real V)^σ≤((ambientLaw Λ).real W)^σ := by
  let u := (ambientLaw Λ).real U
  let v := (ambientLaw Λ).real V
  let w := (ambientLaw Λ).real W
  let η : ℕ→ℝ := fun N=>1-1/((N:ℝ)+2)
  have hη : ∀ N,0<η N := by
    intro N
    unfold η
    apply sub_pos.mpr ((div_lt_one (by positivity)).2 _)
    have hh : 0≤(N:ℝ) := by positivity
    linarith
  have hη1 : ∀ N,η N<1 := fun N=>sub_lt_self _ (by positivity)
  have hηlim : Tendsto η atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ=>(1:ℝ)/((N:ℝ)+2)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      · exact fun N=>by positivity
      · exact fun N=>one_div_le_one_div_of_le (by positivity) (by linarith)
    simpa [η] using (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  have HH : ∀ N, a*(η N*u)^σ+b*(η N*v)^σ≤w^σ := by
    intro N
    have h := H U V W hU hV hW a b ha hb hab hsub (η N*u) (η N*v)
      (mul_pos (hη _) hUp) (mul_pos (hη _) hVp)
      (mul_lt_of_lt_one_left hUp (hη1 _)) (mul_lt_of_lt_one_left hVp (hη1 _))
    have H' := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg
      (mul_nonneg ha.le (Real.rpow_nonneg (mul_nonneg (hη _).le hUp.le) _))
      (mul_nonneg hb.le (Real.rpow_nonneg (mul_nonneg (hη _).le hVp.le) _))) _) h hσ.le
    rw [←Real.rpow_mul (add_nonneg
      (mul_nonneg ha.le (Real.rpow_nonneg (mul_nonneg (hη _).le hUp.le) _))
      (mul_nonneg hb.le (Real.rpow_nonneg (mul_nonneg (hη _).le hVp.le) _))),
      show 1/σ*σ=1 by field_simp,Real.rpow_one] at H'
    exact H'
  have hl : Tendsto (fun N=>a*(η N*u)^σ+b*(η N*v)^σ) atTop (𝓝 (a*u^σ+b*v^σ)) := by
    have h1 : Tendsto (fun N=>η N*u) atTop (𝓝 u) := by simpa using hηlim.mul tendsto_const_nhds
    have h2 : Tendsto (fun N=>η N*v) atTop (𝓝 v) := by simpa using hηlim.mul tendsto_const_nhds
    exact (tendsto_const_nhds.mul ((Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp h1)).add
      (tendsto_const_nhds.mul ((Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp h2))
  exact le_of_tendsto hl (Eventually.of_forall HH)

theorem powerOpenTests_imp_compact {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (H : PowerOpenTests σ Λ) {A B : Set (RealCoords n)} (hA : IsCompact A) (hB : IsCompact B)
    (hAp : 0<(ambientLaw Λ).real A) (hBp : 0<(ambientLaw Λ).real B)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    (1-s)*((ambientLaw Λ).real A)^σ+s*((ambientLaw Λ).real B)^σ≤
      ((ambientLaw Λ).real ((1-s)•A+s•B))^σ := by
  let C := (1-s)•A+s•B
  have hC : IsCompact C := (hA.smul (1-s)).add (hB.smul s)
  have HH : ∀ ε>0,(1-s)*((ambientLaw Λ).real A)^σ+s*((ambientLaw Λ).real B)^σ≤
      ((ambientLaw Λ).real (Metric.cthickening ε C))^σ := by
    intro ε hε
    have h1 := measureReal_mono (μ:=ambientLaw Λ) (Metric.self_subset_thickening hε A)
    have h2 := measureReal_mono (μ:=ambientLaw Λ) (Metric.self_subset_thickening hε B)
    have h := powerOpenTests_mix hσ Λ H Metric.isOpen_thickening Metric.isOpen_thickening
      Metric.isClosed_cthickening (sub_pos.mpr hs1) hs (by ring)
      (convex_mix_thickening_subset (sub_pos.mpr hs1) hs (by ring))
      (hAp.trans_le h1) (hBp.trans_le h2)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h1 hσ.le) (by linarith))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h2 hσ.le) hs.le)).trans h
  have hlim := tendsto_measure_cthickening_of_isClosed (μ:=ambientLaw Λ)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ hC.isClosed
  have hlimR : Tendsto (fun ε : ℝ=>(ambientLaw Λ).real (Metric.cthickening ε C)) (𝓝 0)
      (𝓝 ((ambientLaw Λ).real C)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ C)).comp hlim
  have hlimP := (Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp
    (hlimR.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  apply ge_of_tendsto hlimP
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact HH ε hε

theorem powerOpenTests_imp_powerConcave {σ : ℝ} (hσ : 0<σ) (Λ : State K)
    (H : PowerOpenTests σ Λ) : PowerConcaveMeasure σ (ambientLaw Λ) := by
  intro A B C hA hB hC hAp hBp s hs hs1 hsub
  let μ := ambientLaw Λ
  obtain ⟨KA,hKA,hKAc,hKAl⟩ := compact_mass_approximation μ hA
  obtain ⟨KB,hKB,hKBc,hKBl⟩ := compact_mass_approximation μ hB
  have hAe : ∀ᶠ N in atTop,0<μ.real (KA N) := hKAl.eventually (Ioi_mem_nhds hAp)
  have hBe : ∀ᶠ N in atTop,0<μ.real (KB N) := hKBl.eventually (Ioi_mem_nhds hBp)
  have hlim : Tendsto (fun N=>(1-s)*(μ.real (KA N))^σ+s*(μ.real (KB N))^σ) atTop
    (𝓝 ((1-s)*(μ.real A)^σ+s*(μ.real B)^σ)) :=
    (tendsto_const_nhds.mul ((Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp hKAl)).add
      (tendsto_const_nhds.mul ((Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp hKBl))
  apply le_of_tendsto hlim
  filter_upwards [hAe,hBe] with N hAN hBN
  exact (powerOpenTests_imp_compact hσ Λ H (hKAc N) (hKBc N) hAN hBN hs hs1).trans
    (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono ((add_subset_add (smul_set_mono (hKA N)) (smul_set_mono (hKB N))).trans hsub)) hσ.le)

theorem actual_powerConcave_states_closed {σ : ℝ} (hσ : 0<σ) :
    IsClosed {Λ : State K | PowerConcaveMeasure σ (ambientLaw Λ)} := by
  have he : {Λ : State K | PowerConcaveMeasure σ (ambientLaw Λ)}=
      {Λ : State K | PowerOpenTests σ Λ} := by
    ext Λ
    exact ⟨powerConcave_imp_openTests hσ Λ,powerOpenTests_imp_powerConcave hσ Λ⟩
  rw [he]
  exact powerOpenTests_closed σ

theorem actual_power_localization_maximizer {σ : ℝ} (hσ : 0<σ)
    {F E : Set (RealCoords n)} (hF : IsClosed F) (hE : IsClosed E) (q : ℝ)
    (Λ0 : State K) (h0 : PowerConcaveMeasure σ (ambientLaw Λ0))
    (hq0 : q≤(ambientLaw Λ0).real E) :
    ∃ Λ : State K, PowerConcaveMeasure σ (ambientLaw Λ)∧q≤(ambientLaw Λ).real E∧
      (∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)∧
      (∀ Λ' : State K, PowerConcaveMeasure σ (ambientLaw Λ')→q≤(ambientLaw Λ').real E→
        (ambientLaw Λ').real F=(ambientLaw Λ).real F→meanEnergy Λ'≤meanEnergy Λ) := by
  let S : Set (State K) := {Λ | PowerConcaveMeasure σ (ambientLaw Λ)∧q≤(ambientLaw Λ).real E}
  have hS : IsClosed S := (actual_powerConcave_states_closed hσ).inter (ambient_mass_closed_superlevel hE q)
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
