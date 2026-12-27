import Caloric.PackingCriticalTail

/-! Physical hit probability for every initial point of the normalized
starting cube. Spatial translation is an actual parabolic isometry;
the source measure is translated, not approximated by a smoothed or
finite distribution. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def packShift {n:ℕ} (x:Spatial n) (z:SpaceTime n) : SpaceTime n := (z.1+x,z.2)

theorem packShift_isometry {n:ℕ} (x:Spatial n) : Isometry (packShift x) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [parabolic_dist,parabolic_dist]
  unfold packShift
  simp

theorem packShift_inverse {n:ℕ} (x:Spatial n) (z:SpaceTime n) :
    packShift (-x) (packShift x z)=z := by simp [packShift]

theorem packShift_kernel {n:ℕ} (x:Spatial n) (z w:SpaceTime n) :
    heatSourceKernel (packShift x z) (packShift x w)=heatSourceKernel z w := by
  unfold heatSourceKernel packShift
  simp

def packShiftMeasure {n:ℕ} (x:Spatial n) : Measure (SpaceTime n) :=
  Measure.map (packShift x) (packMeasure n)

instance packShiftMeasure_prob {n:ℕ} (x:Spatial n) : IsProbabilityMeasure (packShiftMeasure x) :=
  (Measure.isProbabilityMeasure_map_iff (packShift_isometry x).continuous.measurable.aemeasurable).2 inferInstance

theorem packShift_tail {n:ℕ} (hn:0<n) (x:Spatial n) : CriticalHeatTail (packShiftMeasure x) := by
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := packCriticalHeatTail hn ε hε
  refine ⟨r,hr,fun z=>?_⟩
  have he : packShift x (packShift (-x) z)=z := by simp [packShift]
  have hm := (packShift_isometry x).continuous.measurable
  have hpre : packShift x ⁻¹' ball z r=ball (packShift (-x) z) r := by
    ext w
    change dist (packShift x w) z<r ↔ dist w (packShift (-x) z)<r
    conv_lhs => rw [←he,(packShift_isometry x).dist_eq]
  unfold packShiftMeasure
  have hf : Measurable (fun w=>ENNReal.ofReal (heatSourceKernel z w)) := ENNReal.measurable_ofReal.comp (heatSourceKernel_measurable z)
  rw [setLIntegral_map (μ:=packMeasure n) (s:=ball z r) measurableSet_ball hf hm,hpre]
  have hk : (fun w=>ENNReal.ofReal (heatSourceKernel z (packShift x w)))=
      (fun w=>ENNReal.ofReal (heatSourceKernel (packShift (-x) z) w)) := by
    funext w;conv_lhs => rw [←he,packShift_kernel]
  rw [hk]
  exact hsmall _

theorem packShift_potential {n:ℕ} (x:Spatial n) (z:SpaceTime n) :
    actualPotentialReal (packShiftMeasure x) z=actualPotentialReal (packMeasure n) (packShift (-x) z) := by
  have he : packShift x (packShift (-x) z)=z := by simp [packShift]
  unfold actualPotentialReal packShiftMeasure
  rw [integral_map (packShift_isometry x).continuous.measurable.aemeasurable
    (heatSourceKernel_measurable z).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun w=>by
    change heatSourceKernel z (packShift x w)=heatSourceKernel (packShift (-x) z) w
    conv_lhs => rw [←he,packShift_kernel])

theorem packShift_supported {n:ℕ} (x:Spatial n) :
    packShiftMeasure x (packShift x '' packSet n)ᶜ=0 := by
  have hcompact := (packSet_compact n).image (packShift_isometry x).continuous
  rw [packShiftMeasure,Measure.map_apply (packShift_isometry x).continuous.measurable hcompact.isClosed.measurableSet.compl]
  apply measure_mono_null _ (packMeasure_supported n)
  intro w hw hw'
  exact hw (mem_image_of_mem _ hw')

theorem packPotential_at_zeroTime_pos {n:ℕ} (hn:0<n) (x:Spatial n) :
    0<actualPotentialReal (packMeasure n) (paraMake (x,0)) := by
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform (packMeasure n) (packCriticalHeatTail hn)
  unfold actualPotentialReal
  apply (integral_pos_iff_support_of_nonneg (heatSourceKernel_nonneg _) (hI _).1).2
  have hfull : ∀ᵐ w ∂packMeasure n,w∈packSet n := ae_iff.mpr (packMeasure_supported n)
  have hμ : packMeasure n (Function.support (heatSourceKernel (paraMake (x,0))))ᶜ=0 := by
    apply measure_mono_null _ (packMeasure_supported n)
    intro w hw hh
    apply hw
    have ht : 0<timeValue w.2 := zero_lt_one.trans_le (packSet_bounds hh).2.1
    exact (heatKernel_pos (w.1-x) (by simpa [paraMake] using ht)).ne'
  have hm : MeasurableSet (Function.support (heatSourceKernel (paraMake (x,0)))) :=
    measurableSet_support (heatSourceKernel_measurable _)
  have h := measure_add_measure_compl hm (μ:=packMeasure n)
  rw [hμ,add_zero,measure_univ] at h
  rw [h]
  norm_num

set_option maxHeartbeats 2000000 in
theorem packPotential_uniform_lower {n:ℕ} (hn:0<n) :
    ∃ a>0,∀ x:Spatial n,(∀ i:Fin n,|x i|≤3/2)→
      a≤actualPotentialReal (packMeasure n) (paraMake (x,0)) := by
  let K:=packRect (originST n) 3
  have hcomp : IsCompact K := packRect_compact _ (by norm_num)
  have hnon : K.Nonempty := ⟨originST n,packRect_center_mem _ (by norm_num)⟩
  let U (z:SpaceTime n) := actualPotentialReal (packMeasure n) (paraMake (z.1,0))
  have hc : Continuous U :=
    (critical_actualPotential_continuous (packMeasure n) (packCriticalHeatTail hn)).comp
      (continuous_paraMake.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨w,hw,hmin⟩ := hcomp.exists_isMinOn hnon hc.continuousOn
  refine ⟨U w,packPotential_at_zeroTime_pos hn w.1,fun x hx=>?_⟩
  have hm : paraMake (x,0)∈K := by
    change (∀ i:Fin n, |x i-(0:Spatial n) i|≤(3:ℝ)/2) ∧ |(0:ℝ)-0|≤(3:ℝ)^2/2
    constructor
    · intro i
      change |x i-0|≤3/2
      rw [sub_zero]
      exact hx i
    · norm_num
  have h := hmin hm
  change U w≤actualPotentialReal (packMeasure n) (paraMake (x,0)) at h
  exact h

/-- Uniform genuine Wiener first hit before the end of the block.
This is the normalized one-block estimate required for repetition. -/
theorem pack_uniform_hit {n:ℕ} (hn:0<n) :
    ∃ p:ℝ≥0∞,0<p ∧ p≤1 ∧ ∀ x:Spatial n,(∀ i:Fin n,|x i|≤3/2)→
      p≤wienerMeasure n {ω | ∃ u:ℝ≥0,u≤3 ∧
        trajectory .forward (paraMake (x,0)) ω u∈packSet n} := by
  obtain ⟨a,ha,hLower⟩ := packPotential_uniform_lower hn
  obtain ⟨M,hM,hI⟩ := critical_heatSource_integrable_uniform (packMeasure n) (packCriticalHeatTail hn)
  let p:=ENNReal.ofReal (a/(M+1))
  have hM1 : 0<M+1 := by linarith
  have hp : 0<p := ENNReal.ofReal_pos.mpr (div_pos ha hM1)
  have haM : a≤M := (hLower 0 (by intro i;norm_num)).trans (hI _).2.2
  refine ⟨p,hp,?_ ,?_⟩
  · unfold p
    simpa using ENNReal.ofReal_le_ofReal ((div_le_one hM1).2 (by linarith : a≤M+1))
  intro x hx
  let ν:=packShiftMeasure (-x)
  let T:=packShift (-x) '' packSet n
  let Ω:=Tᶜ
  have hT : IsCompact T := (packSet_compact n).image (packShift_isometry (-x)).continuous
  have hΩ : IsOpen Ω := hT.isClosed.isOpen_compl
  have hs : ν Tᶜ=0 := packShift_supported (-x)
  have hTN : T.Nonempty := ⟨packShift (-x) (packLimit (Classical.choice (inferInstance : Nonempty (PackPath n)))),mem_image_of_mem _ (packLimit_mem_set _)⟩
  have hTime : ν {w | (3:ℝ)<timeValue w.2}=0 := by
    apply measure_mono_null _ hs
    intro w hw hh
    obtain ⟨z,hz,rfl⟩:=hh
    change 3<timeValue z.2 at hw
    linarith [(packSet_bounds hz).2.2]
  have hTail := packShift_tail hn (-x)
  have hStop := critical_actualPotential_stop_exit (wienerLaw_actual n) ν hTail hΩ
    (by simpa [Ω] using hTN : Ωᶜ.Nonempty) (by simp [Ω] : T⊆Ωᶜ) hs (T:=3) (by norm_num) (by simpa using hTime)
  let μ:=caloricMeasure (wienerMeasure n) .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ caloricMeasure;infer_instance
  have hU (z:SpaceTime n) : 0≤actualPotentialReal ν z ∧ actualPotentialReal ν z≤M := by
    rw [show ν=packShiftMeasure (-x) from rfl,packShift_potential]
    exact (hI _).2
  have hL : a≤actualPotentialReal ν (originST n) := by
    rw [show ν=packShiftMeasure (-x) from rfl,packShift_potential]
    simpa [packShift,originST,paraMake] using hLower x hx
  have hInt : Integrable (actualPotentialReal ν) μ :=
    Integrable.of_bound (critical_actualPotential_continuous ν hTail).aestronglyMeasurable M
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (hU z).1];exact (hU z).2)
  have hUp := integral_mono hInt (integrable_const (M+1)) (fun z=>(hU z).2.trans (by linarith))
  change actualPotentialReal ν (originST n)=∫ z,actualPotentialReal ν z ∂μ at hStop
  rw [←hStop,integral_const,smul_eq_mul] at hUp
  change actualPotentialReal ν (originST n)≤(μ univ).toReal*(M+1) at hUp
  have hMass : a/(M+1)≤(μ univ).toReal := (div_le_iff₀ hM1).2 (by linarith [hL,hUp])
  have hMass' : p≤μ univ := by
    unfold p
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hMass
  have hSubset : finiteExitSet .forward Ω (originST n)⊆
      {ω | ∃ u:ℝ≥0,u≤3 ∧ trajectory .forward (paraMake (x,0)) ω u∈packSet n} := by
    intro ω hω
    let u:=(exitTime .forward Ω (originST n) ω).toNNReal
    have hout := (exitTime_isLeast hΩ hω).1
    have hmem : trajectory .forward (originST n) ω u∈T := by simpa [hitTimes,Ω,u] using hout
    obtain ⟨w,hw,he⟩ := hmem
    have ht : (u:ℝ)≤2 := by
      have h := congrArg (fun z:SpaceTime n=>timeValue z.2) he
      simp [packShift,trajectory,clockTime,originST,paraMake] at h
      exact h ▸ (packSet_bounds hw).2.2
    have he' : w=trajectory .forward (paraMake (x,0)) ω u := by
      apply (packShift_isometry (-x)).injective
      rw [he]
      simp [packShift,trajectory,clockTime,originST,paraMake]
    exact ⟨u,by exact_mod_cast ht.trans (by norm_num: (2:ℝ)≤3),he' ▸ hw⟩
  rw [show μ=caloricMeasure (wienerMeasure n) .forward Ω (originST n) from rfl,
    caloricMeasure_total _ hΩ] at hMass'
  exact hMass'.trans (measure_mono hSubset)

end Caloric.Actual
