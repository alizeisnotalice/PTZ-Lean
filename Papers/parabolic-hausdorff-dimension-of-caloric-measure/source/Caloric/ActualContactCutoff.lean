import Caloric.ActualEntropyEnergy
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Regular

/-! Literal geometric cutoff from compact contact carrier. Small
excess source measure, actual physical smooth square cutoff, strict
positive-time support and uniform source plateau/exterior conditions
are all obtained by regularity and metric thickening. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Function

theorem actual_contact_cutoff_exists {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {F V : Set (SpaceTime n)} (hF : IsCompact F) (hFn : F.Nonempty) (hV : IsOpen V)
    (hFV : F⊆V) (hVT : ∀ y∈V,0<timeValue y.2) {η : ℝ} (hη : 0<η) :
    ∃ U : Set (SpaceTime n),∃ φ : OrdinaryST n→ℝ,∃ T δ : ℝ,
      IsOpen U ∧ F⊆U ∧ IsCompact (closure U) ∧ closure U⊆V ∧
      (μ (closure U\F)).toReal≤η ∧
      ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ (∀ z,0≤φ z ∧ φ z≤1) ∧
      0<T ∧ 0<δ ∧ (∀ z∈tsupport φ,T≤z.2) ∧
      paraMake '' tsupport φ⊆U ∧
      (∃ A : Set (SpaceTime n),IsOpen A ∧ F⊆A ∧ ∀ y∈A,φ (paraValue y)^2=1) ∧
      (∀ ε : ℝ,0<ε → ε≤δ →
        (∀ y∈F,∀ z,sourceKernel ε y z≠0 → φ z^2=1) ∧
        (∀ y∉U,∀ z,sourceKernel ε y z≠0 → φ z^2=0)) := by
  letI : LocallyCompactSpace (SpaceTime n) := (paraHomeomorph n).symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨W,hFW,hWo,hWfin,hWmass⟩ := hF.measurableSet.exists_isOpen_sdiff_lt
    (μ:=μ) (measure_ne_top μ F) ((ENNReal.ofReal_pos.mpr hη).ne')
  obtain ⟨r,hr,hrSub⟩ := hF.exists_cthickening_subset_open (hWo.inter hV) (subset_inter hFW hFV)
  obtain ⟨r',hr',hrComp⟩ := hF.exists_isCompact_cthickening
  let R := min r r'
  have hR : 0<R := lt_min hr hr'
  have hRsub : cthickening R F⊆W∩V := (cthickening_mono (min_le_left _ _) F).trans hrSub
  have hRcomp : IsCompact (cthickening R F) :=
    hrComp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) F)
  let U := thickening R F
  let U₁ := thickening (R/2) F
  have hUo : IsOpen U := isOpen_thickening
  have hFU : F⊆U := self_subset_thickening hR _
  have hFU₁ : F⊆U₁ := self_subset_thickening (by positivity) _
  have hUC : closure U⊆cthickening R F := closure_thickening_subset_cthickening _ _
  have hUcomp : IsCompact (closure U) := hRcomp.of_isClosed_subset isClosed_closure hUC
  have hUV : closure U⊆V := hUC.trans (hRsub.trans inter_subset_right)
  have hUW : closure U⊆W := hUC.trans (hRsub.trans inter_subset_left)
  have hSmall : (μ (closure U\F)).toReal≤η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (diff_subset_diff_left hUW)).trans hWmass.le)
    simpa [ENNReal.toReal_ofReal hη.le] using h
  have hU₁cl : closure U₁⊆U := (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (show 0<R from hR) (half_lt_self hR) F)
  have hU₁comp : IsCompact (closure U₁) := hUcomp.of_isClosed_subset isClosed_closure
    (hU₁cl.trans subset_closure)
  let K := paraValue '' F
  let O := paraMake ⁻¹' U₁
  have hK : IsCompact K := hF.image continuous_paraValue
  have hKn : K.Nonempty := hFn.image _
  have hO : IsOpen O := isOpen_thickening.preimage continuous_paraMake
  have hKO : K⊆O := by
    rintro z ⟨w,hw,rfl⟩
    exact (show paraMake (paraValue w)∈U₁ from by simpa using hFU₁ hw)
  obtain ⟨g,hgSupp,hg,hrange⟩ := hO.exists_contDiff_support_eq (n:=2)
  have hg0 (z : OrdinaryST n) : 0≤g z := (hrange (mem_range_self z)).1
  obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hKn hg.continuous.continuousOn
  let m := g z₀
  have hm : 0<m := lt_of_le_of_ne (hg0 z₀) (Ne.symm (show g z₀≠0 from by
    rw [←Function.mem_support,hgSupp];exact hKO hz₀))
  let φ (z : OrdinaryST n) := smoothTransition (2*g z/m)
  have hφ : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).div_const _)
  have hφrange (z : OrdinaryST n) : 0≤φ z ∧ φ z≤1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hφsupp : Function.support φ⊆O := by
    intro z hz
    rw [←hgSupp]
    by_contra! h
    have h0 : g z=0 := notMem_support.mp h
    exact hz (by simp [φ,h0])
  have hClO : closure O=paraMake ⁻¹' closure U₁ :=
    ((paraHomeomorph n).preimage_closure U₁).symm
  have hφt : tsupport φ⊆paraMake ⁻¹' closure U₁ := by
    rw [←hClO]
    exact closure_mono hφsupp
  have hφc : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((paraHomeomorph n).isCompact_preimage.mpr hU₁comp)
    exact hφsupp.trans (preimage_mono subset_closure)
  let L := paraMake '' tsupport φ
  have hL : IsCompact L := hφc.isCompact.image continuous_paraMake
  have hLU : L⊆U := by
    rintro y ⟨z,hz,rfl⟩
    exact hU₁cl (hφt hz)
  have hFL : F⊆L := by
    intro y hy
    have hk : paraValue y∈K := ⟨y,hy,rfl⟩
    have hmin' : m≤g (paraValue y) := hmin hk
    have hOne : φ (paraValue y)=1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hm).2 (by linarith))
    refine ⟨paraValue y,subset_tsupport _ (by simp [hOne]),paraMake_value y⟩
  have hLn : L.Nonempty := hFn.mono hFL
  obtain ⟨y₀,hy₀,htmin⟩ := hL.exists_isMinOn hLn (continuous_timeValue.comp continuous_snd).continuousOn
  let T := timeValue y₀.2
  have hT : 0<T := hVT y₀ (hUV (subset_closure (hLU hy₀)))
  let A := {y : SpaceTime n | m/2<g (paraValue y)}
  have hAo : IsOpen A := isOpen_lt continuous_const (hg.continuous.comp continuous_paraValue)
  have hFA : F⊆A := by
    intro y hy
    have hh : m≤g (paraValue y) := hmin ⟨y,hy,rfl⟩
    exact lt_of_lt_of_le (half_lt_self hm) hh
  obtain ⟨δ₁,hδ₁,hAThick⟩ := hF.exists_thickening_subset_open hAo hFA
  obtain ⟨δ₂,hδ₂,hLThick⟩ := hL.exists_thickening_subset_open hUo hLU
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  refine ⟨U,φ,T,δ,hUo,hFU,hUcomp,hUV,hSmall,hφ,hφc,hφrange,hT,hδ,?_,hLU,?_,?_⟩
  · intro z hz
    have H : paraMake z∈L := ⟨z,hz,rfl⟩
    exact htmin H
  · refine ⟨A,hAo,hFA,?_⟩
    intro y hy
    have hg' : m/2<g (paraValue y) := hy
    rw [show φ (paraValue y)=1 from Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hm).2 (by linarith)),one_pow]
  · intro ε hε heδ
    constructor
    · intro y hy z hz
      have hdist := actualMollifier_source_support hε z y hz
      have H : paraMake z∈thickening δ₁ F :=
        ball_subset_thickening hy _ (hdist.trans_le (heδ.trans (min_le_left _ _)))
      have hA : paraMake z∈A := hAThick H
      have hg' : m/2<g z := by simpa [A] using hA
      rw [show φ z=1 from Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ hm).2 (by linarith)),one_pow]
    · intro y hy z hz
      by_contra! hφz
      have hφ0 : φ z≠0 := by intro he;exact hφz (by simp [he])
      have hLz : paraMake z∈L := ⟨z,subset_tsupport _ hφ0,rfl⟩
      have hdist := actualMollifier_source_support hε z y hz
      have H : y∈thickening δ₂ L := ball_subset_thickening hLz _
        (by rw [mem_ball,dist_comm];exact hdist.trans_le (heδ.trans (min_le_right _ _)))
      exact hy (hLThick H)

end Caloric.Actual
