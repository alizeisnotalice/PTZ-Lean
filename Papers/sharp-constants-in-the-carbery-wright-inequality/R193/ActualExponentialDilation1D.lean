import R193.ActualUniformDilation1D

/-! Prefix-measure comparison and genuine exponential weighted transfer.
This supports the one-dimensional affine-needle step in the geometric
dilation theorem; it does not assume the higher-dimensional localization. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

theorem realDilation_mono {F G : Set ℝ} (hG : IsCompact G) (hFG : F⊆G)
    {T : ℝ} (hT : 0≤T) : realDilation F T⊆realDilation G T := by
  rintro x ⟨l,r,hlr,hx,hm⟩
  have hle : volume.real (F∩Icc l r)≤volume.real (G∩Icc l r) :=
    measureReal_mono (μ:=volume) (inter_subset_inter_left _ hFG)
      (hG.inter_right isClosed_Icc).measure_ne_top
  exact ⟨l,r,hlr,hx,hm.trans_le (mul_le_mul_of_nonneg_left hle hT)⟩

/-- If a prefix starts at a point outside the dilation, integrating its
geometric receiver mass gives at least T times its source mass. No
decomposition into connected components is needed. -/
theorem realDilation_prefix_volume {F : Set ℝ} (hF : IsCompact F)
    {T c y : ℝ} (hT : 1<T) (hc : c∉realDilation F T) (hcy : c≤y) :
    T*volume.real (F∩Icc c y) ≤ volume.real (realDilation F T∩Icc c y) := by
  let G := F∩Icc c y
  have hG : IsCompact G := hF.inter_right isClosed_Icc
  have hsub : realDilation G T⊆realDilation F T := realDilation_mono hF inter_subset_left (by linarith)
  have hfrac : T*volume.real G≤y-c := by
    rcases eq_or_lt_of_le hcy with rfl|hcy'
    · have hzero : volume.real G=0 := measureReal_mono_null (μ:=volume) (s₂:={c})
        (fun x hx=>mem_singleton_iff.mpr (le_antisymm hx.2.2 hx.2.1)) (by simp [measureReal_def]) (by simp)
      simp [hzero]
    · by_contra! h
      exact hc ⟨c,y,hcy',left_mem_Icc.mpr hcy,h⟩
  have H := actual_uniform_volume_dilation hG inter_subset_right hcy hT
  rw [max_eq_left (sub_nonneg.mpr hfrac)] at H
  have hrecv : volume.real (Icc c y∩(realDilation F T)ᶜ)≤y-c-T*volume.real G := by
    exact (measureReal_mono (μ:=volume) (inter_subset_inter_right _ (compl_subset_compl.mpr hsub))
      (isCompact_Icc.inter_right (actual_realDilation_open hG (by linarith)).isClosed_compl).measure_ne_top).trans H
  have hsum : volume.real (realDilation F T∩Icc c y)+volume.real (Icc c y∩(realDilation F T)ᶜ)=y-c := by
    rw [inter_comm (realDilation F T)]
    have h := measureReal_inter_add_diff (μ:=volume) (s:=Icc c y)
      (actual_realDilation_open hF (T:=T) (by linarith)).measurableSet
      isCompact_Icc.measure_ne_top
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hcy)] at h
    exact h
  linarith

theorem realDilation_tail_prefix {F : Set ℝ} (hF : IsCompact F)
    {T c y : ℝ} (hT : 1<T) (hc : c∉realDilation F T) :
    T*volume.real ((F∩Ioi c)∩Iic y) ≤ volume.real ((realDilation F T∩Ioi c)∩Iic y) := by
  by_cases hy : c≤y
  · have H := realDilation_prefix_volume hF hT hc hy
    have heq : ∀ (A : Set ℝ), volume.real ((A∩Ioi c)∩Iic y)=volume.real (A∩Icc c y) := by
      intro A
      have he : (A∩Ioi c)∩Iic y=(A∩Icc c y)\{c} := by
        ext x
        constructor
        · rintro ⟨⟨hx,hcx⟩,hxy⟩
          exact ⟨⟨hx,hcx.le,hxy⟩,fun h=>ne_of_gt hcx h⟩
        · rintro ⟨⟨hx,hcx,hxy⟩,hne⟩
          exact ⟨⟨hx,lt_of_le_of_ne hcx (Ne.symm hne)⟩,hxy⟩
      rw [he,measureReal_diff_null (μ:=volume) (s₁:=A∩Icc c y) (s₂:={c}) (by simp [measureReal_def]) (by simp)]
    rw [heq,heq]
    exact H
  · have heq : ∀ A : Set ℝ, (A∩Ioi c)∩Iic y=∅ := by
      intro A
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨hx,hcx⟩,hxy⟩
      exact hy (hcx.le.trans hxy)
    simp [heq]

/-- Exact layer representation of plain exponential density by weighted
prefix lengths. Every integrand below is a genuine Lebesgue integral. -/
theorem exponentialLaw_prefix_formula {S : Set ℝ} (hS : MeasurableSet S) (hSpos : S⊆Ioi 0) :
    exponentialLaw S =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-y)) * volume (S∩Iic y) := by
  let dens : ℝ→ℝ≥0∞ := fun y=>ENNReal.ofReal (Real.exp (-y))
  have hdens : Measurable dens := (by fun_prop : Measurable (fun y : ℝ=>Real.exp (-y))).ennreal_ofReal
  have hL : exponentialLaw S=∫⁻ x in S, dens x := by
    rw [exponentialLaw,densityLaw,withDensity_apply _ hS,Measure.restrict_restrict hS,
      inter_eq_left.mpr hSpos]
    rfl
  let H : ℝ→ℝ→ℝ≥0∞ := fun x y=> (Ici x).indicator dens y
  have hH : Measurable (Function.uncurry H) := by
    have he : Function.uncurry H = {p : ℝ×ℝ | p.1≤p.2}.indicator (fun p=>dens p.2) := by
      funext p
      simp [H,Function.uncurry,Set.indicator_apply]
    rw [he]
    exact (hdens.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  have hinner : ∀ x, ∫⁻ y, H x y=dens x := by
    intro x
    change (∫⁻ y, (Ici x).indicator dens y)=_
    rw [lintegral_indicator measurableSet_Ici]
    change ∫⁻ y in Ici x, ENNReal.ofReal (Real.exp (-y)) = _
    rw [←ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ici_iff_integrableOn_Ioi.mpr (integrableOn_exp_neg_Ioi x))
      (ae_of_all _ fun y=>(Real.exp_pos (-y)).le),integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have hinner' : ∀ y, ∫⁻ x in S, H x y=dens y*volume (S∩Iic y) := by
    intro y
    have he : (fun x=>H x y)=(Iic y).indicator (fun _=>dens y) := by
      funext x
      simp [H,Set.indicator_apply]
    rw [he,lintegral_indicator measurableSet_Iic,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Measure.restrict_apply measurableSet_Iic,inter_comm]
  rw [hL,←(lintegral_congr hinner),lintegral_lintegral_swap hH.aemeasurable]
  exact lintegral_congr hinner'

/-- Actual decreasing exponential density receives a scaled source-prefix
bound. It is not an abstract conditional expectation model. -/
theorem exponentialLaw_prefix_compare {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAp : A⊆Ioi 0) (hBp : B⊆Ioi 0) {T : ℝ} (hT : 0≤T)
    (hp : ∀ y : ℝ, T*volume.real (A∩Iic y)≤ volume.real (B∩Iic y)) :
    T*exponentialLaw.real A≤exponentialLaw.real B := by
  have hfin : ∀ (S : Set ℝ), S⊆Ioi 0 → ∀ y, volume (S∩Iic y)≠⊤ :=
    fun S hS y=>measure_ne_top_of_subset (show S∩Iic y⊆Icc 0 y from
      fun x hx=>⟨(hS hx.1).le,hx.2⟩) isCompact_Icc.measure_ne_top
  have hE : ENNReal.ofReal T*exponentialLaw A≤exponentialLaw B := by
    rw [exponentialLaw_prefix_formula hA hAp,exponentialLaw_prefix_formula hB hBp,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    have ht : ENNReal.ofReal T * volume (A∩Iic y)≤volume (B∩Iic y) := by
      apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin A hAp y)) (hfin B hBp y)).1
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hT]
      exact hp y
    calc
      _ = ENNReal.ofReal (Real.exp (-y)) * (ENNReal.ofReal T*volume (A∩Iic y)) := by ac_rfl
      _≤_ := mul_le_mul_left' ht _
  have hR := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top exponentialLaw A))
    (measure_ne_top exponentialLaw B)).2 hE
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hT] at hR
  exact hR

theorem exponentialLaw_dilation_tail_compare {F : Set ℝ} (hF : IsCompact F)
    {T c : ℝ} (hT : 1<T) (hc : c∉realDilation F T) (hc0 : 0≤c) :
    T*exponentialLaw.real (F∩Ioi c)≤exponentialLaw.real (realDilation F T∩Ioi c) := by
  apply exponentialLaw_prefix_compare (hF.measurableSet.inter measurableSet_Ioi)
    ((actual_realDilation_open hF (by linarith)).measurableSet.inter measurableSet_Ioi)
    (fun x hx=>lt_of_le_of_lt hc0 hx.2) (fun x hx=>lt_of_le_of_lt hc0 hx.2) (by linarith)
  exact fun y=>realDilation_tail_prefix hF hT hc (y:=y)

theorem exponentialLaw_rearrange_initial {S : Set ℝ} (hS : MeasurableSet S)
    {L m : ℝ} (hm : 0≤m) (hSp : S⊆Ioc 0 L) (hSm : volume.real S≤m) :
    exponentialLaw.real S≤ 1-Real.exp (-m) := by
  have hb : exponentialLaw.real S≤exponentialLaw.real (Ioc 0 m) := by
    have h := exponentialLaw_prefix_compare hS measurableSet_Ioc
      (fun x hx=> (hSp hx).1) (fun x hx=>hx.1) (T:=1) (by norm_num)
      (fun y=>by
        simp only [one_mul,Ioc_inter_Iic]
        rw [Real.volume_real_Ioc,sub_zero]
        by_cases h : 0≤y
        · have hvol1 : volume.real (S∩Iic y)≤m :=
            (measureReal_mono (μ:=volume) inter_subset_left
              (measure_ne_top_of_subset hSp (by simp [Real.volume_Ioc]))).trans hSm
          have hvol2 : volume.real (S∩Iic y)≤y :=
            (measureReal_mono (μ:=volume) (show S∩Iic y⊆Ioc 0 y from fun x hx=>⟨(hSp hx.1).1,hx.2⟩)
              (by simp [Real.volume_Ioc])).trans_eq (by rw [Real.volume_real_Ioc,sub_zero,max_eq_left h])
          rw [max_eq_left (le_min hm h)]
          exact le_min hvol1 hvol2
        · have he : S∩Iic y=∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            rintro x ⟨hx,hxy⟩
            exact h (((hSp hx).1).le.trans hxy)
          simp [he])
    simpa using h
  have heq : exponentialLaw.real (Ioc 0 m)=1-Real.exp (-m) := by
    have h := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic m) measurableSet_Iic
    rw [measureReal_univ_eq_one,compl_Iic,exponentialLaw_survival,expSurv_eq hm] at h
    have hcap : exponentialLaw.real (Ioc 0 m)=exponentialLaw.real (Iic m) := by
      apply measureReal_congr
      filter_upwards [exponentialLaw_supported] with x hx
      exact propext ⟨fun h=>h.2,fun h=>⟨hx,h⟩⟩
    rw [hcap]
    linarith
  rwa [←heq]

theorem fractional_power_sub_linear_mono {α : ℝ} (hα : 0<α) (hα1 : α≤1) :
    MonotoneOn (fun x : ℝ=>x^α-α*x) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (((Real.continuous_rpow_const hα.le).sub (continuous_const.mul continuous_id)).continuousOn)
  · intro x hx
    rw [interior_Icc] at hx
    exact (((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.1.ne')).sub
      ((hasDerivAt_id x).const_mul α)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h := ((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.1.ne')).sub
      ((hasDerivAt_id x).const_mul α)).deriv
    rw [h]
    have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (z:=α-1) hx.1 hx.2.le (by linarith)
    nlinarith

/-- Actual Fradelizi exponential needle comparison for any compact subset of
the nonnegative half-line and all T>1. The first receiver location splits
off the possibly anchored source interval, and the remaining source is
paid via the exact volume-prefix inequality and true exponential layer
representation. -/
theorem actual_exponential_dilation_compact {F : Set ℝ} (hF : IsCompact F)
    {T : ℝ} (hT : 1<T) (hFp : F⊆Ici 0) :
    exponentialLaw.real (realDilation F T)ᶜ≤(exponentialLaw.real Fᶜ)^T := by
  let D := realDilation F T
  let E := Ici (0:ℝ)∩Dᶜ
  have hD := actual_realDilation_open hF (T:=T) (by linarith)
  have hE : IsClosed E := isClosed_Ici.inter hD.isClosed_compl
  by_cases hne : E.Nonempty
  · let c := sInf E
    have hbdd : BddBelow E := ⟨0,fun x hx=>hx.1⟩
    have hc : c∈E := hE.csInf_mem hne hbdd
    have hc0 : 0≤c := hc.1
    have hcD : c∉D := hc.2
    have hmin : ∀ x∈E, c≤x := fun x hx=>csInf_le hbdd hx
    let A := F∩Ioc 0 c
    let B := F∩Ioi c
    let Q := D∩Ioi c
    have hA : MeasurableSet A := hF.measurableSet.inter measurableSet_Ioc
    have hB : MeasurableSet B := hF.measurableSet.inter measurableSet_Ioi
    have hQ : MeasurableSet Q := hD.measurableSet.inter measurableSet_Ioi
    have hAvol : volume.real A≤c/T := by
      by_cases h : c=0
      · simp [A,h]
      · have hfrac : T*volume.real (F∩Icc 0 c)≤c := by
          by_contra! h'
          exact hcD ⟨0,c,(lt_of_le_of_ne hc0 (Ne.symm h)),right_mem_Icc.mpr hc0,by simpa using h'⟩
        have hA' : T*volume.real A≤c :=
          (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=volume)
            (show A⊆F∩Icc 0 c from fun x hx=>⟨hx.1,hx.2.1.le,hx.2.2⟩)
            (hF.inter_right isClosed_Icc).measure_ne_top) (by linarith)).trans hfrac
        exact (le_div_iff₀ (show 0<T by linarith)).2 (by simpa [mul_comm] using hA')
    have hAexp := exponentialLaw_rearrange_initial hA (show 0≤c/T by positivity) inter_subset_right hAvol
    have hBexp := exponentialLaw_dilation_tail_compare hF hT hcD hc0
    have hFsum : exponentialLaw.real F=exponentialLaw.real A+exponentialLaw.real B := by
      have hdis : Disjoint A B := Set.disjoint_left.mpr (fun x ha hb=>not_lt_of_ge ha.2.2 hb.2)
      have heq : A∪B=F∩Ioi 0 := by
        ext x
        constructor
        · rintro (hx|hx)
          · exact ⟨hx.1,hx.2.1⟩
          · exact ⟨hx.1,hc0.trans_lt hx.2⟩
        · intro hx
          rcases le_or_gt x c with h|h
          · exact Or.inl ⟨hx.1,hx.2,h⟩
          · exact Or.inr ⟨hx.1,h⟩
      have he : exponentialLaw.real (F∩Ioi (0:ℝ))=exponentialLaw.real F := by
        apply measureReal_congr
        filter_upwards [exponentialLaw_supported] with x hx
        exact propext ⟨fun h=>h.1,fun h=>⟨h,hx⟩⟩
      rw [←he,←heq,measureReal_union hdis hB]
    have hrecv : exponentialLaw.real (Ioi c∩Dᶜ)=exponentialLaw.real Dᶜ := by
      apply measureReal_congr
      filter_upwards [exponentialLaw_supported,measure_zero_iff_ae_notMem.mp
        (measure_singleton (μ:=exponentialLaw) c)] with x hx hxc
      apply propext
      refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
      exact lt_of_le_of_ne (hmin x ⟨hx.le,h⟩) (Ne.symm hxc)
    have hQsum : exponentialLaw.real Q+exponentialLaw.real Dᶜ=Real.exp (-c) := by
      have h := measureReal_inter_add_diff (μ:=exponentialLaw) (s:=Ioi c) hD.measurableSet
      change exponentialLaw.real (Ioi c∩D)+exponentialLaw.real (Ioi c∩Dᶜ)=exponentialLaw.real (Ioi c) at h
      rw [exponentialLaw_survival,expSurv_eq hc0,hrecv,inter_comm] at h
      exact h
    have hcomp := measureReal_add_measureReal_compl (μ:=exponentialLaw) hF.measurableSet
    rw [measureReal_univ_eq_one] at hcomp
    let p := Real.exp (-c)
    let z := exponentialLaw.real Dᶜ
    let α := 1/T
    have hp : 0<p := Real.exp_pos _
    have hp1 : p≤1 := by dsimp [p]; rw [Real.exp_le_one_iff]; linarith
    have hz0 : 0≤z := measureReal_nonneg
    have hzp : z≤p := by
      have hq : 0≤exponentialLaw.real Q := measureReal_nonneg
      change exponentialLaw.real Q+z=p at hQsum
      linarith
    have hα : 0<α := by dsimp [α]; positivity
    have hα1 : α≤1 := (div_le_one (show 0<T by linarith)).2 (by linarith)
    have hpow : p^α=Real.exp (-(c/T)) := by
      dsimp [p,α]
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      ring
    have hFcomp : p^α - α*(p-z)≤exponentialLaw.real Fᶜ := by
      rw [hpow]
      have hBexp' : exponentialLaw.real B≤α*(p-z) := by
        have h' : T*exponentialLaw.real B≤p-z := by
          change T*exponentialLaw.real B≤exponentialLaw.real Q at hBexp
          change exponentialLaw.real Q+z=p at hQsum
          linarith
        have h'' := (le_div_iff₀ (show 0<T by linarith)).2 (by simpa [mul_comm] using h')
        simpa [α,div_eq_mul_inv,mul_comm] using h''
      linarith
    have hmono := fractional_power_sub_linear_mono hα hα1 ⟨hz0,hzp.trans hp1⟩ ⟨hp.le,hp1⟩ hzp
    have hzroot : z^α ≤ exponentialLaw.real Fᶜ := by
      dsimp only at hmono
      nlinarith
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hz0 _) hzroot (show 0≤T by linarith)
    rw [←Real.rpow_mul hz0,show α*T=1 by dsimp [α]; field_simp,Real.rpow_one] at hfinal
    exact hfinal
  · have hz : exponentialLaw.real Dᶜ=0 := by
      have h : exponentialLaw Dᶜ=0 := by
        rw [measure_zero_iff_ae_notMem]
        filter_upwards [exponentialLaw_supported] with x hx hxD
        exact hne ⟨x,hx.le,hxD⟩
      rw [measureReal_def,h,ENNReal.toReal_zero]
    rw [hz]
    exact Real.rpow_nonneg measureReal_nonneg _

theorem realDilation_mono_all {F G : Set ℝ} (hFG : F⊆G) {T : ℝ} (hT : 0≤T) :
    realDilation F T⊆realDilation G T := by
  rintro x ⟨l,r,hlr,hx,hm⟩
  have hle : volume.real (F∩Icc l r)≤volume.real (G∩Icc l r) :=
    measureReal_mono (μ:=volume) (inter_subset_inter_left _ hFG)
      (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top)
  exact ⟨l,r,hlr,hx,hm.trans_le (mul_le_mul_of_nonneg_left hle hT)⟩

/-- Exact actual one-dimensional closed-set dilation for the exponential
probability law, including unbounded closed sets by monotone exhaustion. -/
theorem actual_exponential_dilation_closed {F : Set ℝ} (hF : IsClosed F)
    {T : ℝ} (hT : 1<T) :
    exponentialLaw.real (realDilation F T)ᶜ≤(exponentialLaw.real Fᶜ)^T := by
  let G : ℕ→Set ℝ := fun N=>F∩Icc 0 (N:ℝ)
  have hG : ∀ N, IsCompact (G N) := fun N=>by simpa [G,inter_comm] using (isCompact_Icc (a:=(0:ℝ)) (b:=(N:ℝ))).inter_right hF
  have hmono : Monotone G := by
    intro m n hmn x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans (by exact_mod_cast hmn)⟩
  have hunion : ⋃ N, G N = F∩Ici 0 := by
    ext x
    constructor
    · intro h
      obtain ⟨N,hN⟩ := mem_iUnion.mp h
      exact ⟨hN.1,hN.2.1⟩
    · intro h
      obtain ⟨N,hN⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨N,h.1,h.2,hN⟩
  have hlim := tendsto_measure_iUnion_atTop (μ:=exponentialLaw) hmono
  rw [hunion,expLaw_nonneg_inter] at hlim
  have hlimR : Tendsto (fun N=>exponentialLaw.real (G N)) atTop (𝓝 (exponentialLaw.real F)) :=
    (ENNReal.tendsto_toReal (measure_ne_top exponentialLaw F)).comp hlim
  have hC : ∀ N, exponentialLaw.real (G N)ᶜ=1-exponentialLaw.real (G N) := by
    intro N
    have h := measureReal_add_measureReal_compl (μ:=exponentialLaw) (hG N).measurableSet
    rw [measureReal_univ_eq_one] at h
    linarith
  have hC' : exponentialLaw.real Fᶜ=1-exponentialLaw.real F := by
    have h := measureReal_add_measureReal_compl (μ:=exponentialLaw) hF.measurableSet
    rw [measureReal_univ_eq_one] at h
    linarith
  have hCL : Tendsto (fun N=>exponentialLaw.real (G N)ᶜ) atTop (𝓝 (exponentialLaw.real Fᶜ)) := by
    simp_rw [hC,hC']
    exact tendsto_const_nhds.sub hlimR
  have hP : Tendsto (fun N=>(exponentialLaw.real (G N)ᶜ)^T) atTop
      (𝓝 ((exponentialLaw.real Fᶜ)^T)) :=
    (Real.continuous_rpow_const (show 0≤T by linarith)).continuousAt.tendsto.comp hCL
  apply ge_of_tendsto hP
  apply Eventually.of_forall
  intro N
  have hsub : realDilation (G N) T⊆realDilation F T :=
    realDilation_mono_all inter_subset_left (by linarith)
  exact (measureReal_mono (compl_subset_compl.mpr hsub)).trans
    (actual_exponential_dilation_compact (hG N) hT (fun x hx=>hx.2.1))

/-- Genuine polynomial tail on the exponential coordinate law (no
Fradelizi bridge required). This is a model-distribution instance, not
the full all-log-concave-class assertion. -/
theorem actual_exponential_coord_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial 1 E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0<u) (hd : 1<d) :
    exponentialCoordLaw.real {x | u*(chebT k).eval d<vpSize P x}≤
      (exponentialCoordLaw.real {x | u<vpSize P x})^((1+d)/2) := by
  let Low : Set (RealCoords 1) := {x | vpSize P x≤u}
  let High : Set (RealCoords 1) := {x | u*(chebT k).eval d<vpSize P x}
  let F := coordOne ⁻¹' Low
  let T := (1+d)/2
  have hT : 1<T := by dsimp [T]; linarith
  have hLow : IsClosed Low := isClosed_le (vpEval_continuous P).norm continuous_const
  have hHigh : IsOpen High := isOpen_lt continuous_const (vpEval_continuous P).norm
  have hF : IsClosed F := hLow.preimage coordOne_continuous
  have hD : coordOne ⁻¹' High⊆(realDilation F T)ᶜ := by
    intro z hz
    rintro ⟨l,r,hlr,hzlr,hfrac⟩
    have hsub : F∩Icc l r=Icc l r∩(vpLine (coordOne 0) (coordOne 1) ⁻¹' Low) := by
      ext y
      have he : vpLine (coordOne 0) (coordOne 1) y=coordOne y := by funext i; simp [vpLine,coordOne]
      simp [F,he,and_comm]
    have hD' : coordOne z∈actualDilation Low d := by
      refine ⟨coordOne 0,coordOne 1,l,r,z,?_,hlr,hzlr,?_,?_⟩
      · intro h
        have h' := congrFun h (0:Fin 1)
        norm_num [coordOne] at h'
      · funext i
        simp [vpLine,coordOne]
      · rw [hsub] at hfrac
        exact hfrac
    exact not_le_of_gt (show u*(chebT k).eval d < vpSize P (coordOne z) from hz)
      (show vpSize P (coordOne z) ≤ u*(chebT k).eval d from actualDilation_subset hk hP hu.le hd hD')
  have hhigh : exponentialCoordLaw.real High=exponentialLaw.real (coordOne ⁻¹' High) := by
    rw [exponentialCoordLaw,measureReal_def,Measure.map_apply coordOne_measurable hHigh.measurableSet]
    rfl
  have hlow : exponentialCoordLaw.real {x | u<vpSize P x}=exponentialLaw.real Fᶜ := by
    have heq : {x | u<vpSize P x}=Lowᶜ := by ext x; simp [Low,not_le]
    rw [heq,exponentialCoordLaw,measureReal_def,Measure.map_apply coordOne_measurable hLow.measurableSet.compl]
    rfl
  rw [show {x | u*(chebT k).eval d<vpSize P x}=High from rfl,hhigh,hlow]
  exact (measureReal_mono hD).trans (actual_exponential_dilation_closed hF hT)

theorem actual_exponential_coord_bridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial 1 E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, exponentialCoordLaw.real {x | vpSize P x≤u}=exponentialLaw.real (Iic t) →
      ∀ d≥1, exponentialCoordLaw {x | u*(chebT k).eval d<vpSize P x}≤
        exponentialLaw (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  have hlow : exponentialCoordLaw.real {x | u<vpSize P x}=exponentialLaw.real (Ioi t) := by
    have h := measureReal_add_measureReal_compl (μ:=exponentialCoordLaw)
      (s:={x | vpSize P x≤u}) (measurableSet_le (vpSize_measurable P) measurable_const)
    have h' := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic t) measurableSet_Iic
    rw [measureReal_univ_eq_one,hmass,show {x | vpSize P x≤u}ᶜ={x | u<vpSize P x} by ext x; simp [not_le]] at h
    rw [measureReal_univ_eq_one,compl_Iic] at h'
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top exponentialCoordLaw _) (measure_ne_top exponentialLaw _)).1
  change exponentialCoordLaw.real {x | u*(chebT k).eval d<vpSize P x}≤exponentialLaw.real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · simp only [chebT_eval_one,mul_one]
    rw [hlow,show (1+1)*t/2=t by ring]
  · refine (actual_exponential_coord_tail P hk hP hu hd).trans_eq ?_
    rw [hlow,exponentialLaw_survival,exponentialLaw_survival,expSurv_eq ht.le,expSurv_eq (by positivity),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring

/-- The entire all-degree norm estimate on the genuine exponential law,
with all Banach-valued inputs and positive exponent. -/
theorem actual_exponential_coord_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : VectorPolynomial 1 E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) exponentialCoordLaw)
    (hN : 0<momentNorm exponentialCoordLaw (vpSize P) r) :
    exponentialCoordLaw.real {x | vpSize P x≤u} ≤
      C_kr k r (expMoment ((k:ℝ)*r)) *
      (u/momentNorm exponentialCoordLaw (vpSize P) r)^(1/(k:ℝ)) := by
  have hZ0 : ∀ x, 0≤vpSize P x := fun _ => norm_nonneg _
  have hf := actual_exponential_coord_bridge P hk hP hu
  by_cases h1 : k=1
  · subst k
    simpa [C_kr_one] using actual_affine_exponential exponentialCoordLaw (vpSize_measurable P) hZ0 hr hu hPi hN hf
  · have h2 : 2≤k := by omega
    rw [C_kr_of_ge_two h2]
    exact actual_higherDegree_exponential exponentialCoordLaw (vpSize_measurable P) hZ0 h2 hr hu hPi hN hf

end
end R193.Actual
