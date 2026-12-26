import R193.ActualAffineProjection

/-! Actual continuous median and two-mass bisection for atom-free affine
projection families. This supplies the non-perturbative localization step
needed to preserve positive concavity. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

def halfspaceMass {n : ℕ} (μ : Measure (RealCoords n)) (B : Set (RealCoords n))
    (c : RealCoords n→ℝ) (t : ℝ) : ℝ :=
  μ.real (B∩{x | c x≤t})

theorem halfspaceMass_mono {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (B : Set (RealCoords n)) (c : RealCoords n→ℝ) :
    Monotone (halfspaceMass μ B c) :=
  fun _ _ h=>measureReal_mono (fun x hx=>⟨hx.1,hx.2.trans h⟩)

theorem halfspaceMass_le {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (B : Set (RealCoords n)) (c : RealCoords n→ℝ) (t : ℝ) :
    halfspaceMass μ B c t≤μ.real B := measureReal_mono inter_subset_left

/-- The true mass of a moving halfspace restricted to a fixed measurable
set is continuous whenever its limiting boundary is null. -/
theorem moving_halfspaceMass_continuous {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {B : Set (RealCoords n)} (hB : MeasurableSet B)
    {c : ℝ→RealCoords n→ℝ} (hc : ∀ s,Measurable (c s))
    (hct : ∀ x,Continuous (fun s=>c s x)) {a : ℝ→ℝ} (ha : Continuous a)
    (hnull : ∀ s, μ {x | c s x=a s}=0) :
    Continuous (fun s=>halfspaceMass μ B (c s) (a s)) := by
  let S : ℝ→Set (RealCoords n) := fun s=>B∩{x | c s x≤a s}
  have hS : ∀ s,MeasurableSet (S s) := fun s=>hB.inter (measurableSet_le (hc s) measurable_const)
  have he : ∀ s,halfspaceMass μ B (c s) (a s)=∫ x, (S s).indicator (fun _=>1:RealCoords n→ℝ) x ∂μ :=
    fun s=>(integral_indicator_one (hS s)).symm
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝 s) (bound:=fun _=>1)
  · exact Eventually.of_forall fun t=>(measurable_const.indicator (hS t)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    apply ae_of_all
    intro x
    by_cases h : x∈S t
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · exact integrable_const _
  · have H := measure_zero_iff_ae_notMem.mp (hnull s)
    filter_upwards [H] with x hx
    have hxne : c s x≠a s := hx
    by_cases hxB : x∈B
    swap
    · have hzero : ∀ t, (S t).indicator (fun _=>1:RealCoords n→ℝ) x=0 :=
        fun t=>indicator_of_notMem (fun h=>hxB h.1) _
      simp only [hzero]
      exact tendsto_const_nhds
    have hd : Continuous (fun t=>c t x-a t) := (hct x).sub ha
    rcases lt_or_gt_of_ne hxne with hlt|hgt
    · have hs : x∈S s := ⟨hxB,hlt.le⟩
      have hnear := hd.continuousAt.tendsto.eventually
        (Iio_mem_nhds (sub_neg.mpr hlt) : Iio 0∈𝓝 (c s x-a s))
      have h1 : ∀ᶠ t in 𝓝 s, (S t).indicator (fun _=>1:RealCoords n→ℝ) x=1 := by
        filter_upwards [hnear] with t ht
        exact indicator_of_mem (show x∈S t from ⟨hxB,(sub_neg.mp ht).le⟩) _
      rw [indicator_of_mem hs]
      exact tendsto_const_nhds.congr' (h1.mono fun _ h=>h.symm)
    · have hs : x∉S s := fun h=>not_le_of_gt hgt h.2
      have hnear := hd.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (sub_pos.mpr hgt) : Ioi 0∈𝓝 (c s x-a s))
      have h0 : ∀ᶠ t in 𝓝 s, (S t).indicator (fun _=>1:RealCoords n→ℝ) x=0 := by
        filter_upwards [hnear] with t ht
        exact indicator_of_notMem (fun h=>not_le_of_gt (sub_pos.mp ht) h.2) _
      rw [indicator_of_notMem hs]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h=>h.symm)

theorem affine_cdf_continuous {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Measurable c)
    (hnull : ∀ s, μ {x | c x=s}=0) :
    Continuous (halfspaceMass μ univ c) :=
  moving_halfspaceMass_continuous MeasurableSet.univ (fun _=>hc)
    (fun _=>continuous_const) continuous_id hnull

theorem affine_cdf_logConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c) :
    LogConcaveDensity1D (halfspaceMass μ univ c) := by
  intro t u s hs hs1
  unfold halfspaceMass
  rw [univ_inter,univ_inter,univ_inter]
  apply logConcave_measurable_mix hμ (measurableSet_le hc.measurable measurable_const)
    (measurableSet_le hc.measurable measurable_const) hs hs1
  intro z hz
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := mem_add.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hY
  obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hZ
  change c ((1-s)•x+s•y)≤(1-s)*t+s*u
  rw [hAff]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) (mul_le_mul_of_nonneg_left hy hs.le)

theorem halfspaceMass_eq_zero_of_ae {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {B : Set (RealCoords n)} {c : RealCoords n→ℝ} {t : ℝ}
    (h : ∀ᵐ x ∂μ,t<c x) : halfspaceMass μ B c t=0 := by
  unfold halfspaceMass
  rw [measureReal_def,show μ (B∩{x | c x≤t})=0 from measure_zero_iff_ae_notMem.mpr
    (h.mono fun x hx hx' =>not_le_of_gt hx hx'.2 )]
  simp

theorem halfspaceMass_eq_mass_of_ae {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {B : Set (RealCoords n)} {c : RealCoords n→ℝ} {t : ℝ}
    (h : ∀ᵐ x ∂μ,c x≤t) : halfspaceMass μ B c t=μ.real B := by
  unfold halfspaceMass
  exact measureReal_congr (h.mono fun x hx=>propext ⟨fun h=>h.1,fun h=>⟨h,hx⟩⟩)

theorem affine_cdf_exists_unique_median {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) :
    ∃! t : ℝ, halfspaceMass μ univ c t=1/2 := by
  let F := halfspaceMass μ univ c
  have hF : Continuous F := affine_cdf_continuous hc.measurable hnull
  obtain ⟨R,hR⟩ := hbd
  let R' := |R|+1
  have hR' : 0<R' := by unfold R'; positivity
  have hlo : F (-R')=0 := halfspaceMass_eq_zero_of_ae (hR.mono fun x hx=>by
    have h := abs_le.mp hx
    dsimp [R']; linarith [le_abs_self R])
  have hhi : F R'=1 := by
    change halfspaceMass μ univ c R'=1
    rw [halfspaceMass_eq_mass_of_ae (hR.mono fun x hx=>by
      have h := (abs_le.mp hx).2
      dsimp [R']; linarith [le_abs_self R]),measureReal_univ_eq_one]
  have H := intermediate_value_Icc (show -R'≤R' by linarith) hF.continuousOn
  rw [hlo,hhi] at H
  obtain ⟨t,htI,ht⟩ := H (show (1/2:ℝ)∈Icc 0 1 from ⟨by norm_num,by norm_num⟩)
  refine ⟨t,ht,?_⟩
  intro u hu
  have hlog := affine_cdf_logConcave hμ hc hAff
  have hmono := halfspaceMass_mono (μ:=μ) univ c
  have Hstrict : ∀ x y : ℝ, x<y→F x=1/2→F y=1/2→False := by
    intro x y hxy hx hy
    have hyR : y<R' := by
      apply lt_of_not_ge
      intro h
      have H := hmono h
      change F R'≤F y at H
      linarith
    let s:=(y-x)/(R'-x)
    have hxR : x<R' := hxy.trans hyR
    have hs : 0<s := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hxR)
    have hs1 : s<1 := (div_lt_one (sub_pos.mpr hxR)).2 (by linarith)
    have he : (1-s)*x+s*R'=y := by
      unfold s
      field_simp [sub_ne_zero.mpr (Ne.symm hxR.ne)]
      <;> ring
    have H := hlog x R' s hs hs1
    change (F x)^(1-s)*(F R')^s≤F ((1-s)*x+s*R') at H
    rw [he,hx,hy,hhi,Real.one_rpow,mul_one] at H
    have H' := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (1/2:ℝ)<1) (show 1-s<1 by linarith)
    rw [Real.rpow_one] at H'
    exact not_le_of_gt H' H
  rcases lt_trichotomy u t with h|h|h
  · exact False.elim (Hstrict u t h hu ht)
  · exact h
  · exact False.elim (Hstrict t u h ht hu)

/-- Continuity of the unique affine projection median along a genuine
continuous family. Only fixed-threshold mass continuity is needed. -/
theorem affine_median_family_continuous {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : ℝ→RealCoords n→ℝ}
    (hc : ∀ s,Measurable (c s)) (hct : ∀ x,Continuous (fun s=>c s x))
    (hnull : ∀ s t,μ {x | c s x=t}=0)
    {m : ℝ→ℝ} (hm : ∀ s,halfspaceMass μ univ (c s) (m s)=1/2)
    (huniq : ∀ s t,halfspaceMass μ univ (c s) t=1/2→t=m s) :
    Continuous m := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let l:=m s-ε
  let r:=m s+ε
  have hl : halfspaceMass μ univ (c s) l<1/2 := by
    have H := halfspaceMass_mono (μ:=μ) univ (c s) (show l≤m s by dsimp [l]; linarith)
    rw [hm s] at H
    rcases eq_or_lt_of_le H with he|hlt
    · have H' := huniq s l he
      dsimp [l] at H'
      linarith
    · exact hlt
  have hr : 1/2<halfspaceMass μ univ (c s) r := by
    have H := halfspaceMass_mono (μ:=μ) univ (c s) (show m s≤r by dsimp [r]; linarith)
    rw [hm s] at H
    rcases eq_or_lt_of_le H with he|hlt
    · have H' := huniq s r he.symm
      dsimp [r] at H'
      linarith
    · exact hlt
  have hcL : Continuous (fun t=>halfspaceMass μ univ (c t) l) :=
    moving_halfspaceMass_continuous MeasurableSet.univ hc hct continuous_const (fun t=>hnull t l)
  have hcR : Continuous (fun t=>halfspaceMass μ univ (c t) r) :=
    moving_halfspaceMass_continuous MeasurableSet.univ hc hct continuous_const (fun t=>hnull t r)
  have heL := hcL.continuousAt.tendsto.eventually (Iio_mem_nhds hl)
  have heR := hcR.continuousAt.tendsto.eventually (Ioi_mem_nhds hr)
  filter_upwards [heL,heR] with t htL htR
  have hl' : l<m t := by
    apply lt_of_not_ge
    intro h
    have H := halfspaceMass_mono (μ:=μ) univ (c t) h
    rw [hm t] at H
    exact not_le_of_gt htL H
  have hr' : m t<r := by
    apply lt_of_not_ge
    intro h
    have H := halfspaceMass_mono (μ:=μ) univ (c t) h
    rw [hm t] at H
    exact not_le_of_gt htR H
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by dsimp [l] at hl'; linarith,by dsimp [r] at hr'; linarith⟩

theorem opposite_halfspaceMass_sum {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {B : Set (RealCoords n)} (hB : MeasurableSet B)
    {c : RealCoords n→ℝ} (hc : Measurable c) {t : ℝ} (hnull : μ {x | c x=t}=0) :
    halfspaceMass μ B c t+halfspaceMass μ B (-c) (-t)=μ.real B := by
  let L := {x | c x≤t}
  let R := {x | t≤c x}
  have hL : MeasurableSet L := measurableSet_le hc measurable_const
  have H := measureReal_inter_add_diff (μ:=μ) (s:=B) hL (measure_ne_top _ _)
  have heR : ((B\L : Set (RealCoords n)) : RealCoords n→Prop)=ᵐ[μ] ((B∩R : Set (RealCoords n)) : RealCoords n→Prop) := by
    have hab := measure_zero_iff_ae_notMem.mp hnull
    filter_upwards [hab] with x hx
    have hx' : c x≠t := hx
    apply propext
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,show x∈R from le_of_not_ge (show ¬c x≤t from h2)⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1,not_le_of_gt (lt_of_le_of_ne h2 (Ne.symm hx'))⟩
  rw [measureReal_congr heR] at H
  have hR : {x : RealCoords n | (-c) x≤ -t}=R := by ext x; simp [R,Pi.neg_apply]
  unfold halfspaceMass
  rw [hR]
  exact H

/-- Genuine two-mass ham sandwich along an antipodal family of atomless
affine projections. No multidimensional topological theorem is assumed. -/
theorem affine_two_mass_bisection {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {B : Set (RealCoords n)} (hB : MeasurableSet B)
    (c : ℝ→RealCoords n→ℝ) (hc : ∀ s,Continuous (c s)) (hAff : ∀ s,IsActualAffine (c s))
    (hct : ∀ x,Continuous (fun s=>c s x)) (hbd : ∀ s,∃ R,∀ᵐ x ∂μ,|c s x|≤R)
    (hnc : ∀ s,¬∃ t : ℝ,∀ᵐ x ∂μ,c s x=t)
    (hanti : c 1 = -(c 0)) :
    ∃ s∈Icc (0:ℝ) 1,∃ t : ℝ, halfspaceMass μ univ (c s) t=1/2∧
      halfspaceMass μ B (c s) t=μ.real B/2 := by
  classical
  have hnull : ∀ s t,μ {x | c s x=t}=0 := fun s=>affine_projection_no_atom hμ (hc s) (hAff s) (hnc s)
  have hex : ∀ s,∃! t : ℝ,halfspaceMass μ univ (c s) t=1/2 := fun s=>
    affine_cdf_exists_unique_median hμ (hc s) (hAff s) (hnull s) (hbd s)
  let m : ℝ→ℝ := fun s=>Classical.choose (hex s)
  have hm : ∀ s,halfspaceMass μ univ (c s) (m s)=1/2 :=
    fun s=>(Classical.choose_spec (hex s)).1
  have huniq : ∀ s t,halfspaceMass μ univ (c s) t=1/2→t=m s :=
    fun s t h=>(Classical.choose_spec (hex s)).2 t h
  have hmcont := affine_median_family_continuous (fun s=>(hc s).measurable) hct hnull hm huniq
  let g : ℝ→ℝ := fun s=>halfspaceMass μ B (c s) (m s)
  have hg : Continuous g := moving_halfspaceMass_continuous hB (fun s=>(hc s).measurable)
    hct hmcont (fun s=>hnull s (m s))
  have hm1 : m 1= -m 0 := by
    symm
    apply huniq 1
    rw [hanti]
    have H := opposite_halfspaceMass_sum (μ:=μ) (B:=univ) MeasurableSet.univ (hc 0).measurable (hnull 0 (m 0))
    rw [hm 0,measureReal_univ_eq_one] at H
    linarith
  have hg1 : g 0+g 1=μ.real B := by
    unfold g
    rw [hanti,hm1]
    exact opposite_halfspaceMass_sum hB (hc 0).measurable (hnull 0 (m 0))
  have hbetween : ∃ s∈Icc (0:ℝ) 1,g s=μ.real B/2 := by
    rcases le_total (g 0) (μ.real B/2) with h|h
    · have H := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hg.continuousOn
      exact H ⟨h,by linarith⟩
    · have H := intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) hg.continuousOn
      exact H ⟨by linarith,h⟩
  obtain ⟨s,hs,hs'⟩ := hbetween
  exact ⟨s,hs,m s,hm s,hs'⟩


end
end R193.Actual
