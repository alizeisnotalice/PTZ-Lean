import AcuteSets.SurvivalQuantile

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

/-- Literal actual subset slab dominance, in arbitrary transformed B,D
with the established geometric Minkowski difference identity. -/
theorem generic_slab_mass {V B D : Set (Point (n+1))} (hV : MeasurableSet V) (hD : MeasurableSet D)
    (hVB : V⊆B) (hBD : B-B=(2:ℝ) • D) (a : Point (n+1)) (c t : ℝ) :
    volume (V∩{x | |⟪a,x⟫_ℝ-c|≤t})≤volume (D∩{x | |⟪a,x⟫_ℝ|≤t}) := by
  let A := V∩{x | |⟪a,x⟫_ℝ-c|≤t}
  let G := D∩{x | |⟪a,x⟫_ℝ|≤t}
  have hmA : MeasurableSet A := hV.inter (measurableSet_le ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable measurable_const)
  have hmG : MeasurableSet G := hD.inter (measurableSet_le (continuous_const.inner continuous_id).abs.measurable measurable_const)
  apply halfDifference_equalVolume hmA hmA hmG rfl
  have hsub : (1/2:ℝ) • A+(1/2:ℝ) • (-A)⊆D := by
    rw [←smul_add,←sub_eq_add_neg]
    have hh : A-A⊆B-B := by
      rintro _ ⟨p,hp,q,hq,rfl⟩
      exact sub_mem_sub (hVB hp.1) (hVB hq.1)
    have he : (1/2:ℝ) • (A-A)⊆(1/2:ℝ) • (B-B) := by
      rintro _ ⟨z,hz,rfl⟩;exact smul_mem_smul_set (hh hz)
    rwa [hBD,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at he
  intro x hx
  refine ⟨hsub hx,?_⟩
  rcases hx with ⟨u,⟨p,hp,rfl⟩,v,⟨z,hz,rfl⟩,rfl⟩
  have hq : -z∈A := by simpa using hz
  have hp' : |⟪a,p⟫_ℝ-c|≤t := hp.2
  have hq' : |⟪a,-z⟫_ℝ-c|≤t := hq.2
  change |⟪a,(1/2:ℝ) • p+(1/2:ℝ) • z⟫_ℝ|≤t
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,show z=-(-z) by simp,inner_neg_right]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp').1,(abs_le.mp hq').2],by linarith [(abs_le.mp hp').2,(abs_le.mp hq').1]⟩

/-- Actual central quantile comparison after genuine slab domination.
Both compact-body quantiles, their exact volumes and moments are used. -/
theorem central_body_second_lower {V B D : Set (Point (n+1))}
    (hV : IsCompact V) (hD : IsCompact D) (hDv : Convex ℝ D)
    (hVpos : 0<volume.real V) (hDpos : 0<volume.real D)
    (hVD : volume.real V≤volume.real D) (hVB : V⊆B) (hBD : B-B=(2:ℝ) • D)
    (hsym : -D=D) {a : Point (n+1)} (ha : ‖a‖=1) (hvariance : directionalMoment D a=1)
    (c : ℝ) :
    (∫ u in Ioo 0 (volume.real V/volume.real D),laplaceQuantileSq u) ≤
      (1/volume.real D)*(∫ x in V,(⟪a,x⟫_ℝ-c)^2) := by
  let f := volume.real V/volume.real D
  have hf : 0<f := div_pos hVpos hDpos
  have hf1 : f≤1 := (div_le_one hDpos).mpr hVD
  obtain ⟨QD,hQD,hQDlaw,hQDlevel,_,hQDle,hQDpos,RD,hRD,hQDb⟩ := abs_directional_quantile hD hDpos ha 0
  obtain ⟨QV,hQV,hQVlaw,_,hQVcap,_,hQVpos,RV,hRV,hQVb⟩ := abs_directional_quantile hV hVpos ha c
  have hpoint (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : QD (f*u)≤QV u := by
    have hcap := generic_slab_mass hV.measurableSet hD.measurableSet hVB hBD a c (QV u)
    have hfin : volume (D∩{x | |⟪a,x⟫_ℝ|≤QV u})≠∞ := measure_ne_top_of_subset inter_subset_left hD.measure_ne_top
    have hh := ENNReal.toReal_mono hfin hcap
    change volume.real (V∩{x | |⟪a,x⟫_ℝ-c|≤QV u})≤volume.real (D∩{x | |⟪a,x⟫_ℝ|≤QV u}) at hh
    rw [hQVcap u hu] at hh
    have hfu : f*u∈Ioo (0:ℝ) 1 := ⟨mul_pos hf hu.1,(mul_le_mul_of_nonneg_right hf1 hu.1.le).trans_lt (by simpa using hu.2)⟩
    apply hQDle (f*u) hfu (QV u)
    simp only [sub_zero]
    rwa [show f*u*volume.real D=u*volume.real V by dsimp [f]; field_simp [hDpos.ne']; ring]
  have hQDs : Monotone (fun u=>QD u^2) := fun _ _ hh=>(sq_le_sq₀ (hQDb _).1 (hQDb _).1).mpr (hQD hh)
  have hQVs : Monotone (fun u=>QV u^2) := fun _ _ hh=>(sq_le_sq₀ (hQVb _).1 (hQVb _).1).mpr (hQV hh)
  have hQDsB (u : ℝ) : QD u^2∈Icc (0:ℝ) (RD^2) := ⟨sq_nonneg _, (sq_le_sq₀ (hQDb u).1 hRD.le).mpr (hQDb u).2⟩
  have hQVsB (u : ℝ) : QV u^2∈Icc (0:ℝ) (RV^2) := ⟨sq_nonneg _, (sq_le_sq₀ (hQVb u).1 hRV.le).mpr (hQVb u).2⟩
  have hDi := bounded_monotone_integrable hQDs hQDsB 0 1
  have hVi := bounded_monotone_integrable hQVs hQVsB 0 1
  have hDsi := bounded_monotone_integrable (hQDs.comp (fun _ _ hh=>mul_le_mul_of_nonneg_left hh hf.le)) (fun u=>hQDsB (f*u)) 0 1
  have hcmp := setIntegral_mono_on hDsi hVi measurableSet_Ioo (fun u hu=>
    (sq_le_sq₀ (hQDb (f*u)).1 (hQVb u).1).mpr (hpoint u hu))
  have h' := mul_le_mul_of_nonneg_left hcmp hf.le
  change f*(∫ u in Ioo 0 1,QD (f*u)^2)≤f*(∫ u in Ioo 0 1,QV u^2) at h'
  rw [quantile_scale_integral (fun t=>QD t^2) hf] at h'
  have htot := abs_quantile_integral hQD hQDlaw (fun x=>x^2) (continuous_id.pow 2).stronglyMeasurable
  simp only [sub_zero,sq_abs,normalizedBody_secondMoment,hvariance] at htot
  have hratio := abs_quantile_ratio_antitone hD hDv hDpos hsym ha hQD hQDpos hQDlevel
  have hprefix := one_crossing_central_prefix (fun u hu=>laplaceQuantileSq_positive hu) hratio hDi laplaceQuantileSq_integrable
    (htot.trans laplaceQuantileSq_integral.symm) ⟨hf.le,hf1⟩
  have hVq := abs_quantile_integral hQV hQVlaw (fun x=>x^2) (continuous_id.pow 2).stronglyMeasurable
  simp only [sq_abs] at hVq
  rw [hVq] at h'
  have hnorm : f*(∫ x,(⟪a,x⟫_ℝ-c)^2 ∂normalizedBody V)=(1/volume.real D)*(∫ x in V,(⟪a,x⟫_ℝ-c)^2) := by
    rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul]
    dsimp [f]
    field_simp [hVpos.ne',hDpos.ne'] <;> ring
  rw [hnorm] at h'
  exact hprefix.trans h'

end AcuteSets
