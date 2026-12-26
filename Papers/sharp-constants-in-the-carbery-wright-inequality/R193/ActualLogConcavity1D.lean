import R193.ActualGeometry
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.MeanInequalities

/-! An elementary one-dimensional geometric receiver for compact-set
log-concavity. Uses genuine Lebesgue CDF quantiles and the exact Hausdorff
one-measure, rather than importing an unverified Prékopa–Leindler theorem. -/
namespace R193.Actual
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable def compactCDF (A : Set ℝ) (x : ℝ) : ℝ := volume.real (A∩Iic x)

theorem compactCDF_mono {A : Set ℝ} (hA : IsCompact A) : Monotone (compactCDF A) := by
  intro x y hxy
  exact measureReal_mono (fun z hz=>⟨hz.1,(show z≤x from hz.2).trans hxy⟩)
    (ne_of_lt ((measure_mono inter_subset_left).trans_lt hA.measure_lt_top))

theorem compactCDF_diff {A : Set ℝ} (hA : IsCompact A) {x y : ℝ} (hxy : x≤y) :
    compactCDF A y-compactCDF A x ≤ y-x := by
  have heq : A∩Iic y = (A∩Iic x) ∪ (A∩Ioc x y) := by
    ext z
    constructor
    · rintro ⟨hz,hzy⟩
      by_cases hz' : z≤x
      · exact Or.inl ⟨hz,hz'⟩
      · exact Or.inr ⟨hz,lt_of_not_ge hz',hzy⟩
    · rintro (⟨hz,hzx⟩ | ⟨hz,hzxy⟩)
      · exact ⟨hz,hzx.trans hxy⟩
      · exact ⟨hz,hzxy.2⟩
  have hd : Disjoint (A∩Iic x) (A∩Ioc x y) := Set.disjoint_left.mpr
    fun z hz hz' => not_lt_of_ge hz.2 hz'.2.1
  have hf : ∀ (s : Set ℝ), s⊆A → volume s≠⊤ :=
    fun s hs=>ne_of_lt ((measure_mono hs).trans_lt hA.measure_lt_top)
  unfold compactCDF
  rw [heq,measureReal_union hd (hA.measurableSet.inter measurableSet_Ioc)
     (hf _ inter_subset_left) (hf _ inter_subset_left),add_sub_cancel_left]
  exact (measureReal_mono inter_subset_right (by simp [Real.volume_Ioc])).trans_eq
    (by rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hxy)])

theorem compactCDF_continuous {A : Set ℝ} (hA : IsCompact A) : Continuous (compactCDF A) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (compactCDF_mono hA h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [compactCDF_diff hA h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (compactCDF_mono hA h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact compactCDF_diff hA h

theorem compactCDF_exists_point {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    {t : ℝ} (ht : t∈Icc 0 1) :
    ∃ x∈A, compactCDF A x = t*volume.real A := by
  let a := sInf A
  let b := sSup A
  have ha : a∈A := hA.sInf_mem hne
  have hb : b∈A := hA.sSup_mem hne
  have ha' : ∀ x∈A, a≤x := fun x hx=>csInf_le hA.bddBelow hx
  have hb' : ∀ x∈A, x≤b := fun x hx=>le_csSup hA.bddAbove hx
  have hFa : compactCDF A a=0 := by
    unfold compactCDF
    have heq : A∩Iic a = {a} := by
      ext x
      constructor
      · intro hx
        exact mem_singleton_iff.mpr (le_antisymm hx.2 (ha' x hx.1))
      · rintro rfl
        exact ⟨ha,mem_Iic.mpr le_rfl⟩
    rw [heq]
    simp [measureReal_def]
  have hFb : compactCDF A b=volume.real A := by
    unfold compactCDF
    congr 1
    exact inter_eq_left.mpr (fun x hx => hb' x hx)
  have hval : t*volume.real A∈Icc (compactCDF A a) (compactCDF A b) := by
    rw [hFa,hFb]
    exact ⟨mul_nonneg ht.1 measureReal_nonneg,mul_le_of_le_one_left measureReal_nonneg ht.2⟩
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc (ha' b hb) (compactCDF_continuous hA).continuousOn hval
  let S := A∩Iic x
  have hS : IsCompact S := hA.inter_right isClosed_Iic
  have hSne : S.Nonempty := ⟨a,ha,hx.1⟩
  let y := sSup S
  have hy : y∈S := hS.sSup_mem hSne
  have heq : A∩Iic y = A∩Iic x := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,mem_Iic.mpr ((show z≤y from hz.2).trans (show y≤x from hy.2))⟩
    · intro hz
      exact ⟨hz.1,le_csSup hS.bddAbove hz⟩
  exact ⟨y,hy.1,by unfold compactCDF at *; rwa [heq]⟩

noncomputable def compactQuantile (A : Set ℝ) (hA : IsCompact A) (hne : A.Nonempty)
    (t : Icc (0:ℝ) 1) : ℝ :=
  Classical.choose (compactCDF_exists_point hA hne t.property)

theorem compactQuantile_spec {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (t : Icc (0:ℝ) 1) :
    compactQuantile A hA hne t∈A ∧ compactCDF A (compactQuantile A hA hne t)=(t:ℝ)*volume.real A :=
  Classical.choose_spec (compactCDF_exists_point hA hne t.property)

theorem compactQuantile_expands {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hpos : 0<volume.real A) {s t : Icc (0:ℝ) 1} (hst : s≤t) :
    (volume.real A)*((t:ℝ)-(s:ℝ)) ≤ compactQuantile A hA hne t - compactQuantile A hA hne s := by
  have hqs := (compactQuantile_spec hA hne s).2
  have hqt := (compactQuantile_spec hA hne t).2
  have hqst : compactQuantile A hA hne s≤compactQuantile A hA hne t := by
    rcases eq_or_lt_of_le hst with rfl | h
    · exact le_rfl
    · by_contra! hn
      have hm := compactCDF_mono hA hn.le
      rw [hqs,hqt] at hm
      have hh := mul_lt_mul_of_pos_right (show (s:ℝ)<(t:ℝ) from h) hpos
      linarith
  have h := compactCDF_diff hA hqst
  rw [hqs,hqt] at h
  nlinarith


theorem weighted_geom_superadd {s x y u v : ℝ}
    (hs : 0≤s) (hs1 : s≤1) (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v)
    (hX : 0<x+u) (hY : 0<y+v) :
    x^(1-s)*y^s+u^(1-s)*v^s ≤ (x+u)^(1-s)*(y+v)^s := by
  let X := x+u
  let Y := y+v
  let P := X^(1-s)*Y^s
  have hP : 0<P := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  have ham (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
      a^(1-s)*b^s ≤ P*((1-s)*(a/X)+s*(b/Y)) := by
    have hh := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-s) (w₂:=s) (by linarith) hs
      (div_nonneg ha hX.le) (div_nonneg hb hY.le) (by ring)
    have hmul := mul_le_mul_of_nonneg_left hh hP.le
    rw [Real.div_rpow ha hX.le,Real.div_rpow hb hY.le] at hmul
    have heq : P*(a^(1-s)/X^(1-s)*(b^s/Y^s)) = a^(1-s)*b^s := by
      unfold P
      field_simp [(Real.rpow_pos_of_pos hX (1-s)).ne',(Real.rpow_pos_of_pos hY s).ne'] <;> ring
    rwa [heq] at hmul
  have h1 := ham x y hx hy
  have h2 := ham u v hu hv
  have hsum : P*((1-s)*(x/X)+s*(y/Y))+P*((1-s)*(u/X)+s*(v/Y))=P := by
    rw [← mul_add]
    have hx' : x/X+u/X=1 := by rw [← add_div]; exact div_self hX.ne'
    have hy' : y/Y+v/Y=1 := by rw [← add_div]; exact div_self hY.ne'
    have heq : (1-s)*(x/X)+s*(y/Y)+((1-s)*(u/X)+s*(v/Y)) =
        (1-s)*(x/X+u/X)+s*(y/Y+v/Y) := by ring
    rw [heq,hx',hy']
    ring
  change _≤P
  linarith

noncomputable def geomSet (s : ℝ) (A B : Set ℝ) : Set ℝ :=
  (fun z : ℝ×ℝ=>z.1^(1-s)*z.2^s) '' (A ×ˢ B)

theorem geomSet_compact {s : ℝ} (hs : 0≤s) (hs1 : s≤1)
    {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (geomSet s A B) := by
  apply (hA.prod hB).image_of_continuousOn
  intro z hz
  have h1 : ContinuousAt (fun w : ℝ×ℝ=>w.1^(1-s)) z :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp continuous_fst.continuousAt
  have h2 : ContinuousAt (fun w : ℝ×ℝ=>w.2^s) z :=
    (Real.continuousAt_rpow_const _ _ (Or.inr hs)).comp continuous_snd.continuousAt
  exact (h1.mul h2).continuousWithinAt

theorem geomSet_volume_lower {s : ℝ} (hs : 0<s) (hs1 : s<1) {A B : Set ℝ}
    (hA : IsCompact A) (hB : IsCompact B) (hAp : A ⊆ Ioi 0) (hBp : B ⊆ Ioi 0) :
    (volume.real A)^(1-s)*(volume.real B)^s ≤ volume.real (geomSet s A B) := by
  classical
  let a := volume.real A
  let b := volume.real B
  have ha0 : 0≤a := measureReal_nonneg
  have hb0 : 0≤b := measureReal_nonneg
  by_cases ha : a=0
  · change a^(1-s)*b^s≤_; rw [ha,Real.zero_rpow (ne_of_gt (by linarith : 0<1-s)),zero_mul]
    exact measureReal_nonneg
  by_cases hb : b=0
  · change a^(1-s)*b^s≤_; rw [hb,Real.zero_rpow hs.ne',mul_zero]
    exact measureReal_nonneg
  have hap : 0<a := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hbp : 0<b := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hneA : A.Nonempty := by
    by_contra h
    exact ha (by unfold a; simp [Set.not_nonempty_iff_eq_empty.mp h])
  have hneB : B.Nonempty := by
    by_contra h
    exact hb (by unfold b; simp [Set.not_nonempty_iff_eq_empty.mp h])
  let qA := compactQuantile A hA hneA
  let qB := compactQuantile B hB hneB
  let P := a^(1-s)*b^s
  let g : Icc (0:ℝ) 1→ℝ := fun t=> qA t^(1-s)*qB t^s
  have hP : 0<P := mul_pos (Real.rpow_pos_of_pos hap _) (Real.rpow_pos_of_pos hbp _)
  have hqa (t : Icc (0:ℝ) 1) : 0<qA t := hAp (compactQuantile_spec hA hneA t).1
  have hqb (t : Icc (0:ℝ) 1) : 0<qB t := hBp (compactQuantile_spec hB hneB t).1
  have hexp {u v : Icc (0:ℝ) 1} (huv : u≤v) : P*((v:ℝ)-(u:ℝ)) ≤ g v-g u := by
    rcases eq_or_lt_of_le huv with rfl | huv'
    · simp
    let d := (v:ℝ)-(u:ℝ)
    have hd : 0<d := sub_pos.mpr huv'
    have hda : a*d ≤ qA v-qA u := compactQuantile_expands hA hneA hap huv
    have hdb : b*d ≤ qB v-qB u := compactQuantile_expands hB hneB hbp huv
    have hxa : 0<qA u+a*d := add_pos (hqa u) (mul_pos hap hd)
    have hyb : 0<qB u+b*d := add_pos (hqb u) (mul_pos hbp hd)
    have hsum := weighted_geom_superadd (x:=qA u) (y:=qB u) (u:=a*d) (v:=b*d)
      hs.le hs1.le (hqa u).le (hqb u).le (by positivity) (by positivity) hxa hyb
    have hmono : (qA u+a*d)^(1-s)*(qB u+b*d)^s ≤ g v := by
      unfold g
      exact mul_le_mul (Real.rpow_le_rpow hxa.le (by linarith) (by linarith))
        (Real.rpow_le_rpow hyb.le (by linarith) hs.le)
        (Real.rpow_nonneg hyb.le _) (Real.rpow_nonneg (hqa v).le _)
    have hgeom : (a*d)^(1-s)*(b*d)^s=P*d := by
      rw [Real.mul_rpow ha0 hd.le,Real.mul_rpow hb0 hd.le]
      unfold P
      rw [show a^(1-s)*d^(1-s)*(b^s*d^s)=(a^(1-s)*b^s)*(d^(1-s)*d^s) by ring,
        ← Real.rpow_add hd,sub_add_cancel,Real.rpow_one]
    rw [hgeom] at hsum
    change g u + P*d ≤ _ at hsum
    change P*d ≤ g v-g u
    linarith [hsum.trans hmono]
  let K : ℝ≥0 := ⟨P⁻¹, (inv_pos.mpr hP).le⟩
  have hanti : AntilipschitzWith K g := AntilipschitzWith.of_le_mul_dist (fun u v=>by
    rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
    change |(u:ℝ)-(v:ℝ)| ≤ P⁻¹*|g u-g v|
    rcases le_total u v with h | h
    · have h' := hexp h
      have hval : (u:ℝ)≤v := h
      have hg : g u≤g v := by nlinarith
      rw [abs_of_nonpos (sub_nonpos.mpr hval),abs_of_nonpos (sub_nonpos.mpr hg)]
      calc -((u:ℝ)-(v:ℝ))=P⁻¹*(P*((v:ℝ)-(u:ℝ))) := by field_simp [hP.ne'] <;> ring
        _ ≤ _ := by rw [neg_sub]; exact mul_le_mul_of_nonneg_left h' (inv_pos.mpr hP).le
    · have h' := hexp h
      have hval : (v:ℝ)≤u := h
      have hg : g v≤g u := by nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hval),abs_of_nonneg (sub_nonneg.mpr hg)]
      calc (u:ℝ)-(v:ℝ)=P⁻¹*(P*((u:ℝ)-(v:ℝ))) := by field_simp [hP.ne']
        _≤_ := mul_le_mul_of_nonneg_left h' (inv_pos.mpr hP).le)
  have hHaus := hanti.le_hausdorffMeasure_image (d:=1) (by norm_num) Set.univ
  have hvol : μH[1] (Set.univ : Set ↑(Icc (0:ℝ) 1)) = 1 := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ)≤1)),Set.image_univ,Subtype.range_coe,hausdorffMeasure_real,Real.volume_Icc]
    norm_num
  rw [hvol,hausdorffMeasure_real,ENNReal.rpow_one] at hHaus
  have hsub : g '' Set.univ ⊆ geomSet s A B := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(qA t,qB t),⟨(compactQuantile_spec hA hneA t).1,(compactQuantile_spec hB hneB t).1⟩,rfl⟩
  have hfin := (geomSet_compact hs.le hs1.le hA hB).measure_ne_top (μ:=volume)
  have hbound := hHaus.trans (mul_le_mul_left' (measure_mono hsub) (K:ℝ≥0∞))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_one,ENNReal.coe_toReal] at hr
  change 1≤P⁻¹*volume.real (geomSet s A B) at hr
  change P≤_
  have hh : (1:ℝ) ≤ volume.real (geomSet s A B)/P := by rwa [div_eq_inv_mul]
  simpa using (le_div_iff₀ hP).mp hh


noncomputable def expToUniform (x : ℝ) := Real.exp (-x)

instance exponentialLaw_noAtoms : NoAtoms exponentialLaw := by
  unfold exponentialLaw densityLaw
  infer_instance

theorem expToUniform_measurable : Measurable expToUniform := by unfold expToUniform; fun_prop
theorem expToUniform_continuous : Continuous expToUniform := by unfold expToUniform; fun_prop
theorem expToUniform_injective : Function.Injective expToUniform := by
  intro x y h
  have hh := Real.exp_injective h
  linarith

theorem exponentialLaw_map_uniform :
    exponentialLaw.map expToUniform = volume.restrict (Icc (0:ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply expToUniform_measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have heq : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (min t 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1,le_min hx.1 hx.2.2⟩
    · intro hx
      exact ⟨(min_le_left ..).trans' hx.2,⟨hx.1,hx.2.trans (min_le_right ..)⟩⟩
  rw [heq]
  by_cases ht : t≤0
  · have he : expToUniform ⁻¹' Iic t = ∅ := by
      ext x
      simp only [mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      exact not_le_of_gt ((Real.exp_pos (-x)).trans_le' ht)
    rw [he,measure_empty,Real.volume_Icc,sub_zero]
    exact (ENNReal.ofReal_eq_zero.mpr (min_le_left t 1 |>.trans ht)).symm
  · have hp : 0<t := lt_of_not_ge ht
    have he : expToUniform ⁻¹' Iic t = Ici (-Real.log t) := by
      ext x
      change Real.exp (-x)≤t ↔ -Real.log t≤x
      have hh : Real.exp (-x)≤t ↔ -x≤Real.log t := calc
        Real.exp (-x)≤t ↔ Real.exp (-x)≤Real.exp (Real.log t) := by rw [Real.exp_log hp]
        _ ↔ _ := Real.exp_le_exp
      rw [hh]
      constructor <;> intro h <;> linarith
    rw [he,← measure_congr (μ:=exponentialLaw) (Ioi_ae_eq_Ici (a := -Real.log t)),
      Real.volume_Icc,sub_zero]
    -- Exact equality is easier by injectivity of toReal on finite measures.
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.ofReal_ne_top |>.mp
    rw [← MeasureTheory.measureReal_def, exponentialLaw_survival, ENNReal.toReal_ofReal (le_min hp.le (by norm_num))]
    by_cases ht1 : t≤1
    · have hlog : 0≤-Real.log t := neg_nonneg.mpr (Real.log_nonpos hp.le ht1)
      rw [expSurv_eq hlog,neg_neg,Real.exp_log hp,min_eq_left ht1]
    · have hlog : -Real.log t≤0 := neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge ht1))
      rw [min_eq_right (le_of_not_ge ht1)]
      simp [expSurv,hlog]

theorem expToUniform_image_fin {A : Set ℝ} (hA : IsCompact A) (hpos : A⊆Ici 0) :
    exponentialLaw A = volume (expToUniform '' A) := by
  have hcompact := hA.image expToUniform_continuous
  have hsub : expToUniform '' A ⊆ Icc 0 1 := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos hy))⟩
  have heq : expToUniform ⁻¹' (expToUniform '' A)=A := Set.preimage_image_eq A expToUniform_injective
  have hmap := congrArg (fun μ : Measure ℝ=>μ (expToUniform '' A)) exponentialLaw_map_uniform
  change (exponentialLaw.map expToUniform) (expToUniform '' A) = (volume.restrict (Icc (0:ℝ) 1)) (expToUniform '' A) at hmap
  rw [Measure.map_apply expToUniform_measurable hcompact.measurableSet,heq,
      Measure.restrict_apply hcompact.measurableSet,inter_eq_left.mpr hsub] at hmap
  exact hmap

theorem expLaw_nonneg_inter (A : Set ℝ) : exponentialLaw (A∩Ici 0) = exponentialLaw A := by
  apply measure_congr
  filter_upwards [exponentialLaw_supported] with x hx
  change (x∈A ∧ 0≤x) = (x∈A)
  simp [hx.le]

theorem geomImage_affine {A B : Set ℝ} {s : ℝ} :
    geomSet s (expToUniform '' A) (expToUniform '' B) =
      expToUniform '' ((1-s) • A+s • B) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    refine ⟨(1-s)*a+s*b,?_,?_⟩
    · exact Set.mem_add.mpr ⟨(1-s)*a,Set.mem_smul_set.mpr ⟨a,ha,by simp [smul_eq_mul]⟩,s*b,Set.mem_smul_set.mpr ⟨b,hb,by simp [smul_eq_mul]⟩,rfl⟩
    · simp only [expToUniform,← Real.exp_mul,← Real.exp_add]
      congr 1
      ring
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨v,hv,rfl⟩ := Set.mem_smul_set.mp hb
    refine ⟨(expToUniform u,expToUniform v),⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩,?_⟩
    simp only [expToUniform,← Real.exp_mul,← Real.exp_add,smul_eq_mul]
    congr 1
    ring

theorem exponentialLaw_logConcave_compacts (A B : Set ℝ) (hA : IsCompact A) (hB : IsCompact B)
    (s : ℝ) (hs : 0<s) (hs1 : s<1) :
    (exponentialLaw.real A)^(1-s)*(exponentialLaw.real B)^s ≤ exponentialLaw.real ((1-s) • A+s • B) := by
  let A0 := A∩Ici (0:ℝ)
  let B0 := B∩Ici (0:ℝ)
  have hA0 : IsCompact A0 := hA.inter_right isClosed_Ici
  have hB0 : IsCompact B0 := hB.inter_right isClosed_Ici
  let M := (1-s) • A0+s • B0
  have hM : IsCompact M := (hA0.smul _).add (hB0.smul _)
  have hMpos : M ⊆ Ici 0 := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hb
    change 0≤(1-s)*x+s*y
    exact add_nonneg (mul_nonneg (by linarith) hx.2) (mul_nonneg hs.le hy.2)
  have hMsub : M ⊆ (1-s) • A+s • B :=
    Set.add_subset_add (Set.smul_set_mono inter_subset_left) (Set.smul_set_mono inter_subset_left)
  have hleftA : exponentialLaw.real A = volume.real (expToUniform '' A0) := by
    simp only [MeasureTheory.measureReal_def]
    rw [← expLaw_nonneg_inter A,expToUniform_image_fin hA0 inter_subset_right]
  have hleftB : exponentialLaw.real B = volume.real (expToUniform '' B0) := by
    simp only [MeasureTheory.measureReal_def]
    rw [← expLaw_nonneg_inter B,expToUniform_image_fin hB0 inter_subset_right]
  have hgeom := geomSet_volume_lower hs hs1 (hA0.image expToUniform_continuous) (hB0.image expToUniform_continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact Real.exp_pos _) (by rintro _ ⟨x,hx,rfl⟩; exact Real.exp_pos _)
  rw [hleftA,hleftB]
  rw [geomImage_affine] at hgeom
  have hright : volume.real (expToUniform '' M) = exponentialLaw.real M := by
    simp only [MeasureTheory.measureReal_def]
    rw [expToUniform_image_fin hM hMpos]
  exact hgeom.trans (hright.le.trans (measureReal_mono hMsub))


def coordOne (x : ℝ) : RealCoords 1 := fun _=>x

theorem coordOne_continuous : Continuous coordOne := continuous_pi (fun _=>continuous_id)

theorem coordOne_measurable : Measurable coordOne := coordOne_continuous.measurable

theorem coordOne_eval (x : RealCoords 1) : coordOne (x 0) = x := by
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  rfl

noncomputable def exponentialCoordLaw : Measure (RealCoords 1) :=
  exponentialLaw.map coordOne

instance exponentialCoordLaw_probability : IsProbabilityMeasure exponentialCoordLaw := by
  constructor
  rw [exponentialCoordLaw,Measure.map_apply coordOne_measurable MeasurableSet.univ,preimage_univ,measure_univ]

theorem coordOne_preimage (A : Set (RealCoords 1)) :
    coordOne ⁻¹' A = (fun x : RealCoords 1=>x 0) '' A := by
  ext y
  constructor
  · intro hy
    exact ⟨coordOne y,hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    change coordOne (x 0)∈A
    rwa [coordOne_eval]

theorem coordOne_preimage_compact {A : Set (RealCoords 1)} (hA : IsCompact A) :
    IsCompact (coordOne ⁻¹' A) := by
  rw [coordOne_preimage]
  exact hA.image (continuous_apply 0)

theorem coordOne_affine_preimage (A B : Set (RealCoords 1)) (s : ℝ) :
    coordOne ⁻¹' ((1-s)•A+s•B) = (1-s)•(coordOne ⁻¹' A)+s•(coordOne ⁻¹' B) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,b,hb,heq⟩ := Set.mem_add.mp hy
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hb
    have hxy := congrFun heq 0
    change (1-s)*x 0+s*z 0=y at hxy
    refine Set.mem_add.mpr ⟨(1-s)•(x 0),Set.mem_smul_set.mpr ⟨x 0,?_,rfl⟩,
      s•(z 0),Set.mem_smul_set.mpr ⟨z 0,?_,rfl⟩,?_⟩
    · change coordOne (x 0)∈A
      rwa [coordOne_eval]
    · change coordOne (z 0)∈B
      rwa [coordOne_eval]
    · exact hxy
  · intro hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hy
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hb
    change coordOne ((1-s)•x+s•z) ∈ ((1-s)•A+s•B)
    exact Set.mem_add.mpr ⟨(1-s)•coordOne x,Set.mem_smul_set.mpr ⟨coordOne x,hx,rfl⟩,
      s•coordOne z,Set.mem_smul_set.mpr ⟨coordOne z,hz,rfl⟩,rfl⟩

theorem exponentialCoordLaw_logConcave : LogConcaveMeasure exponentialCoordLaw := by
  intro A B hA hB s hs hs1
  have hM : IsCompact ((1-s)•A+s•B) := (hA.smul _).add (hB.smul _)
  simp only [exponentialCoordLaw,MeasureTheory.measureReal_def,Measure.map_apply coordOne_measurable hA.measurableSet,
    Measure.map_apply coordOne_measurable hB.measurableSet,Measure.map_apply coordOne_measurable hM.measurableSet]
  rw [coordOne_affine_preimage]
  exact exponentialLaw_logConcave_compacts _ _ (coordOne_preimage_compact hA) (coordOne_preimage_compact hB) s hs hs1

theorem exponentialCoordLaw_marginal :
    (exponentialCoordLaw.map (fun x : RealCoords 1=>x 0)) = exponentialLaw := by
  rw [exponentialCoordLaw,Measure.map_map (by fun_prop) coordOne_measurable]
  rw [show (fun x : RealCoords 1=>x 0) ∘ coordOne = id from rfl,Measure.map_id]

def UniformLogConcaveScalarBound (k : ℕ) (r C : ℝ) : Prop :=
  ∀ (n : ℕ) (μ : Measure (RealCoords n)), IsProbabilityMeasure μ → LogConcaveMeasure μ →
    ∀ P : VectorPolynomial n ℝ, vpDegreeLE P k → ∀ u>0,
    Integrable (fun x => (vpSize P x)^r) μ → 0<momentNorm μ (vpSize P) r →
    μ.real {x | vpSize P x≤u} ≤ C*(u/momentNorm μ (vpSize P) r)^(1/(k:ℝ))

theorem exponentialScalarBound_of_logconcave {k : ℕ} {r C : ℝ}
    (hC : UniformLogConcaveScalarBound k r C) :
    UniformScalarBound exponentialLaw k r C := by
  intro P hP u hu hPi hN
  let Q := coordLift (0:Fin 1) P
  let μ := exponentialCoordLaw
  have hmap := exponentialCoordLaw_marginal
  have hmeas : Measurable (fun x : RealCoords 1=>x 0) := by fun_prop
  have hsize : ∀ x, vpSize Q x=|P.eval (x 0)| := by simp [Q,vpSize,coordLift_eval,Real.norm_eq_abs]
  have hPM : Measurable (fun w : ℝ=>|P.eval w|^r) := P.continuous.abs.measurable.pow_const r
  have hQi : Integrable (fun x=>(vpSize Q x)^r) μ := by
    have h := (integrable_map_measure hPM.aestronglyMeasurable hmeas.aemeasurable).mp
      (show Integrable (fun w : ℝ=>|P.eval w|^r) ((exponentialCoordLaw.map (fun x=>x 0))) by rw [hmap]; exact hPi)
    simpa only [Function.comp_def,hsize] using h
  have hN_eq : momentNorm μ (vpSize Q) r =
      momentNorm exponentialLaw (fun w=>|P.eval w|) r := by
    unfold momentNorm
    simp_rw [hsize]
    rw [← integral_map hmeas.aemeasurable hPM.aestronglyMeasurable]
    change _ = _
    rw [show μ.map (fun x=>x 0)=exponentialLaw from hmap]
  have hset : μ.real {x | vpSize Q x≤u} = exponentialLaw.real {w | |P.eval w|≤u} := by
    rw [← hmap,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
      Measure.map_apply hmeas (measurableSet_le P.continuous.abs.measurable measurable_const)]
    have hs : {x | vpSize Q x≤u} = (fun x : RealCoords 1=>x 0) ⁻¹' {w | |P.eval w|≤u} := by
      ext x; simp [hsize]
    rw [hs]
  have hb := hC 1 μ inferInstance exponentialCoordLaw_logConcave Q
    (coordLift_degreeLE 0 P hP) u hu hQi (by rwa [hN_eq])
  rwa [hset,hN_eq] at hb

theorem actual_logconcave_least_constant {k : ℕ} (hk : 1≤k) {r C : ℝ}
    (hr : 0<r) (hC : UniformLogConcaveScalarBound k r C) :
    C_kr k r (expMoment ((k:ℝ)*r)) ≤ C :=
  actual_exponential_least_constant hk hr (exponentialScalarBound_of_logconcave hC)

theorem actual_logconcave_isLeast (hF : FradeliziExpBridge.{0}) {k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformLogConcaveScalarBound k r C} (C_kr k r (expMoment ((k:ℝ)*r))) := by
  constructor
  · intro n μ hμ hlog P hP u hu hPi hN
    letI := hμ
    exact actual_polynomial_logconcave_upper hF μ hlog P hk hP hr hu hPi hN
  · intro C hC
    exact actual_logconcave_least_constant hk hr hC

end R193.Actual
