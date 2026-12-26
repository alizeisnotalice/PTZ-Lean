import R193.ActualDilationBridge
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! Direct one-dimensional geometric dilation, using an actual mass-defect
coordinate and its Jacobian on the receiver complement. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

def realDilation (F : Set ℝ) (T : ℝ) : Set ℝ :=
  {x | ∃ l r, l<r ∧ x∈Icc l r ∧ r-l<T*volume.real (F∩Icc l r)}

theorem actual_realDilation_open {F : Set ℝ} (hF : IsCompact F) {T : ℝ} (hT : 0<T) :
    IsOpen (realDilation F T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨l,r,hlr,hx,hgap⟩
  let ε := (T*volume.real (F∩Icc l r)-(r-l))/4
  have hε : 0<ε := by dsimp [ε]; linarith
  have H : Ioo (l-ε) (r+ε)⊆realDilation F T := by
    intro y hy
    have hm : volume.real (F∩Icc l r)≤volume.real (F∩Icc (l-ε) (r+ε)) :=
      measureReal_mono (μ:=volume) (fun z hz=>⟨hz.1,
        ⟨by linarith [show l≤z from hz.2.1], by linarith [show z≤r from hz.2.2]⟩⟩)
        (hF.inter_right isClosed_Icc).measure_ne_top
    refine ⟨l-ε,r+ε,by linarith,⟨hy.1.le,hy.2.le⟩,?_⟩
    have h := mul_le_mul_of_nonneg_left hm hT.le
    dsimp [ε] at *
    linarith
  exact mem_of_superset (Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])) H

theorem compactCDF_diff_exact {F : Set ℝ} (hF : IsCompact F) {x y : ℝ} (hxy : x≤y) :
    compactCDF F y-compactCDF F x=volume.real (F∩Icc x y) := by
  let A := F∩Iic x
  let B := F∩Icc x y
  have hu : A∪B=F∩Iic y := by
    ext z
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hxy⟩
      · exact ⟨h.1,h.2.2⟩
    · intro h
      rcases le_total z x with h'|h'
      · exact Or.inl ⟨h.1,h'⟩
      · exact Or.inr ⟨h.1,h',h.2⟩
  have hn : A∩B⊆{x} := by
    intro z hz
    exact mem_singleton_iff.mpr (le_antisymm hz.1.2 hz.2.2.1)
  have hzero : volume.real (A∩B)=0 := measureReal_mono_null hn (by simp [measureReal_def]) (by simp)
  have he := measureReal_union_add_inter (μ:=volume) (s:=A) (t:=B)
    (hF.measurableSet.inter measurableSet_Icc)
    (hF.inter_right isClosed_Iic).measure_ne_top (hF.inter_right isClosed_Icc).measure_ne_top
  rw [hu,hzero,add_zero] at he
  change volume.real (F∩Iic y)=volume.real (F∩Iic x)+volume.real (F∩Icc x y) at he
  unfold compactCDF
  linarith

def massDefect (F : Set ℝ) (T x : ℝ) : ℝ := x-T*compactCDF F x

theorem defect_forward {F : Set ℝ} (hF : IsCompact F) {T x y : ℝ} (hxy : x≤y)
    (h : x∉realDilation F T ∨ y∉realDilation F T) :
    massDefect F T x≤massDefect F T y := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · exact le_rfl
  have hineq : T*volume.real (F∩Icc x y)≤y-x := by
    by_contra! h'
    rcases h with h|h
    · exact h ⟨x,y,hlt,left_mem_Icc.mpr hxy,h'⟩
    · exact h ⟨x,y,hlt,right_mem_Icc.mpr hxy,h'⟩
  unfold massDefect
  rw [←compactCDF_diff_exact hF hxy] at hineq
  nlinarith

/-- Complement points cannot be Lebesgue-density-one points of F. -/
theorem actual_realDilation_misses_only_null {F : Set ℝ} (hF : IsCompact F)
    {T : ℝ} (hT : 1<T) : volume (F∩(realDilation F T)ᶜ)=0 := by
  have hD := actual_realDilation_open hF (show 0<T by linarith)
  have hAe := Besicovitch.ae_tendsto_measure_inter_div (volume:Measure ℝ) F
  rw [ae_restrict_iff' hF.measurableSet] at hAe
  rw [measure_zero_iff_ae_nmem]
  filter_upwards [hAe] with x hx
  rintro ⟨hxF,hxD⟩
  have hlim := hx hxF
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (F∩Metric.closedBall x r)/volume (Metric.closedBall x r)≤ENNReal.ofReal (1/T) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0<r := hr
    rw [Real.volume_closedBall,Real.closedBall_eq_Icc]
    have hineq : T*volume.real (F∩Icc (x-r) (x+r))≤2*r := by
      by_contra! h'
      exact hxD ⟨x-r,x+r,by linarith,⟨by linarith,by linarith⟩,by linarith⟩
    have h1 : ENNReal.ofReal (2*r)≠0 := by positivity
    rw [ENNReal.div_le_iff h1 ENNReal.ofReal_ne_top]
    rw [←ENNReal.ofReal_mul (by positivity : 0≤1/T)]
    apply (ENNReal.toReal_le_toReal (hF.inter_right isClosed_Icc).measure_ne_top ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by positivity)]
    change volume.real (F∩Icc (x-r) (x+r)) ≤ 1/T*(2*r)
    have h' : volume.real (F∩Icc (x-r) (x+r))≤(2*r)/T := (le_div_iff₀ (show 0<T by linarith)).2 (by simpa [mul_comm] using hineq)
    convert h' using 1 <;> ring
  have hle := le_of_tendsto hlim hb
  have he : (1:ℝ)≤1/T := by
    have hle' := (ENNReal.toReal_le_toReal ENNReal.one_ne_top ENNReal.ofReal_ne_top).2 hle
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hle'
  have h' := (le_div_iff₀ (show 0<T by linarith)).1 he
  linarith

/-- At every point outside the compact source, cumulative mass is locally
constant and the mass-defect transport is a translation. -/
theorem massDefect_local {F : Set ℝ} (hF : IsCompact F) (T : ℝ) {x : ℝ} (hx : x∉F) :
    ∃ ε>0, ∀ y∈Metric.ball x ε, massDefect F T y=y-T*compactCDF F x := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hF.isClosed.isOpen_compl x hx
  refine ⟨ε,hε,?_⟩
  intro y hy
  have hdisj : F∩Icc (min x y) (max x y)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hdist : |y-x|<ε := by simpa [Metric.mem_ball,Real.dist_eq] using hy
    have hz' : z∈Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have h := abs_lt.mp hdist
      rcases le_total x y with hxy|hyx
      · rw [min_eq_left hxy,max_eq_right hxy] at hz
        exact ⟨by linarith [show x≤z from hz.2.1],by linarith [show z≤y from hz.2.2]⟩
      · rw [min_eq_right hyx,max_eq_left hyx] at hz
        exact ⟨by linarith [show y≤z from hz.2.1],by linarith [show z≤x from hz.2.2]⟩
    exact hball hz' hz.1
  have hc : compactCDF F y=compactCDF F x := by
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left hxy,max_eq_right hxy] at hdisj
      have h := compactCDF_diff_exact hF hxy
      rw [hdisj] at h
      simpa using (sub_eq_zero.mp (by simpa using h : compactCDF F y-compactCDF F x=0))
    · rw [min_eq_right hyx,max_eq_left hyx] at hdisj
      have h := compactCDF_diff_exact hF hyx
      rw [hdisj] at h
      exact (sub_eq_zero.mp (by simpa using h : compactCDF F x-compactCDF F y=0)).symm
  simp [massDefect,hc]

theorem massDefect_injective_on_receiver {F : Set ℝ} (hF : IsCompact F) (T : ℝ) :
    Set.InjOn (massDefect F T) ((realDilation F T)ᶜ\F) := by
  have hlt : ∀ x∈((realDilation F T)ᶜ\F), ∀ y∈((realDilation F T)ᶜ\F), x<y →
      massDefect F T x < massDefect F T y := by
    intro x hx y hy hxy
    obtain ⟨ε,hε,hlocal⟩ := massDefect_local hF T hx.2
    let z := x+min (ε/2) ((y-x)/2)
    have hz : x<z := by
      have hh : 0<min (ε/2) ((y-x)/2) := lt_min (by positivity) (div_pos (sub_pos.mpr hxy) (by norm_num))
      dsimp [z]
      linarith
    have hzy : z≤y := by
      have hh := min_le_right (ε/2) ((y-x)/2)
      dsimp [z]
      linarith
    have hzball : z∈Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.le)]
      have hh := min_le_left (ε/2) ((y-x)/2)
      dsimp [z]
      linarith
    have hz' := hlocal z hzball
    have h := defect_forward hF hzy (Or.inr hy.1)
    unfold massDefect at *
    linarith
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((ne_of_lt (hlt x hx y hy h)) he)
  · exact h
  · exact False.elim ((ne_of_lt (hlt y hy x hx h)) he.symm)

theorem massDefect_derivative {F : Set ℝ} (hF : IsCompact F) (T : ℝ) {x : ℝ} (hx : x∉F) :
    HasFDerivAt (massDefect F T) (ContinuousLinearMap.id ℝ ℝ) x := by
  obtain ⟨ε,hε,hlocal⟩ := massDefect_local hF T hx
  have h := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const (T*compactCDF F x)
  apply h.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact hlocal y hy

/-- Exact 1D volume dilation bound for every genuine compact set F inside
a real interval. No finite-component hypothesis or smooth source required.

The mass-defect coordinate ψ(x)=x−T·|F∩(-∞,x]| is ordered on both sides of
every receiver point. On the receiver outside F it is locally a translation
and injective, hence preserves receiver measure by the actual area formula.
Density theorem disposes of the source/receiver overlap. -/
theorem actual_uniform_volume_dilation {F : Set ℝ} (hF : IsCompact F) {a b T : ℝ}
    (hFB : F⊆Icc a b) (hab : a≤b) (hT : 1<T) :
    volume.real (Icc a b∩(realDilation F T)ᶜ)≤max (b-a-T*volume.real F) 0 := by
  let E := Icc a b∩(realDilation F T)ᶜ
  let S := E\F
  let ψ := massDefect F T
  have hE : IsCompact E := isCompact_Icc.inter_right (actual_realDilation_open hF (by linarith)).isClosed_compl
  have hS : MeasurableSet S := hE.measurableSet.diff hF.measurableSet
  have hnull : volume (E∩F)=0 := by
    apply measure_mono_null _ (actual_realDilation_misses_only_null hF hT)
    intro x hx
    exact ⟨hx.2,hx.1.2⟩
  have hvol : volume.real S=volume.real E := by
    apply measureReal_diff_null' _ hE.measure_ne_top
    rw [measureReal_def,hnull,ENNReal.toReal_zero]
  have hsubset : ψ '' S ⊆ Icc (ψ a) (ψ b) := by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨defect_forward hF hx.1.1.1 (Or.inr hx.1.2),
      defect_forward hF hx.1.1.2 (Or.inl hx.1.2)⟩
  have hinj : Set.InjOn ψ S := by
    intro x hx y hy he
    exact massDefect_injective_on_receiver hF T ⟨hx.1.2,hx.2⟩ ⟨hy.1.2,hy.2⟩ he
  have hderiv : ∀ x∈S, HasFDerivWithinAt ψ (ContinuousLinearMap.id ℝ ℝ) S x :=
    fun x hx=>(massDefect_derivative hF T hx.2).hasFDerivWithinAt
  have himage : volume (ψ '' S)=volume S := by
    have he := lintegral_abs_det_fderiv_eq_addHaar_image (volume:Measure ℝ) hS hderiv hinj
    have hid : (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ).det=1 := LinearMap.det_id
    rw [hid] at he
    simpa [lintegral_const,Measure.restrict_apply MeasurableSet.univ] using he.symm
  have haF : compactCDF F a=0 := by
    unfold compactCDF
    apply measureReal_mono_null (μ:=volume) (s₂:={a}) _
      (by simp [measureReal_def]) (by simp)
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.2 (hFB hx.1).1)
  have hbF : compactCDF F b=volume.real F := by
    unfold compactCDF
    rw [inter_eq_left.mpr (show F⊆Iic b from fun x hx=>(hFB hx).2)]
  have hlen : ψ b-ψ a=b-a-T*volume.real F := by
    dsimp [ψ,massDefect]
    rw [haF,hbF]
    ring
  calc
    volume.real E=volume.real S := hvol.symm
    _=volume.real (ψ '' S) := by rw [measureReal_def,measureReal_def,himage]
    _≤volume.real (Icc (ψ a) (ψ b)) := measureReal_mono hsubset (by simp [Real.volume_Icc])
    _=max (b-a-T*volume.real F) 0 := by rw [Real.volume_real_Icc,hlen]

/-- Evaluation at the unique coordinate preserves the actual product
Lebesgue measure, with no arbitrary Haar scaling constant. -/
theorem coordOne_volume_preserving_eval :
    MeasurePreserving (fun x : RealCoords 1=>x 0) volume volume := by
  convert volume_preserving_piUnique (fun _ : Fin 1=>ℝ) using 1

theorem coordOne_volume_preimage {S : Set (RealCoords 1)} (hS : MeasurableSet S) :
    volume (coordOne ⁻¹' S)=volume S := by
  have h := coordOne_volume_preserving_eval.measure_preimage
    (coordOne_measurable hS).nullMeasurableSet
  have he : (fun x : RealCoords 1=>x 0) ⁻¹' (coordOne ⁻¹' S)=S := by
    ext x
    simp [coordOne_eval]
  rwa [he,eq_comm] at h

theorem coordOne_normalized_volume {K S : Set (RealCoords 1)} (hK : IsConvexBody K)
    (hS : MeasurableSet S) :
    (normalizedVolume K).real S =
      volume.real (coordOne ⁻¹' S ∩ coordOne ⁻¹' K)/volume.real (coordOne ⁻¹' K) := by
  rw [normalizedVolume,measureReal_def,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hS,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul,
    ←coordOne_volume_preimage hK.1.measurableSet,
    ←coordOne_volume_preimage (hS.inter hK.1.measurableSet)]
  rfl

theorem coordOne_convex_body_interval {K : Set (RealCoords 1)} (hK : IsConvexBody K) :
    ∃ a b : ℝ, a<b ∧ coordOne ⁻¹' K=Icc a b := by
  let B := coordOne ⁻¹' K
  have hB : IsCompact B := coordOne_preimage_compact hK.1
  have hne : B.Nonempty := by
    obtain ⟨x,hx⟩ := hK.2.2
    exact ⟨x 0,by simpa [B,coordOne_eval] using (interior_subset hx : x∈K)⟩
  have hBc : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change coordOne (a • x+b • y)∈K
    exact hK.2.1 hx hy ha hb hab
  let a := sInf B
  let b := sSup B
  have ha : a∈B := hB.sInf_mem hne
  have hb : b∈B := hB.sSup_mem hne
  have hBeq : B=Icc a b := by
    apply subset_antisymm _ (hBc.ordConnected.out ha hb)
    exact fun z hz=>⟨csInf_le hB.bddBelow hz,le_csSup hB.bddAbove hz⟩
  have hpos : 0<volume B := by
    rw [coordOne_volume_preimage hK.1.measurableSet]
    exact (isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)
  rw [hBeq,Real.volume_Icc] at hpos
  exact ⟨a,b,sub_pos.mp (ENNReal.ofReal_pos.mp hpos),hBeq⟩

/-- Actual Fradelizi polynomial comparison on every one-dimensional
uniform convex body; no external geometric premise. -/
theorem actual_body_one_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (RealCoords 1)} (hK : IsConvexBody K) (P : VectorPolynomial 1 E)
    {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u d : ℝ} (hu : 0<u) (hd : 1<d) :
    (normalizedVolume K).real {z | u*(chebT k).eval d < vpSize P z} ≤
       max (1-(1+d)/2*((normalizedVolume K).real {z | vpSize P z≤u})) 0 := by
  obtain ⟨a,b,hab,hKAB⟩ := coordOne_convex_body_interval hK
  let Low : Set (RealCoords 1) := {z | vpSize P z≤u}
  let High : Set (RealCoords 1) := {z | u*(chebT k).eval d<vpSize P z}
  let F := coordOne ⁻¹' Low∩Icc a b
  let T := (1+d)/2
  have hT : 1<T := by dsimp [T]; linarith
  have hl : IsClosed Low := isClosed_le (vpEval_continuous P).norm continuous_const
  have hh : IsOpen High := isOpen_lt continuous_const (vpEval_continuous P).norm
  have hF : IsCompact F := by
    rw [show F=Icc a b∩coordOne ⁻¹' Low from inter_comm _ _]
    exact isCompact_Icc.inter_right (hl.preimage coordOne_continuous)
  have hD : coordOne ⁻¹' High ∩ Icc a b ⊆ Icc a b ∩ (realDilation F T)ᶜ := by
    intro z hz
    refine ⟨hz.2,?_⟩
    rintro ⟨l,r,hlr,hzlr,hfrac⟩
    have hh' : 0≤T := by linarith
    have hsub : F∩Icc l r ⊆ Icc l r∩(vpLine (coordOne 0) (coordOne 1) ⁻¹' Low) := by
      intro y hy
      refine ⟨hy.2,?_⟩
      change vpLine (coordOne 0) (coordOne 1) y∈Low
      have he : vpLine (coordOne 0) (coordOne 1) y=coordOne y := by
        funext i; simp [vpLine,coordOne]
      rw [he]
      exact hy.1.1
    have hmeasure := measureReal_mono (μ:=volume) hsub ((isCompact_Icc.inter_right
      (hl.preimage (continuous_pi (fun i=>by simp [vpLine]; fun_prop))))).measure_ne_top
    have hD' : coordOne z∈actualDilation Low d := by
      refine ⟨coordOne 0,coordOne 1,l,r,z,?_,hlr,hzlr,?_,?_⟩
      · intro h
        have h' := congrFun h (0:Fin 1)
        norm_num [coordOne] at h'
      · funext i
        simp [vpLine,coordOne]
      · exact hfrac.trans_le (mul_le_mul_of_nonneg_left hmeasure hh')
    exact not_le_of_gt (show u*(chebT k).eval d < vpSize P (coordOne z) from hz.1)
      (show vpSize P (coordOne z) ≤ u*(chebT k).eval d from actualDilation_subset hk hP hu.le hd hD')
  have hbound := (measureReal_mono (μ:=volume) hD
    (isCompact_Icc.inter_right (actual_realDilation_open hF (by linarith)).isClosed_compl).measure_ne_top).trans
    (actual_uniform_volume_dilation hF inter_subset_right hab.le hT)
  change (normalizedVolume K).real High≤max (1-T*(normalizedVolume K).real Low) 0
  rw [coordOne_normalized_volume hK hh.measurableSet,coordOne_normalized_volume hK hl.measurableSet,hKAB]
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab.le)]
  have hbpos : 0<b-a := sub_pos.mpr hab
  have hh'' := div_le_div_of_nonneg_right hbound hbpos.le
  refine hh''.trans_eq ?_
  change max (b-a-T*volume.real F) 0/(b-a)=max (1-T*(volume.real F/(b-a))) 0
  rw [←max_div_div_right (show 0≤b-a from hbpos.le),zero_div]
  congr 1
  field_simp
  <;> ring

/-- The exact old geometric bridge at n=1, now an unconditional theorem. -/
theorem actual_body_one_simplex_bridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (RealCoords 1)} (hK : IsConvexBody K) (P : VectorPolynomial 1 E)
    {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, (normalizedVolume K).real {x | vpSize P x≤u}=(simplexLaw 1).real (Iic t) →
      ∀ d≥1, normalizedVolume K {x | u*(chebT k).eval d<vpSize P x}≤
        simplexLaw 1 (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  let μ := normalizedVolume K
  letI : IsProbabilityMeasure μ := normalizedVolume_probability hK
  letI : IsProbabilityMeasure (simplexLaw 1) := simplexLaw_probability (by norm_num)
  let F : Set (RealCoords 1) := {x | vpSize P x≤u}
  have hclosed : IsClosed F := isClosed_le (vpEval_continuous P).norm continuous_const
  have hcompl : μ.real Fᶜ=(simplexLaw 1).real (Ioi t) := by
    have H := measureReal_add_measureReal_compl (μ:=μ) hclosed.measurableSet
    have H' := measureReal_add_measureReal_compl (μ:=simplexLaw 1) (s:=Iic t) measurableSet_Iic
    rw [compl_Iic,measureReal_univ_eq_one] at H'
    rw [measureReal_univ_eq_one,show μ.real F=(simplexLaw 1).real (Iic t) from hmass] at H
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top (simplexLaw 1) _)).1
  change μ.real {x | u*(chebT k).eval d<vpSize P x}≤(simplexLaw 1).real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · have heq : {x | u*(chebT k).eval 1<vpSize P x}=Fᶜ := by
      ext x
      simp [F,chebT_eval_one,not_le]
    rw [heq,hcompl,show (1+1)*t/2=t by ring]
  · have htail := actual_body_one_tail hK P hk hP hu hd
    have hlow : μ.real F=1-max 0 (1-t) := by
      have H := measureReal_add_measureReal_compl (μ:=μ) hclosed.measurableSet
      rw [measureReal_univ_eq_one,hcompl,simplexLaw_survival (by norm_num),
        simplexSurv_eq ht.le] at H
      norm_num at H
      linarith
    have ht' : 0≤(1+d)*t/2 := by positivity
    refine htail.trans_eq ?_
    change max (1-(1+d)/2*μ.real F) 0 = _
    rw [hlow,simplexLaw_survival (by norm_num),simplexSurv_eq ht']
    norm_num
    by_cases h : t≤1
    · rw [max_eq_right (sub_nonneg.mpr h),show 1-(1-t)=t by ring,max_comm]
      congr 1
      ring
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),sub_zero,mul_one,
        max_eq_right (by linarith)]
      symm
      apply max_eq_left
      have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0≤(1+d)/2 by positivity)
      nlinarith

universe v

/-- Complete manuscript R193 estimate in dimension one for the true
uniform-convex-body class, all exponents, degrees and actual real Banach
targets. This must not be confused with the still-conditional all-n result. -/
theorem actual_polynomial_body_one_upper {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set (RealCoords 1)} (hK : IsConvexBody K)
    (P : VectorPolynomial 1 E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) (normalizedVolume K))
    (hN : 0<momentNorm (normalizedVolume K) (vpSize P) r) :
    (normalizedVolume K).real {x | vpSize P x≤u} ≤
      C_kr k r (simplexMoment 1 ((k:ℝ)*r)) *
      (u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(k:ℝ)) := by
  letI := normalizedVolume_probability hK
  have hZ0 : ∀ x, 0≤vpSize P x := fun _ => norm_nonneg _
  have hf := actual_body_one_simplex_bridge hK P hk hP hu
  by_cases h1 : k=1
  · subst k
    simpa [C_kr_one] using actual_affine_simplex (normalizedVolume K) (vpSize_measurable P)
      hZ0 (n:=1) (by norm_num) hr hu hPi hN hf
  · have h2 : 2≤k := by omega
    rw [C_kr_of_ge_two h2]
    exact actual_higherDegree_simplex (normalizedVolume K) (vpSize_measurable P)
      hZ0 (n:=1) (by norm_num) h2 hr hu hPi hN hf

/-- Scalar sharpness for all actual one-dimensional uniform convex bodies,
unconditional (both directions). -/
theorem actual_body_one_isLeast {k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformBodyScalarBound 1 k r C}
      (C_kr k r (simplexMoment 1 ((k:ℝ)*r))) := by
  constructor
  · intro K hK P hP u hu hPi hN
    exact actual_polynomial_body_one_upper hK P hk hP hr hu hPi hN
  · intro C hC
    exact actual_fixed_dimension_least_constant (by norm_num) hk hr hC

end
end R193.Actual
