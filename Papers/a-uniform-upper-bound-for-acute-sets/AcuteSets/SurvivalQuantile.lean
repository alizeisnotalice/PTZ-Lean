import AcuteSets.AbsQuantile

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

def upperOpenCap (C : Set (Point (n+1))) (a : Point (n+1)) (t : ℝ) := C∩{x | t<⟪a,x⟫_ℝ}

def absSurvival (C : Set (Point (n+1))) (a : Point (n+1)) (t : ℝ) := 1-cdf (absDirectionLaw C a 0) t

theorem upperOpenCap_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (a : Point (n+1)) (t : ℝ) :
    MeasurableSet (upperOpenCap C a t) := hC.inter (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable)

theorem upperOpenCap_finite {C : Set (Point (n+1))} (hC : IsCompact C) (a : Point (n+1)) (t : ℝ) :
    volume (upperOpenCap C a t)≠∞ := measure_ne_top_of_subset inter_subset_left hC.measure_ne_top

/-- The actual two-sided survival probability is twice the volume of
one genuine cap, normalized by body volume. -/
theorem absSurvival_cap {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (hsym : -C=C) (a : Point (n+1)) {t : ℝ} (ht : 0≤t) :
    absSurvival C a t=2*(volume.real C)⁻¹*volume.real (upperOpenCap C a t) := by
  let A := C∩{x | |⟪a,x⟫_ℝ|≤t}
  let P := upperOpenCap C a t
  let G := upperOpenCap C (-a) t
  have hA : IsCompact A := hC.inter_right (isClosed_le (continuous_const.inner continuous_id).abs continuous_const)
  have hP := upperOpenCap_measurable hC.measurableSet a t
  have hG := upperOpenCap_measurable hC.measurableSet (-a) t
  have hPn := upperOpenCap_finite hC a t
  have hGn := upperOpenCap_finite hC (-a) t
  have he : -P=G := by
    ext x;constructor
    · intro hx
      have hh : -x∈P := by simpa using hx
      have hc : x∈C := by rw [←hsym]; simpa using hh.1
      have hh' : t<⟪a,-x⟫_ℝ := hh.2
      rw [inner_neg_right] at hh'
      exact ⟨hc,by change t<⟪-a,x⟫_ℝ; rwa [inner_neg_left]⟩
    · intro hx
      have hh : -x∈C := by rw [←hsym]; simpa using hx.1
      have hl : t<⟪-a,x⟫_ℝ := hx.2
      have hP' : -x∈P := ⟨hh,by change t<⟪a,-x⟫_ℝ; rw [inner_neg_right,←inner_neg_left]; exact hl⟩
      simpa using hP'
  have hPG : Disjoint P G := by
    apply Set.disjoint_left.mpr
    intro x hp hg
    have h1 : t<⟪a,x⟫_ℝ := hp.2
    have h2 : t<⟪-a,x⟫_ℝ := hg.2
    rw [inner_neg_left] at h2
    linarith
  have hAPG : Disjoint A (P∪G) := by
    apply Set.disjoint_left.mpr
    rintro x hx (hp|hg)
    · have hx' : |⟪a,x⟫_ℝ|≤t := hx.2
      have hp' : t<⟪a,x⟫_ℝ := hp.2
      exact (not_lt_of_ge ((abs_le.mp hx').2)) hp'
    · have hh : t<⟪-a,x⟫_ℝ := hg.2
      rw [inner_neg_left] at hh
      have hx' : |⟪a,x⟫_ℝ|≤t := hx.2
      linarith [(abs_le.mp hx').1]
  have hunion : A∪(P∪G)=C := by
    ext x;constructor
    · rintro (hx|hx)
      · exact hx.1
      · exact hx.elim And.left And.left
    · intro hx
      rcases le_or_gt |⟪a,x⟫_ℝ| t with h|h
      · exact Or.inl ⟨hx,h⟩
      · rcases le_or_gt 0 ⟪a,x⟫_ℝ with hn|hn
        · exact Or.inr (Or.inl ⟨hx,by change t<⟪a,x⟫_ℝ; rwa [abs_of_nonneg hn] at h⟩)
        · exact Or.inr (Or.inr ⟨hx,by change t<⟪-a,x⟫_ℝ; rw [inner_neg_left]; rwa [abs_of_neg hn] at h⟩)
  have hvol : volume.real C=volume.real A+2*volume.real P := by
    rw [←hunion,measureReal_union hAPG (hP.union hG) hA.measure_ne_top (measure_union_ne_top hPn hGn),
      measureReal_union hPG hG hPn hGn,←he,measureReal_def (s:=-P),volume_reflect,←measureReal_def]
    ring
  rw [absSurvival,absDirectionCDF_eq hC hpos]
  simp only [sub_zero]
  change 1-(volume.real C)⁻¹*volume.real A=2*(volume.real C)⁻¹*volume.real P
  have hh := congrArg (fun x : ℝ => (volume.real C)⁻¹*x) hvol
  change (volume.real C)⁻¹*volume.real C=(volume.real C)⁻¹*(volume.real A+2*volume.real P) at hh
  rw [inv_mul_cancel₀ hpos.ne'] at hh
  linarith

/-- Actual Brunn–Minkowski interpolation of open caps. -/
theorem cap_zero_interpolation {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (a : Point (n+1)) (t : ℝ) {lam : ℝ} (hlam0 : 0<lam) (hlam1 : lam<1) :
    (volume.real (upperOpenCap C a 0))^(1-lam)*(volume.real (upperOpenCap C a t))^lam≤
      volume.real (upperOpenCap C a (lam*t)) := by
  have hsub : (1-lam) • upperOpenCap C a 0+lam • upperOpenCap C a t⊆upperOpenCap C a (lam*t) := by
    rintro x ⟨u,⟨p,hp,rfl⟩,v,⟨q,hq,rfl⟩,rfl⟩
    refine ⟨hconv hp.1 hq.1 (sub_nonneg.mpr hlam1.le) hlam0.le (by ring),?_⟩
    change lam*t<⟪a,(1-lam) • p+lam • q⟫_ℝ
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hp' : 0<⟪a,p⟫_ℝ := hp.2
    have hq' : t<⟪a,q⟫_ℝ := hq.2
    linarith [mul_pos (sub_pos.mpr hlam1) hp',mul_lt_mul_of_pos_left hq' hlam0]
  have hh := BM_mul_euclidean (upperOpenCap_measurable hC.measurableSet a 0)
    (upperOpenCap_measurable hC.measurableSet a t) (upperOpenCap_measurable hC.measurableSet a (lam*t))
    (sub_pos.mpr hlam1) hlam0 (by ring) hsub
  have h := ENNReal.toReal_mono (upperOpenCap_finite hC a (lam*t)) hh
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow,←measureReal_def,←measureReal_def,←measureReal_def] at h
  exact h

/-- The precise survival inequality against its value at zero, derived
from cap BM and actual central symmetry. -/
theorem absSurvival_from_zero {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hpos : 0<volume.real C) (hsym : -C=C) {a : Point (n+1)} (ha : ‖a‖=1)
    {t : ℝ} (ht : 0≤t) {lam : ℝ} (hlam0 : 0<lam) (hlam1 : lam<1) :
    (absSurvival C a t)^lam≤absSurvival C a (lam*t) := by
  let k := 2*(volume.real C)⁻¹
  have hk : 0<k := mul_pos (by norm_num) (inv_pos.mpr hpos)
  have h0 := absSurvival_cap hC hpos hsym a (t:=0) le_rfl
  rw [absSurvival,absDirectionCDF_zero hC hpos ha,sub_zero] at h0
  rw [absSurvival_cap hC hpos hsym a ht,absSurvival_cap hC hpos hsym a (mul_nonneg hlam0.le ht)]
  change (k*volume.real (upperOpenCap C a t))^lam≤k*volume.real (upperOpenCap C a (lam*t))
  have hh := mul_le_mul_of_nonneg_left (cap_zero_interpolation hC hconv a t hlam0 hlam1) hk.le
  have he : k*((volume.real (upperOpenCap C a 0))^(1-lam)*(volume.real (upperOpenCap C a t))^lam)=
      (k*volume.real (upperOpenCap C a 0))^(1-lam)*(k*volume.real (upperOpenCap C a t))^lam := by
    rw [Real.mul_rpow hk.le measureReal_nonneg,Real.mul_rpow hk.le measureReal_nonneg]
    symm
    calc
      _ = (k^(1-lam)*k^lam)*((volume.real (upperOpenCap C a 0))^(1-lam)*(volume.real (upperOpenCap C a t))^lam) := by ring
      _ = _ := by rw [←Real.rpow_add_of_nonneg hk.le (sub_nonneg.mpr hlam1.le) hlam0.le,show (1:ℝ)-lam+lam=1 by ring,Real.rpow_one]
  rw [he] at hh
  change 1=k*volume.real (upperOpenCap C a 0) at h0
  rw [←h0,Real.one_rpow,one_mul] at hh
  exact hh

/-- The ratio of the actual absolute-height quantile to the variance-one
Laplace quantile is decreasing. Full positive probability levels and
all flat segments of the CDF are retained. -/
theorem abs_quantile_ratio_antitone {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hpos : 0<volume.real C) (hsym : -C=C) {a : Point (n+1)} (ha : ‖a‖=1)
    {Q : ℝ→ℝ} (hQ : Monotone Q) (hQpos : ∀ u∈Ioo (0:ℝ) 1,0<Q u)
    (hlevel : ∀ u∈Ioo (0:ℝ) 1,cdf (absDirectionLaw C a 0) (Q u)=u) :
    AntitoneOn (fun u=>Q u^2/laplaceQuantileSq u) (Ioo 0 1) := by
  intro u hu w hw huw
  rcases eq_or_lt_of_le huw with he|he
  · rw [he]
  have hQu := hQpos u hu
  have hQw := hQpos w hw
  have hQlt : Q u<Q w := by
    rcases eq_or_lt_of_le (hQ he.le) with heq|hh
    · have h1 := hlevel u hu
      rw [heq,hlevel w hw] at h1
      linarith
    · exact hh
  let lam := Q u/Q w
  have hlam0 : 0<lam := div_pos hQu hQw
  have hlam1 : lam<1 := (div_lt_one hQw).mpr hQlt
  have hlameq : lam*Q w=Q u := by dsimp [lam]; field_simp [hQw.ne']
  have hsurv := absSurvival_from_zero hC hconv hpos hsym ha hQw.le hlam0 hlam1
  rw [hlameq,absSurvival,absSurvival,hlevel u hu,hlevel w hw] at hsurv
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) lam) hsurv
  rw [Real.log_rpow (sub_pos.mpr hw.2)] at hlog
  let Lu := -Real.log (1-u)
  let Lw := -Real.log (1-w)
  have hLu : 0<Lu := neg_pos.mpr (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1]))
  have hLw : 0<Lw := neg_pos.mpr (Real.log_neg (sub_pos.mpr hw.2) (by linarith [hw.1]))
  have hll : Lu≤lam*Lw := by dsimp [Lu,Lw]; linarith
  have hh := mul_le_mul_of_nonneg_right hll hQw.le
  rw [mul_assoc,show Lw*Q w=Q w*Lw by ring,←mul_assoc,hlameq] at hh
  have hr : Q w/Lw≤Q u/Lu := (div_le_div_iff₀ hLw hLu).mpr (by simpa [mul_comm] using hh)
  have hs := (sq_le_sq₀ (div_nonneg hQw.le hLw.le) (div_nonneg hQu.le hLu.le)).mpr hr
  have hfactor (z : ℝ) : Q z^2/laplaceQuantileSq z=2*(Q z/(-Real.log (1-z)))^2 := by
    unfold laplaceQuantileSq
    rw [div_pow,neg_sq]
    ring
  change Q w^2/laplaceQuantileSq w≤Q u^2/laplaceQuantileSq u
  rw [hfactor u,hfactor w]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end AcuteSets
