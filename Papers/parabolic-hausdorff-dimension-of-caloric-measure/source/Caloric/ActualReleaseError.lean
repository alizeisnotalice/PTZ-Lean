import Caloric.ActualReleaseFlux

/-! Actual displacement error for the source's two-point comparison.
The total mass of the physically realized two-endpoint attempt is one.
The missing exterior mass equals the small interval capture probability;
therefore the total interior restoration is exactly that missing mass.
No independent assumption about how restoration splits between labels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

lemma exteriorReleaseFlux_measurable (h d:ℝ) : Measurable (fun r=>exteriorReleaseFlux h r d) := by
  let F (p:ℝ×ℝ) := ENNReal.ofReal (releaseGaussian h (p.2+d))*ENNReal.ofReal (rayDensity p.2 p.1)
  have hF : Measurable F := by
    unfold F
    exact (ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)).mul
      (joint_rayDensity_measurable.comp (measurable_snd.prodMk measurable_fst))
  unfold exteriorReleaseFlux
  exact hF.lintegral_prod_right'

lemma exteriorReleaseFlux_zero_nonpos (h d:ℝ) {r:ℝ} (hr:r≤0) : exteriorReleaseFlux h r d=0 := by
  unfold exteriorReleaseFlux
  simp [rayDensity,not_lt.2 hr]

lemma exteriorReleaseFlux_displaced_le {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) (t:ℝ) :
    exteriorReleaseFlux (h:ℝ) t d≤exteriorReleaseFlux (h:ℝ) t 0 := by
  by_cases ht:0<t
  · rw [exteriorReleaseFlux_adjacent hh ht]
    exact exteriorReleaseFlux_bound hh ht hd
  · simp [exteriorReleaseFlux_zero_nonpos _ _ (le_of_not_gt ht)]

lemma rayDensity_lintegral_one {u:ℝ} (hu:0<u) :
    (∫⁻ t,ENNReal.ofReal (rayDensity u t))=1 := by
  have h := actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) hu
  rw [actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) hu,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h

lemma exteriorReleaseFlux_mass (h d:ℝ) :
    (∫⁻ r,exteriorReleaseFlux h r d)=∫⁻ z in Ioi d,ENNReal.ofReal (releaseGaussian h z) := by
  let F (p:ℝ×ℝ) := ENNReal.ofReal (releaseGaussian h (p.2+d))*ENNReal.ofReal (rayDensity p.2 p.1)
  have hF : Measurable F := by
    unfold F
    exact (ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)).mul
      (joint_rayDensity_measurable.comp (measurable_snd.prodMk measurable_fst))
  unfold exteriorReleaseFlux
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hG : (∫⁻ u in Ioi 0,∫⁻r,ENNReal.ofReal (releaseGaussian h (u+d))*ENNReal.ofReal (rayDensity u r))=
      (∫⁻ u in Ioi 0,ENNReal.ofReal (releaseGaussian h (u+d))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hM : Measurable (fun r=>ENNReal.ofReal (rayDensity u r)) := ENNReal.measurable_ofReal.comp (rayDensity_measurable _)
    rw [lintegral_const_mul _ hM,rayDensity_lintegral_one hu,mul_one]
  rw [hG]
  have hP := measurePreserving_add_left (volume:Measure ℝ) d
  have hpre : (fun u:ℝ=>d+u) ⁻¹' Ioi d=Ioi 0 := by ext u;simp
  have hM:Measurable (fun z:ℝ=>ENNReal.ofReal (releaseGaussian h z)) := by unfold releaseGaussian;fun_prop
  simp_rw [add_comm _ d]
  rw [←hpre,←lintegral_map hM hP.measurable,←Measure.restrict_map hP.measurable measurableSet_Ioi,hP.map_eq]

lemma exteriorReleaseFlux_adjacent_mass {h:ℝ≥0} (hh:0<h) :
    (∫⁻ r,exteriorReleaseFlux (h:ℝ) r 0)=1/2 := by
  rw [exteriorReleaseFlux_mass]
  have hG : (∫⁻z in Ioi 0,ENNReal.ofReal (releaseGaussian (h:ℝ) z))=
      gaussianReal 0 (2*h) (Ioi 0) := by
    simp_rw [releaseGaussian_actual_pdf hh,←gaussianPDF_def,←gaussianReal_apply 0 (v:=2*h) (by positivity)]
  rw [hG,actual_centeredGaussian_positive_half (by positivity)]

lemma exteriorReleaseFlux_displacement_mass {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) :
    (∫⁻ r,exteriorReleaseFlux (h:ℝ) r 0-exteriorReleaseFlux (h:ℝ) r d)=
      ∫⁻z in Ioc 0 d,ENNReal.ofReal (releaseGaussian (h:ℝ) z) := by
  have hFin : (∫⁻ r,exteriorReleaseFlux (h:ℝ) r d)≠⊤ := by
    apply ne_top_of_le_ne_top (by norm_num : (1/2:ℝ≥0∞)≠⊤)
    rw [←exteriorReleaseFlux_adjacent_mass hh]
    exact lintegral_mono (exteriorReleaseFlux_displaced_le hh hd)
  rw [lintegral_sub (exteriorReleaseFlux_measurable _ _) hFin
    (ae_of_all _ (exteriorReleaseFlux_displaced_le hh hd)),exteriorReleaseFlux_mass,exteriorReleaseFlux_mass]
  have hS : Ioi (0:ℝ)=Ioc 0 d∪Ioi d := by
    ext u;simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro hu
      by_cases hx:u≤d
      · exact Or.inl ⟨hu,hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    · rintro (h|h)
      · exact h.1
      · linarith
  have hdis:Disjoint (Ioc (0:ℝ) d) (Ioi d) := Set.disjoint_left.2 (fun u hu hu'=>not_lt_of_ge hu.2 hu')
  rw [hS,lintegral_union measurableSet_Ioi hdis]
  rw [ENNReal.add_sub_cancel_right]
  · exact ne_top_of_le_ne_top (by norm_num : (1/2:ℝ≥0∞)≠⊤) (by
      rw [←exteriorReleaseFlux_mass,←exteriorReleaseFlux_adjacent_mass hh]
      exact lintegral_mono (exteriorReleaseFlux_displaced_le hh hd))

lemma releaseGaussian_uniform_bound {h:ℝ≥0} (hh:0<h) (z:ℝ) :
    releaseGaussian (h:ℝ) z≤(√(4*π*(h:ℝ)))⁻¹ := by
  unfold releaseGaussian
  apply mul_le_of_le_one_right (by positivity)
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg z)) (by positivity)

lemma actual_displaced_exterior_error {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) :
    (∫⁻ r,exteriorReleaseFlux (h:ℝ) r 0-exteriorReleaseFlux (h:ℝ) r d)≤
      ENNReal.ofReal (d/√(4*π*(h:ℝ))) := by
  rw [exteriorReleaseFlux_displacement_mass hh hd]
  calc
    _≤∫⁻ z in Ioc (0:ℝ) d,ENNReal.ofReal ((√(4*π*(h:ℝ)))⁻¹) :=
      lintegral_mono fun z=>ENNReal.ofReal_le_ofReal (releaseGaussian_uniform_bound hh z)
    _=_ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1;rw [mul_comm,div_eq_mul_inv]

lemma actual_pocketFlux_measurable (a b x:ℝ) (h:ℝ≥0) :
    Measurable (pocketReleaseLeftFlux a b x h) ∧ Measurable (pocketReleaseRightFlux a b x h) := by
  have hM:Measurable (releasePDF x h) := by unfold releasePDF releaseGaussian;fun_prop
  constructor
  · unfold pocketReleaseLeftFlux
    exact ((hM.comp measurable_snd).mul ((pocketLeftSafe_measurable a b).comp
      ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst))).lintegral_prod_right'
  · unfold pocketReleaseRightFlux
    exact ((hM.comp measurable_snd).mul ((pocketRightSafe_measurable a b).comp
      ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst))).lintegral_prod_right'

def pairOutputError (f g:ℝ≥0∞) := (f-g)+(g-f)

lemma pairOutputError_bound {g e u v:ℝ≥0∞} (he:e≤g) :
    pairOutputError (g+u) g+pairOutputError (e+v) g≤u+v+(g-e) := by
  unfold pairOutputError
  have h1 : (g+u)-g≤u := tsub_le_iff_right.mpr (by simp [add_comm])
  have h2 : g-(g+u)=0 := tsub_eq_zero_of_le le_self_add
  have h3 : (e+v)-g≤v := tsub_le_iff_right.mpr (by simpa only [add_comm] using add_le_add_right he v)
  -- The signed crossing label discrepancy is at most `v+(g-e)`;
  -- to avoid counting restoration twice, split by the actual sign.
  have hCross : ((e+v)-g)+(g-(e+v))≤v+(g-e) := by
    rcases le_total (e+v) g with h|h
    · rw [tsub_eq_zero_of_le h,zero_add]
      exact (tsub_le_tsub_left le_self_add _).trans (by exact le_add_self)
    · rw [tsub_eq_zero_of_le h,add_zero]
      exact h3.trans le_self_add
  rw [h2,add_zero]
  exact (add_le_add h1 hCross).trans_eq (by ac_rfl)

/-- Actual summed absolute discrepancy for a single physical release
at one endpoint: no double counting of the pocket restoration. -/
theorem actual_release_pair_comparison_error {a b:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    (∫⁻ r,pairOutputError (releaseRightDensityLeb a b b h r) (exteriorReleaseFlux (h:ℝ) r 0)+
      pairOutputError (releaseLeftDensityLeb a b b h r) (exteriorReleaseFlux (h:ℝ) r 0))≤
      2*ENNReal.ofReal ((b-a)/√(4*π*(h:ℝ))) := by
  let g := fun r=>exteriorReleaseFlux (h:ℝ) r 0
  let e := fun r=>exteriorReleaseFlux (h:ℝ) r (b-a)
  let u := pocketReleaseRightFlux a b b h
  let v := pocketReleaseLeftFlux a b b h
  have hG := exteriorReleaseFlux_measurable (h:ℝ) 0
  have hE := exteriorReleaseFlux_measurable (h:ℝ) (b-a)
  obtain ⟨hV,hU⟩:=actual_pocketFlux_measurable a b b h
  have hle : ∀ r,e r≤g r := exteriorReleaseFlux_displaced_le hh (sub_nonneg.2 hab.le)
  have hSplitL (r:ℝ) : releaseLeftDensityLeb a b b h r=e r+v r := releaseLeftFlux_split hab _ _ _
  have hSplitR (r:ℝ) : releaseRightDensityLeb a b b h r=g r+u r := by
    rw [releaseRightFlux_split hab,sub_self]
  have hMass : (∫⁻r,g r+u r)+(∫⁻r,e r+v r)=1 := by
    have h := actual_release_density_mass_one (x:=b) hab hh
    simp_rw [←releaseRightDensityLeb_exact a b b _ hh,←releaseLeftDensityLeb_exact a b b _ hh,hSplitL,hSplitR] at h
    rw [add_comm]
    exact h
  have hg : (∫⁻r,g r)=1/2 := exteriorReleaseFlux_adjacent_mass hh
  have hefin : (∫⁻r,e r)≠⊤ := ne_top_of_le_ne_top (by rw [hg];norm_num) (lintegral_mono hle)
  have hDef : (∫⁻r,g r-e r)=1/2-(∫⁻r,e r) := by
    rw [lintegral_sub hE hefin (ae_of_all _ hle),hg]
  have hRest : (∫⁻r,u r)+(∫⁻r,v r)=(∫⁻r,g r-e r) := by
    let U := ∫⁻r,u r
    let V := ∫⁻r,v r
    let E := ∫⁻r,e r
    have hgM : Measurable g := hG
    have heM : Measurable e := hE
    rw [lintegral_add_left hgM,lintegral_add_left heM,hg] at hMass
    change (1/2:ℝ≥0∞)+U+(E+V)=1 at hMass
    rw [hDef]
    change U+V=1/2-E
    apply ENNReal.eq_sub_of_add_eq hefin
    have hHalf : (1/2:ℝ≥0∞)+1/2=1 := by
      rw [←two_mul,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hC : (1/2:ℝ≥0∞)+(U+V+E)=1/2+1/2 := by
      calc
        _=(1/2:ℝ≥0∞)+U+(E+V) := by ac_rfl
        _=1 := hMass
        _=_ := hHalf.symm
    exact (ENNReal.add_le_add_iff_left (by norm_num : (1/2:ℝ≥0∞)≠⊤)).mp hC.le |>.antisymm
      ((ENNReal.add_le_add_iff_left (by norm_num : (1/2:ℝ≥0∞)≠⊤)).mp hC.ge)
  simp_rw [hSplitR,hSplitL]
  calc
    _≤∫⁻r,u r+v r+(g r-e r) := lintegral_mono (fun r=>pairOutputError_bound (hle r))
    _=(∫⁻r,u r)+(∫⁻r,v r)+(∫⁻r,g r-e r) := by
      have hUV : Measurable (fun r=>u r+v r) := hU.add hV
      rw [lintegral_add_left hUV,lintegral_add_left (show Measurable u from hU)]
    _=2*(∫⁻r,g r-e r) := by rw [hRest,two_mul]
    _≤_ := mul_le_mul_right (actual_displaced_exterior_error hh (sub_nonneg.2 hab.le)) _

end Caloric.Actual
