import R245.ActualRotaTail
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def layerWeight (p a:ℝ) : ℝ≥0∞ := ENNReal.ofReal (p*a^(p-1))

lemma layerWeight_measurable (p:ℝ) : Measurable (layerWeight p) := by unfold layerWeight; fun_prop

lemma layer_hit_formula {X:Type*} [MeasurableSpace X] (μ:Measure X) [SFinite μ] {h:X→ℝ≥0∞}
    (hm:Measurable h) (hf:∀ x,h x≠⊤) {p:ℝ} (hp:0<p):
    (∫⁻ x,h x^p ∂μ)=∫⁻ a in Ioi (0:ℝ),layerWeight p a*
        (∫⁻ x,if ENNReal.ofReal a<h x then (1:ℝ≥0∞) else 0 ∂μ) := by
  have hc (x:X):ENNReal.ofReal (h x).toReal=h x := ENNReal.ofReal_toReal (hf x)
  have he (x:X):ENNReal.ofReal ((h x).toReal^p)=h x^p:=by
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le] <;> rw [hc]
  simp_rw [←he]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) hm.ennreal_toReal.aemeasurable hp]
  have hmem : ∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)),0<a := ae_restrict_mem measurableSet_Ioi
  have haux (a:ℝ):MeasurableSet {x:X|a<(h x).toReal}:=measurableSet_lt measurable_const hm.ennreal_toReal
  have hma : Measurable (fun a:ℝ=>μ {x:X|a<(h x).toReal}) := by
    have hm' := measurableSet_lt (measurable_fst:Measurable (Prod.fst:ℝ×X→ℝ))
      (hm.ennreal_toReal.comp measurable_snd)
    exact measurable_measure_prodMk_left hm'
  have hma' : Measurable (fun a:ℝ=>μ {x:X|a<(h x).toReal}*ENNReal.ofReal (a^(p-1))) :=
    hma.mul ((measurable_id.pow_const (p-1)).ennreal_ofReal)
  rw [←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (ENNReal.ofReal p) hma']
  apply lintegral_congr_ae
  filter_upwards [hmem] with a ha
  have hset : {x:X|a<(h x).toReal}={x:X|ENNReal.ofReal a<h x}:=by
    ext x; simp only [mem_setOf_eq]
    rw [←ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le,hc x]
  have hint : (∫⁻ x,if ENNReal.ofReal a<h x then (1:ℝ≥0∞) else 0 ∂μ)=μ {x:X|a<(h x).toReal} := by
    rw [hset]
    rw [←lintegral_indicator_one (measurableSet_lt (measurable_const (a:=ENNReal.ofReal a)) hm)]
    apply lintegral_congr
    intro x; simp [Set.indicator]
  rw [hint,layerWeight,ENNReal.ofReal_mul hp.le]; ring

lemma rotaValue_finite {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (B:ℝ≥0∞)
    (hB:B≠⊤) (hgB:∀ x,g x≤B) (j:ℕ) (x:HeatSpace d):
    rotaValue δ g j x≠⊤ := by
  have ht:0≤(j:ℝ)*δ:=by positivity
  have hc : heatPos ((j:ℝ)*δ) (fun _=>B) x=B:=by
    have he : (fun _:HeatSpace d=>B)=(fun _=>B*1):=by simp
    rw [he,heatPos_const_mul _ B measurable_const,heatPos_one _ ht x,mul_one]
  have h := heatPos_mono ((j:ℝ)*δ) hgB x
  rw [hc] at h
  exact ne_top_of_le_ne_top hB h

def rotaMoment {d:ℕ} (p δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (x:HeatSpace d) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0:ℝ), layerWeight p a*rotaTail δ g j n a x

lemma rotaMoment_measurable {d:ℕ} (p δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    Measurable (rotaMoment p δ g j n) := by
  exact ((layerWeight_measurable p).comp measurable_snd |>.mul
     ((rotaTail_joint_measurable δ hg j n).comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'

lemma heatPos_hit_formula {d:ℕ} (s:ℝ) (hs:0≤s) {h:HeatSpace d→ℝ≥0∞} (hm:Measurable h)
    (hf:∀ x,h x≠⊤) {p:ℝ} (hp:0<p) (x:HeatSpace d):
    heatPos s (fun y=>h y^p) x=∫⁻ a in Ioi (0:ℝ),layerWeight p a*
      heatPos s (fun y=>if ENNReal.ofReal a<h y then (1:ℝ≥0∞) else 0) x := by
  let μ : Measure (HeatSpace d) := if s=0 then Measure.dirac x else heatProbability s x
  have hP {v:HeatSpace d→ℝ≥0∞} (hv:Measurable v) :
      heatPos s v x=∫⁻ y,v y ∂μ := by
    by_cases hz:s=0
    · simp [μ,hz,heatPos_zero,lintegral_dirac]
    · simp only [μ,if_neg hz]
      exact heatPos_prob_integral s (lt_of_le_of_ne hs (Ne.symm hz)) hv x
  letI : SFinite μ := by
    by_cases hz:s=0
    · simp only [μ,if_pos hz]; infer_instance
    · haveI := heatProbability_isProbability s x (lt_of_le_of_ne hs (Ne.symm hz))
      simp only [μ,if_neg hz]; infer_instance
  rw [hP (hm.pow_const _),layer_hit_formula μ hm hf hp]
  apply lintegral_congr
  intro a
  rw [hP (measurable_const.ite (measurableSet_lt measurable_const hm) measurable_const)]

lemma rotaMoment_dominates {d:ℕ} (p δ:ℝ) (hp:1<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (n i:ℕ) (hi:i≤n) (x:HeatSpace d) :
    heatPos (2*(i:ℝ)*δ) g x ^ p≤rotaMoment p δ g 0 n x := by
  have ht:0≤(i:ℝ)*δ:=by positivity
  have hm:Measurable (rotaValue δ g i):=heatPos_measurable _ hg
  have he:heatPos ((i:ℝ)*δ) (rotaValue δ g i) x=heatPos (2*(i:ℝ)*δ) g x:=by
    unfold rotaValue
    rw [heatPos_semigroup _ _ ht ht hg x]
    congr 2; ring
  rw [←he]
  apply (heatPos_jensen _ p ht hp hm x).trans
  rw [heatPos_hit_formula _ ht hm (rotaValue_finite δ hδ g B hB hgB i) (by linarith) x]
  apply lintegral_mono
  intro a
  apply mul_le_mul_left'
  simpa [rotaHit] using rotaTail_later_hit δ hδ hg 0 n i hi a x

lemma rotaMoment_swap {d:ℕ} (p δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    (∫⁻ x,rotaMoment p δ g j n x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaTail δ g j n a x) := by
  unfold rotaMoment
  rw [lintegral_lintegral_swap
    (((layerWeight_measurable p).comp measurable_snd).mul
      ((rotaTail_joint_measurable δ hg j n).comp (measurable_snd.prodMk measurable_fst))).aemeasurable]
  apply lintegral_congr
  intro a
  exact lintegral_const_mul _ (rotaTail_measurable δ hg j n a)

lemma rotaTail_mass_step {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n:ℕ) (a:ℝ):
    (∫⁻ x,rotaTail δ g j (n+1) a x)≤
      (∫⁻ x,rotaTail δ g (j+1) n a x)+(∫⁻ x,rotaHit δ g j a x) := by
  calc
    _ ≤ ∫⁻ x,heatPos δ (rotaTail δ g (j+1) n a) x+rotaHit δ g j a x := by
      apply lintegral_mono
      intro x; rw [rotaTail]; dsimp
      apply add_le_add_left
      exact mul_le_of_le_one_right' (tsub_le_self : 1-heatPos δ (rotaTail δ g (j+1) n a) x≤1)
    _ = _ := by
      rw [lintegral_add_left (heatPos_measurable _ (rotaTail_measurable δ hg _ _ a)),
        heatPos_preserves_mass δ hδ (rotaTail_measurable δ hg _ _ a)]

lemma rotaMoment_mass_bound {d:ℕ} (p δ:ℝ) (hp:1<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (j n:ℕ):
    (∫⁻ x,rotaMoment p δ g j n x)≤(n+1:ℕ)*(∫⁻ x,g x^p) := by
  have hit_bound (j:ℕ) :
      (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaHit δ g j a x))≤∫⁻ x,g x^p := by
    unfold rotaHit
    rw [←layer_hit_formula (h:=rotaValue δ g j) volume (heatPos_measurable _ hg)
      (rotaValue_finite δ hδ g B hB hgB j) (by linarith : 0<p)]
    exact heatPos_contracts_energy _ p (by positivity) hp hg
  induction n generalizing j with
  | zero =>
    rw [rotaMoment_swap p δ hg j 0]
    simpa [rotaTail] using hit_bound j
  | succ n ih =>
    rw [rotaMoment_swap p δ hg j (n+1)]
    calc
      _ ≤ ∫⁻ a in Ioi (0:ℝ),layerWeight p a*((∫⁻ x,rotaTail δ g (j+1) n a x)+
          (∫⁻ x,rotaHit δ g j a x)) :=
        lintegral_mono (fun a=>mul_le_mul_left' (rotaTail_mass_step δ hδ hg j n a) _)
      _ = (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaTail δ g (j+1) n a x))+
          (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaHit δ g j a x)) := by
        simp_rw [mul_add]
        exact lintegral_add_left ((layerWeight_measurable p).mul
          ((rotaTail_joint_measurable δ hg (j+1) n).lintegral_prod_right')) _
      _ ≤ (n+1:ℕ)*(∫⁻ x,g x^p)+(∫⁻ x,g x^p) := by
        rw [←rotaMoment_swap p δ hg (j+1) n]
        exact add_le_add (ih (j+1)) (hit_bound j)
      _ = _ := by push_cast; ring
end
end R245
#print axioms R245.rotaMoment_dominates
#print axioms R245.rotaMoment_mass_bound
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- All real positive power layer densities are integrable on each bounded
positive interval, including the integrable singularity at zero. -/
lemma realLayer_integrable {B p:ℝ} (hB:0≤B) (hp:0<p) :
    IntegrableOn (fun a:ℝ=>p*a^(p-1)) (Ioc 0 B) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<p-1)).const_mul p

lemma realLayer_integral {B p:ℝ} (hB:0≤B) (hp:0<p) :
    (∫ a in Ioc (0:ℝ) B,p*a^(p-1))=B^p := by
  rw [←intervalIntegral.integral_of_le hB,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1<p-1)),
    show p-1+1=p by ring,Real.zero_rpow (ne_of_gt hp)]
  field_simp [ne_of_gt hp]

lemma weightedRealLayer_integrable {B p:ℝ} (hB:0≤B) (hp:0<p) {E:ℝ→ℝ}
    (hm:Measurable E) (hE:∀ a,0≤E a∧E a≤1) :
    IntegrableOn (fun a:ℝ=>p*a^(p-1)*E a) (Ioc 0 B) := by
  apply (realLayer_integrable hB hp).mono'
    (((measurable_const.mul (measurable_id.pow_const _)).mul hm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  change |p*a^(p-1)*E a|≤p*a^(p-1)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a).1)]
  exact mul_le_of_le_one_right (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a).2

lemma weightedRealLayer_nonneg {B p:ℝ} (hp:0<p) {E:ℝ→ℝ} (hE:∀ a,0≤E a):
    0≤ᵐ[volume.restrict (Ioc (0:ℝ) B)] fun a=>p*a^(p-1)*E a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a)

/-- Exact moment interpolation for any bounded fractional tail. No
probability-law or independent-sampling assumption is needed. -/
theorem fractional_tail_moment {B r:ℝ} (hB:0≤B) (hr:1<r) {E:ℝ→ℝ} (hm:Measurable E)
    (hE:∀ a,0≤E a∧E a≤1):
    (∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a) ≤
      (∫ a in Ioc (0:ℝ) B,r*a^(r-1)*E a)^((r-1)/r) := by
  let A:=∫ a in Ioc (0:ℝ) B,r*a^(r-1)*E a
  let C:=∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  have hAI:IntegrableOn (fun a:ℝ=>r*a^(r-1)*E a) (Ioc 0 B):=
    weightedRealLayer_integrable hB hr0 hm hE
  have hCI:IntegrableOn (fun a:ℝ=>(r-1)*a^(r-2)*E a) (Ioc 0 B):=by
    simpa only [show r-1-1=r-2 by ring] using weightedRealLayer_integrable hB hr1 hm hE
  have hAnn:=weightedRealLayer_nonneg (B:=B) hr0 (fun a=>(hE a).1)
  have hA:0≤A:=integral_nonneg_of_ae hAnn
  have hAB:A≤B^r:=by
    rw [←realLayer_integral hB hr0]
    apply integral_mono_ae hAI (realLayer_integrable hB hr0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact mul_le_of_le_one_right (mul_nonneg hr0.le (Real.rpow_nonneg ha.1.le _)) (hE a).2
  change C≤A^((r-1)/r)
  by_cases hz:A=0
  · have he := (integral_eq_zero_iff_of_nonneg_ae hAnn hAI).1 hz
    have hCzero : (fun a:ℝ=>(r-1)*a^(r-2)*E a)=ᵐ[volume.restrict (Ioc 0 B)] 0 := by
      filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with a ha hae
      have hh : 0<r*a^(r-1):=mul_pos hr0 (Real.rpow_pos_of_pos hae.1 _)
      have he0:E a=0:=(mul_eq_zero.mp ha).resolve_left (ne_of_gt hh)
      simp [he0]
    rw [hz,Real.zero_rpow (ne_of_gt (div_pos hr1 hr0))]
    unfold C
    rw [integral_congr_ae hCzero]; simp
  have hAp:0<A:=lt_of_le_of_ne hA (Ne.symm hz)
  let c:=A^(1/r)
  have hc:0<c:=Real.rpow_pos_of_pos hAp _
  have hcA:c^r=A:=by
    dsimp [c]; rw [←Real.rpow_mul hA,show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one]
  have hcB:c≤B:=by
    exact (Real.rpow_le_rpow_iff hc.le hB hr0).1 (hcA.symm ▸ hAB)
  let k:=(r-1)/(r*c)
  let D:=fun a:ℝ=>(r-1)*a^(r-2)-k*(r*a^(r-1))
  have hDsign (a:ℝ) (ha:0<a):
      D a=(r-1)*a^(r-2)*(1-a/c):=by
    have hpow:a^(r-1)=a^(r-2)*a:=by
      calc a^(r-1)=a^((r-2)+1):=by congr 1;ring
        _=a^(r-2)*a^((1:ℝ)):=Real.rpow_add ha _ _
        _=_:=by rw [Real.rpow_one]
    unfold D k
    rw [hpow]; field_simp [ne_of_gt hr0,ne_of_gt hc]; ring
  have hDI : IntegrableOn D (Ioc 0 B):=by
    unfold D
    apply Integrable.sub
    · simpa only [show r-1-1=r-2 by ring] using realLayer_integrable hB hr1
    · exact (realLayer_integrable hB hr0).const_mul k
  have hDEI : IntegrableOn (fun a=>D a*E a) (Ioc 0 B):=by
    have h: (fun a=>D a*E a)=(fun a=>(r-1)*a^(r-2)*E a-k*(r*a^(r-1)*E a)):=by
      funext a; unfold D; ring
    rw [h]; exact hCI.sub (hAI.const_mul k)
  have hDsmall:IntegrableOn D (Ioc 0 c):=hDI.mono_set (Ioc_subset_Ioc_right hcB)
  have hDEsmall:IntegrableOn (fun a=>D a*E a) (Ioc 0 c):=hDEI.mono_set (Ioc_subset_Ioc_right hcB)
  have hDEbig:IntegrableOn (fun a=>D a*E a) (Ioc c B):=hDEI.mono_set (Ioc_subset_Ioc_left hc.le)
  have hsmall : (∫ a in Ioc (0:ℝ) c,D a*E a)≤∫ a in Ioc (0:ℝ) c,D a := by
    apply integral_mono_ae hDEsmall hDsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hd : 0≤D a:=by
      rw [hDsign a ha.1]
      exact mul_nonneg (mul_nonneg hr1.le (Real.rpow_nonneg ha.1.le _))
        (sub_nonneg.mpr ((div_le_one hc).2 ha.2))
    exact mul_le_of_le_one_right hd (hE a).2
  have hbig : (∫ a in Ioc c B,D a*E a)≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hap:=hc.trans ha.1
    have hd : D a≤0:=by
      rw [hDsign a hap]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr1.le (Real.rpow_nonneg hap.le _))
        (sub_nonpos.mpr ((one_le_div hc).2 ha.1.le))
    exact mul_nonpos_of_nonpos_of_nonneg hd (hE a).1
  have hsplit : (∫ a in Ioc (0:ℝ) B,D a*E a) =
      (∫ a in Ioc (0:ℝ) c,D a*E a)+(∫ a in Ioc c B,D a*E a):=by
    rw [←Ioc_union_Ioc_eq_Ioc hc.le hcB,setIntegral_union Ioc_disjoint_Ioc_same measurableSet_Ioc hDEsmall hDEbig]
  have hlt : (∫ a in Ioc (0:ℝ) B,D a*E a)≤∫ a in Ioc (0:ℝ) c,D a:=by
    rw [hsplit]; linarith
  have hleft : (∫ a in Ioc (0:ℝ) B,D a*E a)=C-k*A:=by
    change (∫ a in Ioc (0:ℝ) B,((r-1)*a^(r-2)-k*(r*a^(r-1)))*E a)=_
    have he : (fun a:ℝ=>((r-1)*a^(r-2)-k*(r*a^(r-1)))*E a)=
        (fun a:ℝ=>(r-1)*a^(r-2)*E a-k*(r*a^(r-1)*E a)) := by funext a; ring
    rw [he,integral_sub hCI (hAI.const_mul k)]
    change (∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a)-(∫ a in Ioc (0:ℝ) B,k*(r*a^(r-1)*E a))=_
    rw [integral_const_mul]
  have hright : (∫ a in Ioc (0:ℝ) c,D a)=c^(r-1)-k*c^r:=by
    unfold D
    have hj:IntegrableOn (fun a:ℝ=>(r-1)*a^(r-2)) (Ioc 0 c):=by
      simpa only [show r-1-1=r-2 by ring] using realLayer_integrable hc.le hr1
    rw [integral_sub hj ((realLayer_integrable hc.le hr0).const_mul k)]
    have he: (∫ a in Ioc (0:ℝ) c,k*(r*a^(r-1)))=k*c^r:=by
      rw [integral_const_mul,realLayer_integral hc.le hr0]
    have he':(∫ a in Ioc (0:ℝ) c,(r-1)*a^(r-2))=c^(r-1):=by
      simpa only [show r-1-1=r-2 by ring] using realLayer_integral hc.le hr1
    rw [he,he']
  rw [hleft,hright,hcA] at hlt
  have hl:C≤c^(r-1):=by linarith
  calc C≤c^(r-1):=hl
    _=A^((r-1)/r):=by dsimp [c];rw [←Real.rpow_mul hA];congr 1;ring

end
end R245
#print axioms R245.fractional_tail_moment
