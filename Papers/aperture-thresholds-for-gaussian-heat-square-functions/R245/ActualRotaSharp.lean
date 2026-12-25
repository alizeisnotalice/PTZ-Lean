import R245.ActualRotaMomentCore
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma rotaValue_bounded {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (B:ℝ≥0∞)
    (hgB:∀ x,g x≤B) (j:ℕ) (x:HeatSpace d):
    rotaValue δ g j x≤B := by
  have ht:0≤(j:ℝ)*δ:=by positivity
  have hc : heatPos ((j:ℝ)*δ) (fun _=>B) x=B:=by
    have he : (fun _:HeatSpace d=>B)=(fun _=>B*1):=by simp
    rw [he,heatPos_const_mul _ B measurable_const,heatPos_one _ ht x,mul_one]
  exact (heatPos_mono ((j:ℝ)*δ) hgB x).trans_eq hc

lemma heatPos_zero_actual {d:ℕ} (t:ℝ) (x:HeatSpace d):heatPos t (fun _=>0) x=0 := by
  by_cases h:t=0
  · simp [h,heatPos_zero]
  · simp [heatPos,h]

lemma rotaTail_zero_above {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} {B:ℝ}
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (a:ℝ) (ha:B≤a) (x:HeatSpace d):
    rotaTail δ g j n a x=0 := by
  have hhit (j:ℕ) (x:HeatSpace d):rotaHit δ g j a x=0:=by
    unfold rotaHit
    rw [if_neg (not_lt_of_ge ((rotaValue_bounded δ hδ (ENNReal.ofReal B) hgB j x).trans (ENNReal.ofReal_le_ofReal ha)))]
  induction n generalizing j x with
  | zero => exact hhit j x
  | succ n ih =>
    rw [rotaTail]
    dsimp
    rw [show rotaTail δ g (j+1) n a=(fun _=>0) from funext (ih (j+1)),heatPos_zero_actual,hhit]
    simp

lemma rotaMoment_as_real {d:ℕ} (p δ:ℝ) (hp:0<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (x:HeatSpace d):
    rotaMoment p δ g j n x=ENNReal.ofReal
       (∫ a in Ioc (0:ℝ) B,p*a^(p-1)*(rotaTail δ g j n a x).toReal) := by
  let E:=fun a:ℝ=>(rotaTail δ g j n a x).toReal
  have hEm : Measurable E:=(rotaTail_joint_measurable δ hg j n).comp
    (measurable_id.prodMk measurable_const) |>.ennreal_toReal
  have hE (a:ℝ):0≤E a∧E a≤1 := ⟨ENNReal.toReal_nonneg,by
    rw [←ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x)⟩
  have hI:IntegrableOn (fun a:ℝ=>p*a^(p-1)*E a) (Ioc 0 B):=weightedRealLayer_integrable hB hp hEm hE
  have hnn:=weightedRealLayer_nonneg (B:=B) hp (fun a=>(hE a).1)
  rw [ofReal_integral_eq_lintegral_ofReal hI hnn]
  unfold rotaMoment
  have hsup : (fun a:ℝ=>layerWeight p a*rotaTail δ g j n a x).support ⊆ Iic B := by
    intro a ha
    by_contra h
    have hab : B≤a:=le_of_lt (lt_of_not_ge h)
    have hh:=rotaTail_zero_above δ hδ hgB j n a hab x
    exact ha (by simp [hh])
  have hset := setLIntegral_eq_of_support_subset (μ:=volume.restrict (Ioi (0:ℝ))) hsup
  rw [Measure.restrict_restrict measurableSet_Iic,show Iic B∩Ioi (0:ℝ)=Ioc 0 B by ext a; simp [and_comm]] at hset
  rw [←hset]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [layerWeight,ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _))]
  dsimp [E]
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x))]

lemma rotaMoment_interpolate {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (x:HeatSpace d):
    rotaMoment (r-1) δ g j n x≤(rotaMoment r δ g j n x)^((r-1)/r) := by
  let E:=fun a:ℝ=>(rotaTail δ g j n a x).toReal
  have hEm : Measurable E:=(rotaTail_joint_measurable δ hg j n).comp
    (measurable_id.prodMk measurable_const) |>.ennreal_toReal
  have hE (a:ℝ):0≤E a∧E a≤1:=⟨ENNReal.toReal_nonneg,by
    rw [←ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x)⟩
  rw [rotaMoment_as_real (r-1) δ (by linarith) hδ hg hB hgB j n x,
      rotaMoment_as_real r δ (by linarith) hδ hg hB hgB j n x,
      ENNReal.ofReal_rpow_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    simpa only [show r-1-1=r-2 by ring] using fractional_tail_moment hB hr hEm hE
  · exact integral_nonneg_of_ae (weightedRealLayer_nonneg (B:=B) (by linarith : 0<r) (fun a=>(hE a).1))
  · exact div_nonneg (by linarith) (by linarith)

lemma layerWeight_step (r a:ℝ) (hr:1<r) (ha:0<a) :
    layerWeight r a=ENNReal.ofReal (r/(r-1))*layerWeight (r-1) a*ENNReal.ofReal a := by
  unfold layerWeight
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  rw [←ENNReal.ofReal_mul (div_nonneg hr0.le hr1.le),←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hr0.le hr1.le) (mul_nonneg hr1.le (Real.rpow_nonneg ha.le _)))]
  congr 1
  have hpow:a^(r-1)=a^(r-1-1)*a := by
    calc a^(r-1)=a^((r-1-1)+1):=by congr 1;ring
      _=a^(r-1-1)*a^(1:ℝ):=Real.rpow_add ha _ _
      _=_:=by rw [Real.rpow_one]
  rw [hpow]; field_simp [ne_of_gt (by linarith : 0<r-1)]; ring

lemma rotaMoment_cross_bound {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    (∫⁻ x,rotaMoment r δ g 0 n x)≤ENNReal.ofReal (r/(r-1))*
      (∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x) := by
  rw [rotaMoment_swap r δ hg 0 n]
  have hgM (a:ℝ):Measurable (fun x:HeatSpace d=>g x*rotaTail δ g 0 n a x) :=
    hg.mul (rotaTail_measurable δ hg 0 n a)
  have ht : Measurable (fun ax:ℝ×HeatSpace d=>layerWeight (r-1) ax.1*(g ax.2*rotaTail δ g 0 n ax.1 ax.2)) :=
    ((layerWeight_measurable _).comp measurable_fst).mul ((hg.comp measurable_snd).mul (rotaTail_joint_measurable δ hg 0 n))
  have hrhs : (∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*(∫⁻ x,g x*rotaTail δ g 0 n a x):=by
    unfold rotaMoment
    have hh (x:HeatSpace d):g x*(∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*rotaTail δ g 0 n a x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*(g x*rotaTail δ g 0 n a x):=by
      have hfm:Measurable (fun a:ℝ=>layerWeight (r-1) a*rotaTail δ g 0 n a x):=
        (layerWeight_measurable _).mul ((rotaTail_joint_measurable δ hg 0 n).comp
          (measurable_id.prodMk measurable_const))
      rw [←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (g x) hfm]
      apply lintegral_congr
      intro a; ac_rfl
    simp_rw [hh]
    have htm:Measurable (fun xa:HeatSpace d×ℝ=>layerWeight (r-1) xa.2*(g xa.1*rotaTail δ g 0 n xa.2 xa.1)) := ht.comp (measurable_snd.prodMk measurable_fst)
    rw [lintegral_lintegral_swap (f:=fun x a=>layerWeight (r-1) a*(g x*rotaTail δ g 0 n a x)) htm.aemeasurable]
    apply lintegral_congr
    intro a; exact lintegral_const_mul _ (hgM a)
  have htm:Measurable (fun a:ℝ=>layerWeight (r-1) a*(∫⁻ x,g x*rotaTail δ g 0 n a x)):=
    (layerWeight_measurable _).mul ((hg.comp measurable_snd).mul
      (rotaTail_joint_measurable δ hg 0 n)).lintegral_prod_right'
  rw [hrhs,←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (ENNReal.ofReal (r/(r-1))) htm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [layerWeight_step r a hr ha,mul_assoc]
  have h:ENNReal.ofReal a*(∫⁻ x,rotaTail δ g 0 n a x)≤∫⁻ x,g x*rotaTail δ g 0 n a x:=by
    simpa [rotaValue,heatPos_zero] using rotaTail_weak δ hδ hg 0 n a
  calc _≤ (ENNReal.ofReal (r/(r-1))*layerWeight (r-1) a)*(∫⁻ x,g x*rotaTail δ g 0 n a x):=mul_le_mul_left' h _
    _=_:=by ac_rfl

lemma finite_doob_absorb {A F:ℝ≥0∞} (hA:A≠⊤) (hF:F≠⊤) {r:ℝ} (hr:1<r)
    (h:A≤ENNReal.ofReal (r/(r-1))*F^(1/r)*A^((r-1)/r)) :
    A≤ENNReal.ofReal (r/(r-1))^r*F := by
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  have hd:0<r/(r-1):=div_pos hr0 hr1
  have hz : 0<(r-1)/r:=div_pos hr1 hr0
  have hpos:0<1/r:=by positivity
  by_cases hAz:A=0
  · simp [hAz]
  let a:=A.toReal
  let f:=F.toReal
  have ha:0<a:=ENNReal.toReal_pos hAz hA
  have hf:0≤f:=ENNReal.toReal_nonneg
  have hnon : ENNReal.ofReal (r/(r-1))*F^(1/r)*A^((r-1)/r)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hpos.le hF)))
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hz.le hA))
  have hh:=ENNReal.toReal_mono hnon h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le] at hh
  rw [←ENNReal.toReal_rpow,←ENNReal.toReal_rpow] at hh
  change a≤r/(r-1)*f^(1/r)*a^((r-1)/r) at hh
  have he : a=a^(1/r)*a^((r-1)/r):=by
    rw [←Real.rpow_add ha,show 1/r+(r-1)/r=1 by field_simp [ne_of_gt hr0] <;> ring,Real.rpow_one]
  have hh' : a^(1/r)*a^((r-1)/r)≤r/(r-1)*f^(1/r)*a^((r-1)/r):=by
    calc _=a:=he.symm
      _≤_:=hh
  have hroot := le_of_mul_le_mul_right hh' (Real.rpow_pos_of_pos ha _)
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) hroot hr0.le
  rw [←Real.rpow_mul ha.le,show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one,
    Real.mul_rpow hd.le (Real.rpow_nonneg hf _),←Real.rpow_mul hf,
    show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one] at hc
  have hAeq:ENNReal.ofReal a=A:=ENNReal.ofReal_toReal hA
  have hFeq:ENNReal.ofReal f=F:=ENNReal.ofReal_toReal hF
  rw [←hAeq,←hFeq,ENNReal.ofReal_rpow_of_nonneg hd.le hr0.le,←ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  exact ENNReal.ofReal_le_ofReal hc

/-- Sharp actual finite stationary Gaussian maximal moment estimate with
the exact Doob constant, all finite horizons. -/
theorem rotaMoment_sharp {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (hF:(∫⁻ x,g x^r)≠⊤) (n:ℕ):
    (∫⁻ x,rotaMoment r δ g 0 n x)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  let A:=rotaMoment r δ g 0 n
  let I:=∫⁻ x,A x
  have hI:I≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF)
    (rotaMoment_mass_bound r δ hr hδ hg _ ENNReal.ofReal_ne_top hgB 0 n)
  apply finite_doob_absorb hI hF hr
  have H:=rotaMoment_cross_bound r δ hr hδ hg n
  apply H.trans
  rw [mul_assoc]
  apply mul_le_mul_left'
  have h1:(∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x)≤∫⁻ x,g x*(A x)^((r-1)/r):=
    lintegral_mono (fun x=>mul_le_mul_left' (rotaMoment_interpolate r δ hr hδ hg hB hgB 0 n x) _)
  apply h1.trans
  have hc:=Real.HolderConjugate.conjExponent hr
  have hAM:Measurable A:=rotaMoment_measurable r δ hg 0 n
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc hg.aemeasurable
    ((hAM.pow_const ((r-1)/r)).aemeasurable)
  change (∫⁻ x,g x*A x^((r-1)/r))≤(∫⁻ x,g x^r)^(1/r)*
    (∫⁻ x,(A x^((r-1)/r))^r.conjExponent)^(1/r.conjExponent) at hh
  rw [Real.conjExponent] at hh
  simp only [←ENNReal.rpow_mul,show (r-1)/r*(r/(r-1))=1 by field_simp [ne_of_gt (by linarith:0<r-1),ne_of_gt (by linarith:0<r)],
    ENNReal.rpow_one,show 1/(r/(r-1))=(r-1)/r by field_simp [ne_of_gt (by linarith:0<r-1),ne_of_gt (by linarith:0<r)]] at hh
  exact hh

end
end R245
#print axioms R245.rotaMoment_sharp
