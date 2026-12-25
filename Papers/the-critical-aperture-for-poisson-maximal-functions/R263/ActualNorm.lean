import R263.ActualHolder
import R263.PoissonVertical
import R263.RadialMeasure
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def coneMax {d:ℕ} (α:ℝ) (f:Space d→ℂ) (x:Space d):ℝ≥0∞ :=
  ⨆ t:ℝ,⨆ y:Space d, if 0<t ∧ radius (y-x)≤α*t then ‖poissonP t f y‖ₑ else 0
def coneEnergy {d:ℕ} (p α:ℝ) (f:Space d→ℂ):ℝ≥0∞ := ∫⁻ x,coneMax α f x^p
def inputEnergy {d:ℕ} (p:ℝ) (f:Space d→ℂ):ℝ≥0∞ := ∫⁻ x,‖f x‖ₑ^p
def admissible (d:ℕ) (p α:ℝ) (C:ℝ≥0∞):Prop :=
  ∀ f:Space d→ℂ,MemLp f (ENNReal.ofReal p) volume→coneEnergy p α f≤C^p*inputEnergy p f
def poissonNorm (d:ℕ) (p α:ℝ):ℝ≥0∞:=sInf {C|admissible d p α C}

lemma coneMax_le {d:ℕ} (α:ℝ) (f:Space d→ℂ) (x:Space d) (B:ℝ≥0∞)
    (h:∀t:ℝ,0<t→∀y:Space d,radius (y-x)≤α*t→‖poissonP t f y‖ₑ≤B):
    coneMax α f x≤B := by
  apply iSup_le; intro t
  apply iSup_le; intro y
  split_ifs with hcond
  · exact h t hcond.1 y hcond.2
  · exact bot_le

lemma coneMax_lower {d:ℕ} (α:ℝ) (f:Space d→ℂ) (x y:Space d) {t:ℝ} (ht:0<t)
    (hxy:radius (y-x)≤α*t):
    ‖poissonP t f y‖ₑ≤coneMax α f x := by
  unfold coneMax
  have h:=le_iSup (fun z:Space d=>if 0<t ∧ radius (z-x)≤α*t then ‖poissonP t f z‖ₑ else 0) y
  rw [if_pos ⟨ht,hxy⟩] at h
  exact h.trans (le_iSup (fun u:ℝ=>⨆ y:Space d, if 0<u ∧ radius (y-x)≤α*u then ‖poissonP u f y‖ₑ else 0) t)

lemma coneMax_mono {d:ℕ} {α β:ℝ} (hab:α≤β) (f:Space d→ℂ) (x:Space d):
    coneMax α f x≤coneMax β f x :=
  coneMax_le α f x _ fun t ht y hy=>coneMax_lower β f x y ht (hy.trans (mul_le_mul_of_nonneg_right hab ht.le))

lemma poissonNorm_mono {d:ℕ} {p α β:ℝ} (hp:0≤p) (hab:α≤β):
    poissonNorm d p α≤poissonNorm d p β := by
  apply sInf_le_sInf
  intro C hC f hf
  exact (lintegral_mono fun x=>ENNReal.rpow_le_rpow (coneMax_mono hab f x) hp).trans (hC f hf)

lemma measurable_norm_rep {d:ℕ} {p:ℝ} {f:Space d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    ∃ g:Space d→ℝ≥0∞, Measurable g ∧ g=ᵐ[volume] fun x=>‖f x‖ₑ := by
  have hm:AEMeasurable (fun x=>‖f x‖ₑ) volume:=hf.aestronglyMeasurable.aemeasurable.enorm
  exact ⟨hm.mk _,hm.measurable_mk,hm.ae_eq_mk.symm⟩

lemma subcritical_pointwise {d:ℕ} {a c α:ℝ} (ha:1<a) (hc:0<c)
    (hD:0<discriminant a c α) {f:Space d→ℂ}
    {g:Space d→ℝ≥0∞} (hg:Measurable g) (he:g=ᵐ[volume] fun x=>‖f x‖ₑ) (x:Space d):
    coneMax α f x ≤ (96*heatContinuousMax (fun z=>g z^a) x)^(1/a) *
      (ENNReal.ofReal (c^(1-conjExp a)/√(discriminant a c α)))^(1/conjExp a) := by
  apply coneMax_le
  intro t ht y hy
  calc
    _ ≤ poissonPos t (fun z=>‖f z‖ₑ) y := poissonP_norm_le ht f y
    _ = poissonPos t g y := (poissonPos_ae_congr _ _ he).symm
    _ ≤ _ := (actual_joint_holder ha hc ht hD x y hy hg).trans
      (mul_le_mul_right' (ENNReal.rpow_le_rpow (poisson_vertical_pointwise (mul_pos hc ht) (hg.pow_const _) x)
        (by positivity:0≤1/a)) _)

def subcriticalEnergyFactor (p a c α:ℝ):ℝ≥0∞ :=
  (ENNReal.ofReal (c^(1-conjExp a)/√(discriminant a c α)))^(p/conjExp a) *
    (96:ℝ≥0∞)^(p/a)*ENNReal.ofReal (hopfConstant (p/a))

theorem subcritical_energy {d:ℕ} {p a c α:ℝ} (ha:1<a) (hap:a<p) (hc:0<c)
    (hD:0<discriminant a c α) (f:Space d→ℂ) (hf:MemLp f (ENNReal.ofReal p) volume):
    coneEnergy p α f≤subcriticalEnergyFactor p a c α*inputEnergy p f := by
  have hp:0<p:=by linarith
  have ha0:0<a:=by linarith
  have hb:1<p/a:=(one_lt_div ha0).mpr hap
  obtain ⟨g,hg,he⟩:=measurable_norm_rep hf
  let K:ℝ≥0∞:=(ENNReal.ofReal (c^(1-conjExp a)/√(discriminant a c α)))^(p/conjExp a)*(96:ℝ≥0∞)^(p/a)
  have hpt(x:Space d): coneMax α f x^p≤ K*heatContinuousMax (fun z=>g z^a) x^(p/a) := by
    have H:=ENNReal.rpow_le_rpow (subcritical_pointwise ha hc hD hg he x) hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      show 1/a*p=p/a by ring,show 1/conjExp a*p=p/conjExp a by ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity:p/a≥0)] at H
    exact H.trans_eq (by dsimp [K];ac_rfl)
  unfold coneEnergy inputEnergy
  calc
    _ ≤ ∫⁻ x,K*heatContinuousMax (fun z=>g z^a) x^(p/a) := lintegral_mono hpt
    _ = K*(∫⁻ x,heatContinuousMax (fun z=>g z^a) x^(p/a)) := by
      rw [lintegral_const_mul _ ((heatContinuousMax_measurable (hg.pow_const _)).pow_const _)]
    _ ≤ K*(ENNReal.ofReal (hopfConstant (p/a))*(∫⁻ x,(g x^a)^(p/a))) :=
      mul_le_mul_left' (heatContinuousMax_energy (hg.pow_const _) hb) _
    _ = _ := by
      simp_rw [← ENNReal.rpow_mul,show a*(p/a)=p by field_simp]
      have hE:(∫⁻ x,g x^p)=(∫⁻ x,‖f x‖ₑ^p):=by
        apply lintegral_congr_ae
        filter_upwards [he] with x hx
        rw [hx]
      rw [hE]
      unfold subcriticalEnergyFactor K
      simp only [mul_assoc]

lemma subcriticalEnergyFactor_ne_top {p a c α:ℝ} (ha:1<a) (hap:a<p):
    subcriticalEnergyFactor p a c α≠⊤ := by
  have hp:0<p:=by linarith
  have ha0:0<a:=by linarith
  have hq:=conjExp_pos ha
  unfold subcriticalEnergyFactor
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) ENNReal.ofReal_ne_top

theorem actual_subcritical_uniform {p α:ℝ} (hp:1<p) (hα:α^2<p-1):
    ∃ C:ℝ≥0∞,C≠⊤ ∧ ∀d:ℕ,poissonNorm d p α≤C := by
  obtain ⟨a,c,ha,hap,hc,hD⟩:=exists_params_upper_bound hα
  have ha1:1<a:=by nlinarith [sq_nonneg α]
  have hp0:0<p:=by linarith
  let C:=subcriticalEnergyFactor p a c α^(1/p)
  have hC:C≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) (subcriticalEnergyFactor_ne_top ha1 hap)
  refine ⟨C,hC,fun d=>sInf_le ?_⟩
  intro f hf
  have he:C^p=subcriticalEnergyFactor p a c α := by
    unfold C
    rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one]
  rw [he]
  exact subcritical_energy ha1 hap hc hD f hf

end
end R263
