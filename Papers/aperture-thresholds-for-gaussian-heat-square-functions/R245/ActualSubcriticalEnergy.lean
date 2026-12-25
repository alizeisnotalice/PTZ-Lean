import R245.ActualSubcaloricComplete
import R245.ActualHeatMaxComplete
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def heatFEn {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
  ENNReal.ofReal (heatF lam t f x)

def heatComparison {d:ℕ} (p0 lam:ℝ) (f:HeatSpace d→ℂ):Prop :=
  ∀ t:ℝ,0<t→∀ x,heatFEn lam t f x≤
      heatPos ((1+lam)*t) (fun y=>‖f y‖ₑ^p0) x^(2/p0)

def heatWeightedEn {d:ℕ} (q lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
    (heatFEn lam t f x)^(q-1)*actualQ lam t f x

lemma heatWeightedEn_joint_measurable {d:ℕ} (q lam:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f):
    Measurable (fun tx:ℝ×HeatSpace d=>heatWeightedEn q lam tx.1 f tx.2):=
  ((heatF_joint_measurable lam hf).ennreal_ofReal.pow_const _).mul (actualQ_joint_measurable lam hf)

lemma heatFEn_integral_bound {d:ℕ} (p p0 lam t:ℝ) (hp:1<p) (hp0:0<p0) (hp0p:p0<p)
    (hla:0≤lam) (ht:0<t) {f:HeatSpace d→ℂ} (hfm:Measurable f) (hcomp:heatComparison p0 lam f):
    (∫⁻ x,heatFEn lam t f x^(p/2))≤complexInputEnergy p f := by
  have hr:1<p/p0:=(one_lt_div hp0).2 hp0p
  calc
    _ ≤ ∫⁻ x,(heatPos ((1+lam)*t) (fun y=>‖f y‖ₑ^p0) x^(2/p0))^(p/2):=
      lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hcomp t ht x) (by linarith))
    _ = ∫⁻ x,heatPos ((1+lam)*t) (fun y=>‖f y‖ₑ^p0) x^(p/p0):=by
      simp_rw [←ENNReal.rpow_mul,show 2/p0*(p/2)=p/p0 by ring]
    _ ≤ ∫⁻ x,(‖f x‖ₑ^p0)^(p/p0):=heatPos_contracts_energy _ _ (by positivity) hr (hfm.enorm.pow_const _)
    _ = _ :=by unfold complexInputEnergy; simp_rw [←ENNReal.rpow_mul,show p0*(p/p0)=p by field_simp [ne_of_gt hp0]]

lemma heatW_product_integrable {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b) (q eps lam:ℝ)
    (hq:0<q) (hq1:q<1) (he:0<eps) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    Integrable (fun tx:ℝ×HeatSpace d=>heatW q eps lam tx.1 f tx.2) ((volume.restrict (Ioc a b)).prod volume) := by
  obtain ⟨H,hHm,hHi,hHn,⟨B,hB,hHb⟩,hbnd⟩:=heatU_L1_envelope ha hab q eps lam hq hq1 he hla hf hfm
  let μ:Measure ℝ:=volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ:=isFiniteMeasure_restrict.2 (ne_of_lt (measure_Ioc_lt_top:volume (Ioc a b)<⊤))
  have hDom:Integrable (fun z:ℝ×HeatSpace d=>H z.2) (μ.prod volume):=by
    have h1:Integrable (fun _:ℝ=>(1:ℝ)) μ:=integrable_const _
    simpa only [one_mul] using h1.mul_prod hHi
  have hAE:∀ᵐ z:ℝ×HeatSpace d ∂μ.prod volume,z.1∈Ioc a b :=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume:Measure (HeatSpace d)))).ae (ae_restrict_mem measurableSet_Ioc)
  apply hDom.mono' (heatW_joint_measurable q eps lam hfm).aestronglyMeasurable
  filter_upwards [hAE] with z hz
  change |heatW q eps lam z.1 f z.2|≤H z.2
  exact (hbnd z.1 ⟨hz.1.le,hz.2⟩ z.2).2.2.1

lemma heatU_section_integrable {d:ℕ} {a:ℝ} (ha:0<a) (q eps lam:ℝ)
    (hq:0<q) (hq1:q<1) (he:0<eps) (hla:0≤lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f):
    Integrable (heatU q eps lam a f) := by
  obtain ⟨H,hHm,hHi,hHn,⟨B,hB,hHb⟩,hbnd⟩:=heatU_L1_envelope ha (le_rfl:a≤a) q eps lam hq hq1 he hla hf hfm
  have hm:Measurable (heatU q eps lam a f):=(heatU_joint_measurable q eps lam hfm).comp (measurable_const.prodMk measurable_id)
  exact hHi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs]; exact (hbnd a ⟨le_rfl,le_rfl⟩ x).1)

lemma heatW_interval_regularized_energy {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    (p p0 eps lam:ℝ) (hp:1<p) (hp2:p<2) (hp0:0<p0) (hp0p:p0<p) (he:0<eps)
    (hla:0≤lam) (heta:0<eta p lam) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f)
    (hcomp:heatComparison p0 lam f):
    (∫⁻ tx:ℝ×HeatSpace d,ENNReal.ofReal (heatW (p/2) eps lam tx.1 f tx.2)
      ∂(volume.restrict (Ioc a b)).prod volume)≤(ENNReal.ofReal (eta p lam))⁻¹*complexInputEnergy p f := by
  let q:=p/2
  let μ:Measure ℝ:=volume.restrict (Ioc a b)
  have hq:0<q:=by dsimp[q];linarith
  have hq1:q<1:=by dsimp[q];linarith
  have hI:=heatW_product_integrable ha hab q eps lam hq hq1 he hla hf hfm
  have hIu:=heatU_section_integrable ha q eps lam hq hq1 he hla hf hfm
  have h:=heatU_energy_interval ha hab p eps lam hp hp2 he hla hf hfm
  have hprod:(∫ tx:ℝ×HeatSpace d,heatW q eps lam tx.1 f tx.2 ∂μ.prod volume)=
      ∫ t in Ioc a b,∫ x:HeatSpace d,heatW q eps lam t f x:=integral_prod _ hI
  rw [intervalIntegral.integral_of_le hab] at h
  change eta p lam*(∫ t in Ioc a b,∫ x:HeatSpace d,heatW q eps lam t f x)≤∫ x:HeatSpace d,heatU q eps lam a f x at h
  rw [←hprod] at h
  have hh:=ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul heta.le,ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun tx=>heatW_nonneg q eps lam _ he f _),
    ofReal_integral_eq_lintegral_ofReal hIu
    (Eventually.of_forall fun x=>heatU_nonneg q eps lam a hq.le he f x)] at hh
  have hu:(∫⁻ x,ENNReal.ofReal (heatU q eps lam a f x))≤complexInputEnergy p f:=by
    apply le_trans _ (heatFEn_integral_bound p p0 lam a hp hp0 hp0p hla ha hfm hcomp)
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (heatU q eps lam a f x)≤(heatFEn lam a f x)^q
    rw [heatFEn,ENNReal.ofReal_rpow_of_nonneg (heatF_nonneg _ _ _ _) hq.le]
    apply ENNReal.ofReal_le_ofReal
    exact concavity_rpow_sub (heatF_nonneg _ _ _ _) he.le hq hq1.le
  have hE:=mul_le_mul_left' (hh.trans hu) ((ENNReal.ofReal (eta p lam))⁻¹)
  rw [ENNReal.inv_mul_cancel_left (ne_of_gt (ENNReal.ofReal_pos.mpr heta)) ENNReal.ofReal_ne_top] at hE
  exact hE

lemma heatW_regularization_limit {d:ℕ} (q lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    Tendsto (fun n:ℕ=>ENNReal.ofReal (heatW q (1/((n:ℝ)+1)) lam t f x)) atTop
      (𝓝 (heatWeightedEn q lam t f x)) := by
  have hFeps (n:ℕ):0<heatF lam t f x+1/((n:ℝ)+1):=add_pos_of_nonneg_of_pos (heatF_nonneg _ _ _ _) (by positivity)
  have hQ:=heatQReal_eq_actualQ lam t hla ht hf hfm x
  have he (n:ℕ):ENNReal.ofReal (heatW q (1/((n:ℝ)+1)) lam t f x)=
      (ENNReal.ofReal (heatF lam t f x+1/((n:ℝ)+1)))^(q-1)*ENNReal.ofReal (heatQReal lam t f x):=by
    unfold heatW
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hFeps n).le _),ENNReal.ofReal_rpow_of_pos (hFeps n)]
  simp_rw [he]
  have hh:Tendsto (fun n:ℕ=>heatF lam t f x+1/((n:ℝ)+1)) atTop (𝓝 (heatF lam t f x)):=by
    simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow:Tendsto (fun n:ℕ=>(ENNReal.ofReal (heatF lam t f x+1/((n:ℝ)+1)))^(q-1)) atTop
      (𝓝 ((ENNReal.ofReal (heatF lam t f x))^(q-1))):=
    (ENNReal.continuous_rpow_const (y:=q-1)).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh)
  have hlim:=ENNReal.Tendsto.mul_const (b:=ENNReal.ofReal (heatQReal lam t f x)) hpow (Or.inr ENNReal.ofReal_ne_top)
  simpa only [heatWeightedEn,heatFEn,hQ] using hlim

theorem heatWeightedEn_interval_energy {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    (p p0 lam:ℝ) (hp:1<p) (hp2:p<2) (hp0:0<p0) (hp0p:p0<p)
    (hla:0≤lam) (heta:0<eta p lam) {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f)
    (hcomp:heatComparison p0 lam f):
    (∫⁻ tx:ℝ×HeatSpace d,heatWeightedEn (p/2) lam tx.1 f tx.2
      ∂(volume.restrict (Ioc a b)).prod volume)≤(ENNReal.ofReal (eta p lam))⁻¹*complexInputEnergy p f := by
  let μ:Measure (ℝ×HeatSpace d):=(volume.restrict (Ioc a b)).prod volume
  have hAE:∀ᵐ z:ℝ×HeatSpace d ∂μ,z.1∈Ioc a b:=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc a b)) (ν:=(volume:Measure (HeatSpace d)))).ae
      (ae_restrict_mem measurableSet_Ioc)
  have he:∀ᵐ z:ℝ×HeatSpace d ∂μ,heatWeightedEn (p/2) lam z.1 f z.2=
      liminf (fun n:ℕ=>ENNReal.ofReal (heatW (p/2) (1/((n:ℝ)+1)) lam z.1 f z.2)) atTop:=by
    filter_upwards [hAE] with z hz
    exact (heatW_regularization_limit (p/2) lam z.1 hla (ha.trans hz.1) hf hfm z.2).liminf_eq.symm
  rw [lintegral_congr_ae he]
  apply (lintegral_liminf_le (fun n=>(heatW_joint_measurable (p/2) (1/((n:ℝ)+1)) lam hfm).ennreal_ofReal)).trans
  apply Filter.liminf_le_of_le (by isBoundedDefault)
  intro c hc
  obtain ⟨n,hn⟩:=hc.exists
  exact hn.trans (heatW_interval_regularized_energy ha hab p p0 _ lam hp hp2 hp0 hp0p (by positivity) hla heta hf hfm hcomp)

theorem heatWeightedEn_global_energy {d:ℕ} (p p0 lam:ℝ) (hp:1<p) (hp2:p<2)
    (hp0:0<p0) (hp0p:p0<p) (hla:0≤lam) (heta:0<eta p lam)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (hcomp:heatComparison p0 lam f):
    (∫⁻ x:HeatSpace d,∫⁻ t in Ioi (0:ℝ),heatWeightedEn (p/2) lam t f x)≤
      (ENNReal.ofReal (eta p lam))⁻¹*complexInputEnergy p f := by
  have hm:=heatWeightedEn_joint_measurable (p/2) lam hfm
  rw [lintegral_lintegral_swap (f:=fun x t=>heatWeightedEn (p/2) lam t f x)
    (hm.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
  rw [←positiveTimeWindow_union,setLIntegral_iUnion_of_directed _
    (fun i j=>⟨max i j,positiveTimeWindow_mono (le_max_left _ _),positiveTimeWindow_mono (le_max_right _ _)⟩)]
  apply iSup_le
  intro n
  rw [←lintegral_prod_of_measurable _ hm]
  exact heatWeightedEn_interval_energy (a:=1/((n:ℝ)+1)) (b:=(n:ℝ)+1)
    (by positivity) (by rw [div_le_iff₀ (by positivity:0<(n:ℝ)+1)]; nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    p p0 lam hp hp2 hp0 hp0p hla heta hf hfm hcomp

end
end R245
#print axioms R245.heatWeightedEn_global_energy
