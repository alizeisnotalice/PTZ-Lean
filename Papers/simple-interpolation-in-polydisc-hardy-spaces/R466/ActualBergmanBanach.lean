import R466.ActualBergmanNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

/-- Actual finite Bergman-norm separately analytic functions on the open disk.
Outside the open domain we choose zero extension solely for unique representatives. -/
def bergmanSubmodule (d:ℕ) (p:ℝ) [Fact (1≤p)]:Submodule ℂ ((Fin d→ℂ)→ℂ) where
  carrier:={f|PolydiscAnalytic f ∧ bergmanENorm d p f≠∞ ∧ ∀ z∉polydisc d 1,f z=0}
  zero_mem':=⟨PolydiscAnalytic.zero d,by rw [bergmanENorm_zero];exact ENNReal.zero_ne_top,fun z hz=>rfl⟩
  add_mem':=by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_,fun z hz=>by change f z+g z=0;rw [hf.2.2 z hz,hg.2.2 z hz,add_zero]⟩
    exact ne_of_lt ((bergmanENorm_add_le Fact.out f g (polydiscAnalytic_measurable_zero f hf.1 hf.2.2) (polydiscAnalytic_measurable_zero g hg.1 hg.2.2)).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf.2.1,lt_top_iff_ne_top.mpr hg.2.1⟩))
  smul_mem':=by
    intro a f hf
    refine ⟨hf.1.smul a,?_,fun z hz=>by change a•f z=0;rw [hf.2.2 z hz,smul_zero]⟩
    rw [bergmanENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.1

def BergmanSpace (d:ℕ) (p:ℝ) [Fact (1≤p)]:Type:=↥(bergmanSubmodule d p)

variable {d:ℕ} {p:ℝ} [Fact (1≤p)]
instance bergmanAddCommGroup:AddCommGroup (BergmanSpace d p):=
  inferInstanceAs (AddCommGroup ↥(bergmanSubmodule d p))
instance bergmanModule:Module ℂ (BergmanSpace d p):=
  inferInstanceAs (Module ℂ ↥(bergmanSubmodule d p))

def BergmanSpace.val (f:BergmanSpace d p):(Fin d→ℂ)→ℂ:=
  (show ↥(bergmanSubmodule d p) from f).val
theorem BergmanSpace.property (f:BergmanSpace d p):PolydiscAnalytic f.val ∧ bergmanENorm d p f.val≠∞ ∧
    ∀ z∉polydisc d 1,f.val z=0:=
  (show ↥(bergmanSubmodule d p) from f).property

def bergmanGroupNorm : AddGroupNorm (BergmanSpace d p) where
  toFun f:=(bergmanENorm d p f.val).toReal
  map_zero':=by change (bergmanENorm d p 0).toReal=0;rw [bergmanENorm_zero,ENNReal.toReal_zero]
  add_le':=by
    intro f g
    change (bergmanENorm d p (f.val+g.val)).toReal≤_
    have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.2.1,g.property.2.1⟩)
      (bergmanENorm_add_le Fact.out f.val g.val (polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2) (polydiscAnalytic_measurable_zero g.val g.property.1 g.property.2.2))
    rw [ENNReal.toReal_add f.property.2.1 g.property.2.1] at h
    exact h
  neg':=fun f=>by change (bergmanENorm d p (-f.val)).toReal=_;rw [bergmanENorm_neg]
  eq_zero_of_map_eq_zero':=by
    intro f hf
    have H:bergmanENorm d p f.val=0:=(ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right f.property.2.1
    change (show ↥(bergmanSubmodule d p) from f)=(0:↥(bergmanSubmodule d p))
    apply Subtype.ext
    funext z
    by_cases hz:z∈polydisc d 1
    · exact bergmanENorm_zero_eval Fact.out _ f.property.1 (polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2) H z hz
    · exact f.property.2.2 z hz

instance bergmanNormedGroup:NormedAddCommGroup (BergmanSpace d p):=
  bergmanGroupNorm.toNormedAddCommGroup

theorem bergmanNorm_def (f:BergmanSpace d p):‖f‖=(bergmanENorm d p f.val).toReal:=rfl
theorem bergmanNorm_ennreal (f:BergmanSpace d p):ENNReal.ofReal ‖f‖=bergmanENorm d p f.val:=
  ENNReal.ofReal_toReal f.property.2.1

instance bergmanNormedSpace:NormedSpace ℂ (BergmanSpace d p):=by
  constructor
  intro a f
  change (bergmanENorm d p (a•f.val)).toReal≤‖a‖*(bergmanENorm d p f.val).toReal
  rw [bergmanENorm_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]

theorem BergmanSpace.measurable (f:BergmanSpace d p):Measurable f.val:=
  polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2

theorem bergman_eval_real_bound (f:BergmanSpace d p) (z:Fin d→ℂ)
    (t:ℝ) (ht0:0≤t) (ht1:t<1) (ht:∀ j,‖z j‖≤t):
    ‖f.val z‖≤((((1-t)/2)^2)^d)⁻¹*‖f‖:=by
  have H:=disk_local_eval_bound (Fact.out : 1≤p) f.val f.property.1 f.measurable z t ht0 ht1 ht
  rw [←bergmanNorm_ennreal f,←ENNReal.ofReal_mul (by positivity)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H

/-- Actual evaluation is a continuous linear map for every node of the polydisc. -/
def bergmanEvaluation (z:Fin d→ℂ) (hz:z∈polydisc d 1):BergmanSpace d p→L[ℂ]ℂ:=by
  let L:BergmanSpace d p→ₗ[ℂ]ℂ:=
    { toFun:=fun f=>f.val z
      map_add':=fun f g=>rfl
      map_smul':=fun a f=>rfl }
  let t:=Classical.choose (polydisc_member_uniform_radius z hz)
  have ht0:0≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).1
  have ht1:t<1:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.1
  have ht:∀ j,‖z j‖≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.2
  exact L.mkContinuous ((((1-t)/2)^2)^d)⁻¹ (fun f=>bergman_eval_real_bound f z t ht0 ht1 ht)

theorem bergmanEvaluation_apply (z:Fin d→ℂ) (hz:z∈polydisc d 1) (f:BergmanSpace d p):
    bergmanEvaluation z hz f=f.val z:=rfl
theorem bergman_cauchy_uniform_on_small (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (r:ℝ) (hr:0≤r) (hr1:r<1) (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ m≥N,∀ n≥N,∀ z∈closedPolydisc d r,dist ((u m).val z) ((u n).val z)<ε:=by
  let K:ℝ:=((((1-r)/2)^2)^d)⁻¹
  have hK:0<K:=by
    have H:0<(1-r)/2:=by linarith
    dsimp [K]
    positivity
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu (ε/K) (div_pos hε hK)
  refine ⟨N,?_⟩
  intro m hm n hn z hz
  have H:=bergman_eval_real_bound (u m-u n) z r hr hr1 hz
  change ‖(u m).val z-(u n).val z‖≤K*‖u m-u n‖ at H
  rw [←dist_eq_norm,←dist_eq_norm] at H
  have H':K*dist (u m) (u n)<ε:=by
    have E:=hN m hm n hn
    have E':dist (u m) (u n)*K<ε:=(lt_div_iff₀ hK).mp E
    rwa [mul_comm] at E'
  exact H.trans_lt H'

theorem bergman_cauchy_pointwise (u:ℕ→BergmanSpace d p) (hu:CauchySeq u) (z:Fin d→ℂ):
    CauchySeq (fun n=>(u n).val z):=by
  by_cases hz:z∈polydisc d 1
  · obtain ⟨r,hr,hr1,hzr⟩:=polydisc_member_uniform_radius z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=bergman_cauchy_uniform_on_small u hu r hr hr1 ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn z hzr⟩
  · have H:∀ n,(u n).val z=0:=fun n=>(u n).property.2.2 z hz
    simp [H,cauchySeq_const]

theorem bergman_cauchy_locally_uniform (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z))):
    TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1):=by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  let r:ℝ:=(1+t)/2
  have hr:0≤r:=by unfold r;linarith
  have hr1:r<1:=by unfold r;linarith
  have hzr:z∈polydisc d r:=fun j=>lt_of_le_of_lt (ht j) (by unfold r;linarith)
  refine ⟨polydisc d r,mem_nhdsWithin_of_mem_nhds ((polydisc_isOpen d r).mem_nhds hzr),?_⟩
  obtain ⟨N,hN⟩:=bergman_cauchy_uniform_on_small u hu r hr hr1 (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy
  have hy':y∈closedPolydisc d r:=fun j=>(hy j).le
  have Hlim: Tendsto (fun m=>dist ((u m).val y) ((u n).val y)) atTop (nhds (dist (f y) ((u n).val y))):=
    (hf y).dist tendsto_const_nhds
  have Hbd:dist (f y) ((u n).val y)≤ε/2:=le_of_tendsto Hlim (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn y hy').le)
  exact lt_of_le_of_lt Hbd (by linarith)

theorem bergman_locally_uniform_analytic (u:ℕ→BergmanSpace d p) (f:(Fin d→ℂ)→ℂ)
    (hf:TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1)):
    PolydiscAnalytic f:=by
  refine ⟨hf.continuousOn (Eventually.of_forall (fun n=>(u n).property.1.1)),?_⟩
  intro z hz j
  let g:ℂ→Fin d→ℂ:=fun w=>Function.update z j w
  have hg:MapsTo g (ball 0 1) (polydisc d 1):=by
    intro w hw i
    have hw':‖w‖<1:=by simpa [dist_zero_right] using hw
    by_cases h:i=j
    · subst i
      simpa only [g,Function.update_self] using hw'
    · simpa only [g,Function.update_of_ne h] using hz i
  exact (hf.comp g hg (polydisc_update_continuous z j).continuousOn).differentiableOn
    (Eventually.of_forall (fun n=>(u n).property.1.2 z hz j)) isOpen_ball

theorem bergman_cauchy_limit_norm (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z)))
    (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ n≥N,bergmanENorm d p ((u n).val-f)≤ENNReal.ofReal ε:=by
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N,?_⟩
  intro n hn
  have Hmeas:∀ m:ℕ,AEStronglyMeasurable
      (fun ξ:Fin d→ℂ=>(u n).val ξ-(u m).val ξ) (bergmanDiskMeasure d):=
    fun m=>((u n).measurable.sub (u m).measurable).aestronglyMeasurable
  have Hlim:∀ᵐ ξ:Fin d→ℂ ∂bergmanDiskMeasure d,Tendsto
      (fun m:ℕ=>(u n).val ξ-(u m).val ξ) atTop (nhds ((u n).val ξ-f ξ)) :=
    ae_of_all _ (fun ξ=>tendsto_const_nhds.sub (hf _))
  have H:=Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) Hmeas _ Hlim
  apply H.trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb:bergmanENorm d p ((u n).val-(u m).val)≤ENNReal.ofReal ε:=by
    rw [←show (u n-u m).val=(u n).val-(u m).val from rfl,←bergmanNorm_ennreal]
    exact ENNReal.ofReal_le_ofReal (by rw [←dist_eq_norm];exact (hN n hn m hm).le)
  exact hb

/-- Actual completeness of the Bergman area norm (for p≥1), via the true
Cauchy formula, locally uniform holomorphic limits, and Fatou. -/
instance bergmanCompleteSpace:CompleteSpace (BergmanSpace d p):=by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have H:∀ z:Fin d→ℂ,∃ a:ℂ,Tendsto (fun n=>(u n).val z) atTop (nhds a):=
    fun z=>cauchySeq_tendsto_of_complete (bergman_cauchy_pointwise u hu z)
  choose f hf using H
  have hfA:PolydiscAnalytic f:=bergman_locally_uniform_analytic u f (bergman_cauchy_locally_uniform u hu f hf)
  have hfZero:∀ z∉polydisc d 1,f z=0:=by
    intro z hz
    have H0:Tendsto (fun n=>(u n).val z) atTop (nhds (0:ℂ)):=tendsto_nhds_of_eventually_eq
      (Eventually.of_forall (fun n=>(u n).property.2.2 z hz))
    exact tendsto_nhds_unique (hf z) H0
  obtain ⟨N,hN⟩:=bergman_cauchy_limit_norm u hu f hf 1 (by norm_num)
  have hdiff:bergmanENorm d p ((u N).val-f)≠∞:=ne_of_lt ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hdiffA:PolydiscAnalytic ((u N).val-f):=by
    simpa only [sub_eq_add_neg] using (u N).property.1.add hfA.neg
  have hfFin:bergmanENorm d p f≠∞:=by
    have H:=bergmanENorm_add_le (Fact.out : 1≤p) (u N).val (-((u N).val-f)) (u N).measurable ((u N).measurable.sub (polydiscAnalytic_measurable_zero f hfA hfZero)).neg
    rw [show (u N).val+-((u N).val-f)=f by abel,bergmanENorm_neg] at H
    exact ne_of_lt (H.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (u N).property.2.1,lt_top_iff_ne_top.mpr hdiff⟩))
  let F:BergmanSpace d p:= (show ↥(bergmanSubmodule d p) from ⟨f,hfA,hfFin,hfZero⟩)
  refine ⟨F,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨M,hM⟩:=bergman_cauchy_limit_norm u hu f hf (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [dist_eq_norm,bergmanNorm_def]
  change (bergmanENorm d p ((u n).val-f)).toReal<ε
  have Hb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM n hn)
  rw [ENNReal.toReal_ofReal (by linarith : 0≤ε/2)] at Hb
  linarith
end
end R466
