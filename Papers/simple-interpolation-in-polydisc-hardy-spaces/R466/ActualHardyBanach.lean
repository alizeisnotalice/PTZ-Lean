import R466.ActualHardyNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem PolydiscAnalytic.zero (d:ℕ):PolydiscAnalytic (0:(Fin d→ℂ)→ℂ):=
  ⟨continuousOn_const,fun z hz j=>differentiableOn_const _⟩

theorem PolydiscAnalytic.add {d:ℕ} {f g:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f) (hg:PolydiscAnalytic g):PolydiscAnalytic (f+g):=
  ⟨hf.1.add hg.1,fun z hz j=>(hf.2 z hz j).add (hg.2 z hz j)⟩
theorem PolydiscAnalytic.smul {d:ℕ} {f:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f) (a:ℂ):PolydiscAnalytic (a•f):=
  ⟨hf.1.const_smul a,fun z hz j=>(hf.2 z hz j).const_smul a⟩
theorem PolydiscAnalytic.neg {d:ℕ} {f:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f):PolydiscAnalytic (-f):=
  ⟨hf.1.neg,fun z hz j=>(hf.2 z hz j).neg⟩

theorem hardyENorm_smul {d:ℕ} (p:ℝ) (a:ℂ) (f:(Fin d→ℂ)→ℂ):
    hardyENorm d p (a•f)=ENNReal.ofReal ‖a‖*hardyENorm d p f:=by
  unfold hardyENorm
  rw [ENNReal.mul_iSup]
  congr 1
  funext R
  rw [ofReal_norm_eq_enorm]
  exact eLpNorm_const_smul a (fun ξ=>f (radialPoint R.val ξ)) _ _

/-- Actual finite Hardy-norm separately analytic functions on the open disk.
Outside the open domain we choose zero extension solely for unique representatives. -/
def hardySubmodule (d:ℕ) (p:ℝ) [Fact (1≤p)]:Submodule ℂ ((Fin d→ℂ)→ℂ) where
  carrier:={f|PolydiscAnalytic f ∧ hardyENorm d p f≠∞ ∧ ∀ z∉polydisc d 1,f z=0}
  zero_mem':=⟨PolydiscAnalytic.zero d,by rw [hardyENorm_zero];exact ENNReal.zero_ne_top,fun z hz=>rfl⟩
  add_mem':=by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_,fun z hz=>by change f z+g z=0;rw [hf.2.2 z hz,hg.2.2 z hz,add_zero]⟩
    exact ne_of_lt ((hardyENorm_add_le Fact.out f g hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf.2.1,lt_top_iff_ne_top.mpr hg.2.1⟩))
  smul_mem':=by
    intro a f hf
    refine ⟨hf.1.smul a,?_,fun z hz=>by change a•f z=0;rw [hf.2.2 z hz,smul_zero]⟩
    rw [hardyENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.1

def HardySpace (d:ℕ) (p:ℝ) [Fact (1≤p)]:Type:=↥(hardySubmodule d p)

variable {d:ℕ} {p:ℝ} [Fact (1≤p)]
instance hardyAddCommGroup:AddCommGroup (HardySpace d p):=
  inferInstanceAs (AddCommGroup ↥(hardySubmodule d p))
instance hardyModule:Module ℂ (HardySpace d p):=
  inferInstanceAs (Module ℂ ↥(hardySubmodule d p))

def HardySpace.val (f:HardySpace d p):(Fin d→ℂ)→ℂ:=
  (show ↥(hardySubmodule d p) from f).val
theorem HardySpace.property (f:HardySpace d p):PolydiscAnalytic f.val ∧ hardyENorm d p f.val≠∞ ∧
    ∀ z∉polydisc d 1,f.val z=0:=
  (show ↥(hardySubmodule d p) from f).property

def hardyGroupNorm : AddGroupNorm (HardySpace d p) where
  toFun f:=(hardyENorm d p f.val).toReal
  map_zero':=by change (hardyENorm d p 0).toReal=0;rw [hardyENorm_zero,ENNReal.toReal_zero]
  add_le':=by
    intro f g
    change (hardyENorm d p (f.val+g.val)).toReal≤_
    have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.2.1,g.property.2.1⟩)
      (hardyENorm_add_le Fact.out f.val g.val f.property.1 g.property.1)
    rw [ENNReal.toReal_add f.property.2.1 g.property.2.1] at h
    exact h
  neg':=fun f=>by change (hardyENorm d p (-f.val)).toReal=_;rw [hardyENorm_neg]
  eq_zero_of_map_eq_zero':=by
    intro f hf
    have H:hardyENorm d p f.val=0:=(ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right f.property.2.1
    change (show ↥(hardySubmodule d p) from f)=(0:↥(hardySubmodule d p))
    apply Subtype.ext
    funext z
    by_cases hz:z∈polydisc d 1
    · exact hardyENorm_zero_eval Fact.out _ f.property.1 H z hz
    · exact f.property.2.2 z hz

instance hardyNormedGroup:NormedAddCommGroup (HardySpace d p):=
  hardyGroupNorm.toNormedAddCommGroup

theorem hardyNorm_def (f:HardySpace d p):‖f‖=(hardyENorm d p f.val).toReal:=rfl
theorem hardyNorm_ennreal (f:HardySpace d p):ENNReal.ofReal ‖f‖=hardyENorm d p f.val:=
  ENNReal.ofReal_toReal f.property.2.1

instance hardyNormedSpace:NormedSpace ℂ (HardySpace d p):=by
  constructor
  intro a f
  change (hardyENorm d p (a•f.val)).toReal≤‖a‖*(hardyENorm d p f.val).toReal
  rw [hardyENorm_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]

theorem hardy_eval_real_bound (f:HardySpace d p) (R:HardyRadius) (z:Fin d→ℂ)
    (t:ℝ) (ht:∀ j,‖z j‖≤t) (htR:t<R.val):
    ‖f.val z‖≤(1/(1-t/R.val))^d*‖f‖:=by
  have H:=hardy_eval_bound (Fact.out : 1≤p) f.val f.property.1 R z t ht htR
  rw [←hardyNorm_ennreal f,←ENNReal.ofReal_mul (pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one R.2.1).mpr htR.le))) _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one R.2.1).mpr htR.le))) _) (norm_nonneg _))).mp H

/-- Actual evaluation is a continuous linear map for every node of the polydisc. -/
def hardyEvaluation (z:Fin d→ℂ) (hz:z∈polydisc d 1):HardySpace d p→L[ℂ]ℂ:=by
  let L:HardySpace d p→ₗ[ℂ]ℂ:=
    { toFun:=fun f=>f.val z
      map_add':=fun f g=>rfl
      map_smul':=fun a f=>rfl }
  let t:=Classical.choose (polydisc_member_uniform_radius z hz)
  have ht0:0≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).1
  have ht1:t<1:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.1
  have ht:∀ j,‖z j‖≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.2
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  exact L.mkContinuous ((1/(1-t/R.val))^d) (fun f=>hardy_eval_real_bound f R z t ht (by change t<(1+t)/2;linarith))

theorem hardyEvaluation_apply (z:Fin d→ℂ) (hz:z∈polydisc d 1) (f:HardySpace d p):
    hardyEvaluation z hz f=f.val z:=rfl
theorem polydisc_isOpen (d:ℕ) (r:ℝ):IsOpen (polydisc d r):=by
  have H:polydisc d r=⋂ j∈(Finset.univ:Finset (Fin d)),{z:Fin d→ℂ|‖z j‖<r}:=by ext z;simp [polydisc]
  rw [H]
  exact isOpen_biInter_finset (fun j _=>isOpen_lt ((continuous_apply j).norm) continuous_const)

theorem polydisc_update_continuous (z:Fin d→ℂ) (j:Fin d):
    Continuous (fun w:ℂ=>Function.update z j w):=by
  apply continuous_pi
  intro i
  by_cases h:i=j
  · subst i
    simpa only [Function.update_self] using (continuous_id : Continuous (id:ℂ→ℂ))
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _:ℂ=>z i))

theorem hardy_cauchy_uniform_on_small (u:ℕ→HardySpace d p) (hu:CauchySeq u)
    (r:ℝ) (hr:0≤r) (hr1:r<1) (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ m≥N,∀ n≥N,∀ z∈closedPolydisc d r,dist ((u m).val z) ((u n).val z)<ε:=by
  let R:HardyRadius:=⟨(1+r)/2,by constructor<;>linarith⟩
  have hrR:r<R.val:=by change r<(1+r)/2;linarith
  let K:ℝ:=(1/(1-r/R.val))^d
  have hK:0<K:=pow_pos (one_div_pos.mpr (sub_pos.mpr ((div_lt_one R.2.1).mpr hrR))) _
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu (ε/K) (div_pos hε hK)
  refine ⟨N,?_⟩
  intro m hm n hn z hz
  have H:=hardy_eval_real_bound (u m-u n) R z r hz hrR
  change ‖(u m).val z-(u n).val z‖≤K*‖u m-u n‖ at H
  rw [←dist_eq_norm,←dist_eq_norm] at H
  have H':K*dist (u m) (u n)<ε:=by
    have E:=hN m hm n hn
    have E':dist (u m) (u n)*K<ε:=(lt_div_iff₀ hK).mp E
    rwa [mul_comm] at E'
  exact H.trans_lt H'

theorem hardy_cauchy_pointwise (u:ℕ→HardySpace d p) (hu:CauchySeq u) (z:Fin d→ℂ):
    CauchySeq (fun n=>(u n).val z):=by
  by_cases hz:z∈polydisc d 1
  · obtain ⟨r,hr,hr1,hzr⟩:=polydisc_member_uniform_radius z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hardy_cauchy_uniform_on_small u hu r hr hr1 ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn z hzr⟩
  · have H:∀ n,(u n).val z=0:=fun n=>(u n).property.2.2 z hz
    simp [H,cauchySeq_const]

theorem hardy_cauchy_locally_uniform (u:ℕ→HardySpace d p) (hu:CauchySeq u)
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
  obtain ⟨N,hN⟩:=hardy_cauchy_uniform_on_small u hu r hr hr1 (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy
  have hy':y∈closedPolydisc d r:=fun j=>(hy j).le
  have Hlim: Tendsto (fun m=>dist ((u m).val y) ((u n).val y)) atTop (nhds (dist (f y) ((u n).val y))):=
    (hf y).dist tendsto_const_nhds
  have Hbd:dist (f y) ((u n).val y)≤ε/2:=le_of_tendsto Hlim (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn y hy').le)
  exact lt_of_le_of_lt Hbd (by linarith)

theorem hardy_locally_uniform_analytic (u:ℕ→HardySpace d p) (f:(Fin d→ℂ)→ℂ)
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

theorem hardy_cauchy_limit_norm (u:ℕ→HardySpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z)))
    (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ n≥N,hardyENorm d p ((u n).val-f)≤ENNReal.ofReal ε:=by
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N,?_⟩
  intro n hn
  apply iSup_le
  intro R
  have Hmeas:∀ m:ℕ,AEStronglyMeasurable
      (fun ξ:Fin d→Torus1=>(u n).val (radialPoint R.val ξ)-(u m).val (radialPoint R.val ξ)) (torusMeasure d):=
    fun m=>((radialFunction_continuous (u n).val (u n).property.1 _ R.2.1.le R.2.2).sub
      (radialFunction_continuous (u m).val (u m).property.1 _ R.2.1.le R.2.2)).aestronglyMeasurable
  have Hlim:∀ᵐ ξ:Fin d→Torus1 ∂torusMeasure d,Tendsto
      (fun m:ℕ=>(u n).val (radialPoint R.val ξ)-(u m).val (radialPoint R.val ξ))
      atTop (nhds ((u n).val (radialPoint R.val ξ)-f (radialPoint R.val ξ))) :=
    ae_of_all _ (fun ξ=>tendsto_const_nhds.sub (hf _))
  have H:=Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) Hmeas _ Hlim
  apply H.trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb:hardyENorm d p ((u n).val-(u m).val)≤ENNReal.ofReal ε:=by
    rw [←show (u n-u m).val=(u n).val-(u m).val from rfl,←hardyNorm_ennreal]
    exact ENNReal.ofReal_le_ofReal (by rw [←dist_eq_norm];exact (hN n hn m hm).le)
  exact (radial_eLpNorm_le p ((u n).val-(u m).val) R).trans hb

/-- Actual completeness of the Hardy radial norm (for p≥1), via the true
Cauchy formula, locally uniform holomorphic limits, and Fatou. -/
instance hardyCompleteSpace:CompleteSpace (HardySpace d p):=by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have H:∀ z:Fin d→ℂ,∃ a:ℂ,Tendsto (fun n=>(u n).val z) atTop (nhds a):=
    fun z=>cauchySeq_tendsto_of_complete (hardy_cauchy_pointwise u hu z)
  choose f hf using H
  have hfA:PolydiscAnalytic f:=hardy_locally_uniform_analytic u f (hardy_cauchy_locally_uniform u hu f hf)
  have hfZero:∀ z∉polydisc d 1,f z=0:=by
    intro z hz
    have H0:Tendsto (fun n=>(u n).val z) atTop (nhds (0:ℂ)):=tendsto_nhds_of_eventually_eq
      (Eventually.of_forall (fun n=>(u n).property.2.2 z hz))
    exact tendsto_nhds_unique (hf z) H0
  obtain ⟨N,hN⟩:=hardy_cauchy_limit_norm u hu f hf 1 (by norm_num)
  have hdiff:hardyENorm d p ((u N).val-f)≠∞:=ne_of_lt ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hdiffA:PolydiscAnalytic ((u N).val-f):=by
    simpa only [sub_eq_add_neg] using (u N).property.1.add hfA.neg
  have hfFin:hardyENorm d p f≠∞:=by
    have H:=hardyENorm_add_le (Fact.out : 1≤p) (u N).val (-((u N).val-f)) (u N).property.1 hdiffA.neg
    rw [show (u N).val+-((u N).val-f)=f by abel,hardyENorm_neg] at H
    exact ne_of_lt (H.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (u N).property.2.1,lt_top_iff_ne_top.mpr hdiff⟩))
  let F:HardySpace d p:= (show ↥(hardySubmodule d p) from ⟨f,hfA,hfFin,hfZero⟩)
  refine ⟨F,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨M,hM⟩:=hardy_cauchy_limit_norm u hu f hf (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [dist_eq_norm,hardyNorm_def]
  change (hardyENorm d p ((u n).val-f)).toReal<ε
  have Hb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM n hn)
  rw [ENNReal.toReal_ofReal (by linarith : 0≤ε/2)] at Hb
  linarith
end
end R466
