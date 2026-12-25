import R17.ActualEndpoint
import R17.MaximumAssembly
import R17.CenterBumpLaw

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The exact source's inward-normal segment threshold. Unlike the
smaller cutoff sufficient in the ball case, the general-body segment
hypothesis is retained at the original sqrt(d) value. -/
def generalEta (d:ℕ):ℝ:=1/(256*(d:ℝ)*Real.sqrt d)

/-- Literal averaging density; measurable everywhere bounded
representatives will later be obtained from a.e. bounded source data. -/
structure GeneralDensity (d:ℕ) (B:ℝ) where
  density:X d→ℝ
  measurable_density:Measurable density
  nonnegative:∀x,0≤density x
  bounded:∀x,density x≤B
  integrable_density:Integrable density volume
  mass:(∫x,density x ∂volume)=1
  supported:Function.support density⊆closedBall 0 1

/-- Genuine source convex bodies: a compact convex nonempty L, literal
interior ball of the fixed radius, unique supporting inward normal on
the frontier and the actual uniform backward segment condition. -/
structure GeneralBody (d:ℕ) (ρ δ:ℝ) where
  body:Set (X d)
  compact_body:IsCompact body
  convex_body:Convex ℝ body
  bounded_body:body⊆closedBall 0 1
  anchor:X d
  inner_ball:closedBall anchor ρ⊆body
  normal:X d→X d
  normal_unique:∀b∈frontier body,∀v:X d,‖v‖=1→
      (∀z∈body,0 ≤ @inner ℝ _ _ v (z-b))→v=normal b
  segment:∀b∈frontier body,∀w:X d,‖w‖=1→
      @inner ℝ _ _ (normal b) w≤ -generalEta d→∀t∈Set.Icc 0 δ,b-t • w∈body

structure GeneralPair (d:ℕ) (B ρ δ:ℝ) where
  L:GeneralBody d ρ δ
  κ:GeneralDensity d B

def densityLaw {B:ℝ} (κ:GeneralDensity d B):Measure (X d):=
  volume.withDensity (fun z=>ENNReal.ofReal (κ.density z))

lemma densityLaw_probability {B:ℝ} (κ:GeneralDensity d B):IsProbabilityMeasure (densityLaw κ):=by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal κ.integrable_density (Eventually.of_forall κ.nonnegative),κ.mass]
  norm_num

lemma densityLaw_ae_support {B:ℝ} (κ:GeneralDensity d B):
    ∀ᵐ z∂densityLaw κ,z∈closedBall (0:X d) 1:=by
  rw [ae_iff]
  change densityLaw κ (closedBall (0:X d) 1)ᶜ=0
  rw [densityLaw,withDensity_apply _ measurableSet_closedBall.compl]
  apply (lintegral_eq_zero_iff κ.measurable_density.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
  have h:κ.density z=0:=by by_contra hn;exact hz (κ.supported hn)
  simp [h]

lemma densityLaw_integral {B:ℝ} (κ:GeneralDensity d B) (f:X d→ℝ):
    (∫z,f z ∂densityLaw κ)=∫z,κ.density z*f z ∂volume:=by
  let h:X d→ℝ≥0:=fun z=>(κ.density z).toNNReal
  have hm:Measurable h:=κ.measurable_density.real_toNNReal
  have he:(fun z:X d=>ENNReal.ofReal (κ.density z))=(fun z=>(h z:ℝ≥0∞)):=rfl
  rw [densityLaw,he,integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change (h z:ℝ)*f z=_
  simp [h,Real.coe_toNNReal,κ.nonnegative z]

def kernelAvg {B:ℝ} (κ:GeneralDensity d B) (g:X d→ℝ) (c:X d) (r:ℝ):ℝ:=
  ∫u,g (c+r • u) ∂densityLaw κ

lemma kernelAvg_continuous {B:ℝ} (κ:GeneralDensity d B) (g:X d→ℝ) (hg:Continuous g):
    Continuous (fun p:X d×ℝ=>kernelAvg κ g p.1 p.2):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  unfold kernelAvg
  change Continuous (fun p:X d×ℝ=>∫u,g (p.1+p.2 • u) ∂μ)
  rw [←he]
  apply continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun p:X d×ℝ=>fun u:X d=>g (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
  dsimp [Function.uncurry]
  fun_prop

lemma kernelAvg_lipschitz {B:ℝ} (κ:GeneralDensity d B) {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (r:ℝ):
    LipschitzWith K (fun c=>kernelAvg κ g c r):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  have hI:∀c:X d,Integrable (fun u=>g (c+r • u)) μ:=by
    intro c
    rw [←he]
    exact (hg.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫u,g (x+r • u) ∂μ)-(∫u,g (y+r • u) ∂μ)|≤_
  rw [←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:=integral_mono ((hI x).sub (hI y)).norm (integrable_const ((K:ℝ)*dist x y))
    (fun z=>by simpa [Real.dist_eq,Real.norm_eq_abs,dist_add_right] using hg.dist_le_mul (x+r • z) (y+r • z))
  simpa using H

def pairParam {ρ δ:ℝ} (L:GeneralBody d ρ δ) (J:Set ℝ):Set (ℝ×X d):=J×ˢL.body

def pairValue {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (g:X d→ℝ) (x:X d) (p:ℝ×X d):ℝ:=
  kernelAvg F.κ g (x-p.1 • p.2) p.1

def pairBand {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (g:X d→ℝ) (J:Set ℝ) (x:X d):ℝ:=
  sSup (pairValue F g x '' pairParam F.L J)

lemma generalBody_nonempty {ρ δ:ℝ} (L:GeneralBody d ρ δ) (hρ:0≤ρ):L.body.Nonempty:=
  ⟨L.anchor,L.inner_ball (by simpa using hρ)⟩

lemma pairValue_continuous {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) {g:X d→ℝ} (hg:Continuous g) (x:X d):
    Continuous (pairValue F g x):=(kernelAvg_continuous F.κ g hg).comp
      (show Continuous (fun p:ℝ×X d=>(x-p.1 • p.2,p.1)) by fun_prop)

lemma pairBand_ge_value {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) {g:X d→ℝ} (hg:Continuous g)
    {J:Set ℝ} (hJ:IsCompact J) (x:X d) {p:ℝ×X d} (hp:p∈pairParam F.L J):
    pairValue F g x p ≤ pairBand F g J x:=by
  apply le_csSup
  · exact (hJ.prod F.L.compact_body).bddAbove_image (pairValue_continuous F hg x).continuousOn
  · exact ⟨p,hp,rfl⟩

lemma pairBand_exists_maximizer {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    ∃p∈pairParam F.L J,pairBand F g J x=pairValue F g x p:=by
  have hP:(pairParam F.L J).Nonempty:=hJn.prod (generalBody_nonempty F.L hρ)
  obtain ⟨p,hp,hmax⟩:=(hJ.prod F.L.compact_body).exists_isMaxOn hP (pairValue_continuous F hg x).continuousOn
  refine ⟨p,hp,le_antisymm ?_ (pairBand_ge_value F hg hJ x hp)⟩
  apply csSup_le (hP.image _)
  rintro t ⟨q,hq,rfl⟩
  exact hmax hq

lemma pairBand_lipschitz {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty):
    LipschitzWith K (pairBand F g J):=by
  have H:∀x y:X d,pairBand F g J x-pairBand F g J y≤(K:ℝ)*dist x y:=by
    intro x y
    obtain ⟨p,hp,he⟩:=pairBand_exists_maximizer F hρ hg.continuous hJ hJn x
    have hY:=pairBand_ge_value F hg.continuous hJ y hp
    have hL:|pairValue F g x p-pairValue F g y p|≤(K:ℝ)*dist x y:=by
      simpa [pairValue,Real.dist_eq,dist_sub_right] using
        (kernelAvg_lipschitz F.κ hg p.1).dist_le_mul (x-p.1 • p.2) (y-p.1 • p.2)
    linarith [he,(le_abs_self _).trans hL]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_le.mpr
  have H':=H y x
  rw [dist_comm y x] at H'
  exact ⟨by linarith [H'],H x y⟩

variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

def generalFiniteBand {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (g:X d→ℝ) (J:Set ℝ):X d→ℝ:=
  finiteMaximum univ (fun i=>pairBand (F i) g J)

lemma generalFiniteBand_ge_value {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (i:I) (x:X d)
    {p:ℝ×X d} (hp:p∈pairParam (F i).L J):
    pairValue (F i) g x p ≤ generalFiniteBand F g J x:=
  (pairBand_ge_value _ hg hJ x hp).trans (finiteMaximum_ge (fun j=>pairBand (F j) g J) x (mem_univ i))

lemma generalFiniteBand_exists_maximizer {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    ∃i:I,∃p∈pairParam (F i).L J,generalFiniteBand F g J x=pairValue (F i) g x p:=by
  obtain ⟨i,_,he⟩:=finiteMaximum_exists_active Finset.univ_nonempty (fun i=>pairBand (F i) g J) x
  obtain ⟨p,hp,he'⟩:=pairBand_exists_maximizer (F i) hρ hg hJ hJn x
  exact ⟨i,p,hp,he.trans he'⟩

lemma generalFiniteBand_lipschitz {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty):
    LipschitzWith K (generalFiniteBand F g J):=
  finiteMaximum_lipschitz Finset.univ_nonempty (fun i _=>pairBand_lipschitz (F i) hρ hg hJ hJn)

end
end R17
