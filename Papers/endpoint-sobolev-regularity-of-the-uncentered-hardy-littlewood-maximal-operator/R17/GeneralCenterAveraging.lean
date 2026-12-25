import R17.GeneralAverageDerivative
namespace R17
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Convexity itself, not a ball surrogate, gives the moving endpoint. -/
lemma general_center_endpoint (L:GeneralBody d ρ δ)
    {b z:X d} (hb:b∈L.body) (hz:z∈L.body)
    {r t ε:ℝ} (hr:0<r) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r):
    (1-t*ε/r) • b+(t*ε/r) • z ∈ L.body:=by
  have ha:0≤t*ε/r:=div_nonneg (mul_nonneg ht he) hr.le
  have hab:t*ε/r≤1:=(div_le_iff₀ hr).mpr (by simpa using hle)
  exact L.convex_body hb hz (by linarith) ha (by ring)

theorem general_band_move_one_velocity (F:I→GeneralPair d B ρ δ)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {r t ε:ℝ}
    (hr:0<r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    (i:I) {x b w z:X d} (hb:b∈(F i).L.body) (hz:(F i).L.anchor+z∈(F i).L.body)
    (hm:generalFiniteBand F g J x=kernelAvg (F i).κ g (x-r • b) r):
    (intervalIntegral (fun l : ℝ=>kernelAvgDerivative (F i).κ g
        ((x-r • b)+l • velocity w (b-(F i).L.anchor) ε z) r (velocity w (b-(F i).L.anchor) ε z)) 0 t volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
  rw [←kernelAvg_move_FTC (F i).κ hg hS,←hm]
  apply sub_le_sub_right
  let z':=(1-t*ε/r) • b+(t*ε/r) • ((F i).L.anchor+z)
  have hz':z'∈(F i).L.body:=general_center_endpoint (F i).L hb hz hr ht he hle
  have H := generalFiniteBand_ge_value F hg.continuous hJ i (x+t • w) (p:=(r,z')) ⟨hrJ,hz'⟩
  have hCalc:r*(t*ε/r)=t*ε:=by field_simp [hr.ne']
  have hh : x+t • w-r • z'=(x-r • b)+t • velocity w (b-(F i).L.anchor) ε z:=by
    unfold z' velocity
    simp only [smul_add,smul_smul,hCalc]
    have heq:r*(1-t*ε/r)=r-t*ε:=by linarith [hCalc, mul_sub r 1 (t*ε/r)]
    rw [heq]
    module
  simpa only [pairValue,hh] using H

lemma kernelAvg_abs_le (k:GeneralDensity d B) {g:X d→ℝ} (hg:Continuous g)
    {T:ℝ} (hT:∀y,‖g y‖≤T) (c:X d) (r:ℝ):
    |kernelAvg k g c r|≤T:=by
  let μ:=densityLaw k
  letI:IsProbabilityMeasure μ:=densityLaw_probability k
  unfold kernelAvg
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hf:Integrable (fun u=>g (c+r • u)) μ:=
    (integrable_const T).mono' (hg.comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u=>hT _)
  simpa using integral_mono hf.norm (integrable_const T) (fun u=>hT (c+r • u))

/-- True bump probability over the actual interior anchor's ball. -/
theorem general_band_move_bump (F:I→GeneralPair d B ρ δ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J)
    {r t ε:ℝ} (hr:0<r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    (i:I) {x b w:X d} (hb:b∈(F i).L.body) (hρ:0<ρ)
    (hm:generalFiniteBand F g J x=kernelAvg (F i).κ g (x-r • b) r):
    (∫ z,normalizedBump ρ z*
      intervalIntegral (fun l:ℝ=>kernelAvgDerivative (F i).κ g
        ((x-r • b)+l • velocity w (b-(F i).L.anchor) ε z) r
        (velocity w (b-(F i).L.anchor) ε z)) 0 t volume ∂volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
  let k:=(F i).κ
  let b0:=b-(F i).L.anchor
  let c:=x-r • b
  let ν:=bumpLaw d ρ
  letI:IsProbabilityMeasure ν:=bumpLaw_probability hρ
  have H : (fun z:X d=>intervalIntegral (fun l : ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b0 ε z) r (velocity w b0 ε z)) 0 t volume) =
    fun z=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r:=by
    funext z
    exact (kernelAvg_move_FTC k hg hS c (velocity w b0 ε z) r t).symm
  obtain ⟨T,hT⟩:=hS.exists_bound_of_continuous hg.continuous
  have hAvg (y:X d):|kernelAvg k g y r|≤T:=kernelAvg_abs_le k hg.continuous hT y r
  have hC : Continuous (fun z:X d=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r):=by
    apply Continuous.sub _ continuous_const
    exact (kernelAvg_continuous k g hg.continuous).comp
      (show Continuous (fun z:X d=>(c+t • velocity w b0 ε z,r)) by unfold velocity;fun_prop)
  have hI : Integrable (fun z:X d=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r) ν:=by
    apply (integrable_const (2*T)).mono' hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hAvg (c+t • velocity w b0 ε z),hAvg c])
  have hmon:∀ᵐ z ∂ν,kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) hρ] with z hz
    have hmem:(F i).L.anchor+z∈(F i).L.body:=(F i).L.inner_ball (by
      rw [mem_closedBall,dist_eq_norm,add_comm,add_sub_cancel_right]
      exact (show ‖z‖<ρ by simpa using hz).le)
    rw [kernelAvg_move_FTC k hg hS]
    exact general_band_move_one_velocity F hg hS hJ hr hrJ ht he hle i hb hmem hm
  have hprob := integral_mono_ae hI (integrable_const _) hmon
  have H' : (∫z,intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b0 ε z) r (velocity w b0 ε z)) 0 t volume ∂ν)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
    rw [H]
    simpa [integral_const,measureReal_univ_eq_one] using hprob
  unfold ν at H'
  rw [bumpLaw_integral hρ] at H'
  exact H'
end
end R17
