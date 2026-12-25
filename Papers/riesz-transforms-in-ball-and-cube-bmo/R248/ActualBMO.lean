import R248.ActualRieszCore

/-! True normalized oscillation on Euclidean balls and axis-parallel
cubes, first on actual bounded Lebesgue L² inputs. The latter is the
compact truncation class used in the source proof; the extension to all
bounded functions modulo constants must be justified separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

inductive GeometricBasis | ball | cube deriving DecidableEq
inductive OscExponent | one | two deriving DecidableEq

def geometricRegion {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):Set (Space d):=
  match b with
  | .ball=>Metric.closedBall c r
  | .cube=>{x|∀ j:Fin d,|x j-c j| ≤ r}

theorem geometricRegion_closed {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):
    IsClosed (geometricRegion b c r):=by
  cases b with
  | ball=>exact Metric.isClosed_closedBall
  | cube=>
    have he:geometricRegion GeometricBasis.cube c r=⋂ j:Fin d,{x:Space d| |x j-c j| ≤ r}:=by
      ext x;simp [geometricRegion]
    rw [he];apply isClosed_iInter;intro j
    exact isClosed_le ((EuclideanSpace.proj j).continuous.sub continuous_const).abs continuous_const

theorem geometricRegion_contains_ball {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):
    Metric.ball c r⊆geometricRegion b c r:=by
  cases b with
  | ball=>exact Metric.ball_subset_closedBall
  | cube=>
    intro x hx j
    have hh:‖x-c‖<r:=by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hj:‖(x-c) j‖ ≤ ‖x-c‖:=PiLp.norm_apply_le _ _
    exact (by simpa [Real.norm_eq_abs,PiLp.sub_apply] using hj.trans hh.le)

theorem geometricRegion_bounded {d:ℕ} (b:GeometricBasis) (c:Space d) {r:ℝ} (hr:0 ≤ r):
    geometricRegion b c r⊆Metric.closedBall c (r*Real.sqrt d):=by
  cases b with
  | ball=>
    -- For d=0 the space is trivial; otherwise sqrt d≥1.
    cases d with
    | zero=>intro x hx;have he:x=c:=Subsingleton.elim _ _;rw [he];simp [Metric.mem_closedBall,hr]
    | succ d=>
      apply Metric.closedBall_subset_closedBall
      have h:1 ≤ Real.sqrt (d+1:ℕ):=by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        norm_num
      exact le_mul_of_one_le_right hr h
  | cube=>
    intro x hx
    change dist x c ≤ r*Real.sqrt d
    rw [dist_eq_norm,EuclideanSpace.norm_eq]
    have hh:(∑ j:Fin d,‖(x-c) j‖^2) ≤ r^2*(d:ℝ):=by
      calc
        _ ≤ ∑ j:Fin d,r^2:=Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (norm_nonneg _) (by
          simpa [Real.norm_eq_abs,PiLp.sub_apply] using hx j) 2
        _=_:=by simp [mul_comm]
    calc
      _ ≤ Real.sqrt (r^2*(d:ℝ)):=Real.sqrt_le_sqrt hh
      _=r*Real.sqrt d:=by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem region_volume_pos_finite {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ) (hr:0 < r):
    0 < volume (geometricRegion b c r) ∧ volume (geometricRegion b c r)<∞:=by
  exact ⟨(measure_ball_pos volume c hr).trans_le (measure_mono (geometricRegion_contains_ball b c r)),
    (measure_mono (geometricRegion_bounded b c hr.le)).trans_lt ((isCompact_closedBall (x:=c) (r:=r*Real.sqrt d)).measure_lt_top)⟩

def regionVolume {d:ℕ} (S:Set (Space d)):ℝ:=(volume S).toReal

def localMean {d:ℕ} (S:Set (Space d)) (g:L2Space d):ℂ:=
  ((regionVolume S)⁻¹:ℝ) • ∫ x in S,g x

def centeredCoord {d:ℕ} (S:Set (Space d)) (g:L2Space d) (x:Space d):ℂ:=
  g x-localMean S g

def oscillationSq {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (g:ι → L2Space d) (x:Space d):ℝ:=
  ∑ i,‖centeredCoord S (g i) x‖^2

def localOscillation {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d)) (g:ι → L2Space d):ℝ:=
  match p with
  | .one=>(regionVolume S)⁻¹ * ∫ x in S,Real.sqrt (oscillationSq S g x)
  | .two=>Real.sqrt ((regionVolume S)⁻¹ * ∫ x in S,oscillationSq S g x)

theorem oscillationSq_nonneg {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (g:ι → L2Space d) (x:Space d):
    0 ≤ oscillationSq S g x:=Finset.sum_nonneg fun i _=>sq_nonneg _

theorem localOscillation_nonneg {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d)) (g:ι → L2Space d):
    0 ≤ localOscillation p S g:=by
  cases p with
  | one=>exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _=>Real.sqrt_nonneg _)
  | two=>exact Real.sqrt_nonneg _

theorem centeredCoord_memLp_restrict {d:ℕ} (S:Set (Space d)) (hS:volume S<∞) (g:L2Space d):
    MemLp (centeredCoord S g) 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  exact ((Lp.memLp g).restrict S).sub (memLp_const _)

theorem centeredCoord_integrable_restrict {d:ℕ} (S:Set (Space d)) (hS:volume S<∞) (g:L2Space d):
    Integrable (centeredCoord S g) (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  exact (centeredCoord_memLp_restrict S hS g).integrable (by norm_num)

theorem centeredCoord_mean_zero {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (g:L2Space d):
    ∫ x in S,centeredCoord S g x=0:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hI:Integrable (g:Space d → ℂ) (volume.restrict S):=((Lp.memLp g).restrict S).integrable (by norm_num)
  unfold centeredCoord
  rw [integral_sub hI (integrable_const _),integral_const]
  rw [Measure.real,Measure.restrict_apply_univ]
  change (∫ x in S,g x)-(regionVolume S • localMean S g)=0
  have hv:regionVolume S≠0:=(ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [localMean,smul_smul,mul_inv_cancel₀ hv,one_smul,sub_self]

theorem oscillationSq_integrable {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (hS:volume S<∞) (g:ι → L2Space d):
    Integrable (oscillationSq S g) (volume.restrict S):=by
  unfold oscillationSq
  apply integrable_finset_sum
  intro i hi
  exact (centeredCoord_memLp_restrict S hS (g i)).integrable_norm_pow (by norm_num:2≠0)

theorem oscillationRoot_integrable {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (hS:volume S<∞) (g:ι → L2Space d):
    Integrable (fun x=>Real.sqrt (oscillationSq S g x)) (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  have hE:=oscillationSq_integrable S hS g
  apply (hE.add (integrable_const (1:ℝ))).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (oscillationSq S g x)≤oscillationSq S g x+1
  have H:=Real.sq_sqrt (oscillationSq_nonneg S g x)
  nlinarith [sq_nonneg (Real.sqrt (oscillationSq S g x)-1)]

theorem finite_local_coordinate_le {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d))
    (hS:volume S<∞) (g:ι → L2Space d) (i:ι):
    localOscillation p S (fun _ : Fin 1=>g i) ≤ localOscillation p S g:=by
  have hpoint:∀ x,oscillationSq S (fun _ :Fin 1=>g i) x ≤ oscillationSq S g x:=by
    intro x
    simp only [oscillationSq,Fin.sum_univ_one]
    exact Finset.single_le_sum (f:=fun j=>‖centeredCoord S (g j) x‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  cases p with
  | one=>
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact integral_mono (oscillationRoot_integrable S hS _) (oscillationRoot_integrable S hS _)
      (fun x=>Real.sqrt_le_sqrt (hpoint x))
  | two=>
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact integral_mono (oscillationSq_integrable S hS _) (oscillationSq_integrable S hS _) hpoint

def boundedL2Inputs (d:ℕ):Set (L2Space d):={f|∀ᵐ x ∂volume,‖f x‖ ≤ 1}

def truncatedRieszNorm {d:ℕ} (b:GeometricBasis) (p:OscExponent) (j:Fin d):ℝ≥0∞:=
  ⨆ (f:boundedL2Inputs d) (c:Space d) (r:{r:ℝ // 0 < r}),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _ :Fin 1=>riesz j f.val))

def truncatedRieszVectorNorm (d:ℕ) (b:GeometricBasis) (p:OscExponent):ℝ≥0∞:=
  ⨆ (f:boundedL2Inputs d) (c:Space d) (r:{r:ℝ // 0 < r}),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun j:Fin d=>riesz j f.val))

theorem truncated_scalar_le_vector {d:ℕ} (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    truncatedRieszNorm b p j ≤ truncatedRieszVectorNorm d b p:=by
  unfold truncatedRieszNorm truncatedRieszVectorNorm
  apply iSup_le
  intro f
  apply iSup_le
  intro c
  apply iSup_le
  intro r
  have H:=finite_local_coordinate_le p (geometricRegion b c r.val) (region_volume_pos_finite b c _ r.property).2
    (fun i:Fin d=>riesz i f.val) j
  exact (ENNReal.ofReal_le_ofReal H).trans (le_iSup_of_le f (le_iSup_of_le c (le_iSup_of_le r le_rfl)))

end
end R248.Actual
