import Caloric.ActualJWHarmonicPWBUpper
import Caloric.ActualJWLogEnergy
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
/-! Genuine bounded continuous logarithmic cutoffs and their
monotone recovery of the nonnegative normalized log kernel,
including its infinite diagonal. The exact harmonic comparison
provides the local finite-pole log-potential bound. Source-only. -/
noncomputable section
open scoped ENNReal Topology BoundedContinuousFunction MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory InnerProductSpace

def jwClip (R:ℝ)(m:ℕ)(y x:Spatial 2):ℝ:=
  Real.log R-Real.log (min R (max (dist x y) (Real.exp (-(m:ℝ)))))

theorem jwClip_bounds {R:ℝ}(hR:1≤R)(m:ℕ)(y x:Spatial 2):
    0≤jwClip R m y x∧jwClip R m y x≤Real.log R+m:=by
  have hExp:0<Real.exp (-(m:ℝ)):=Real.exp_pos _
  have hExp1:Real.exp (-(m:ℝ))≤1:=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity:0≤(m:ℝ)))
  have hMin:0<min R (max (dist x y) (Real.exp (-(m:ℝ)))):=
    lt_min (by linarith) (hExp.trans_le (le_max_right _ _))
  have hLo:Real.exp (-(m:ℝ))≤min R (max (dist x y) (Real.exp (-(m:ℝ)))):=
    le_min (hExp1.trans hR) (le_max_right _ _)
  have hHi:=min_le_left R (max (dist x y) (Real.exp (-(m:ℝ))))
  have hLogLo:=Real.log_le_log hExp hLo
  have hLogHi:=Real.log_le_log hMin hHi
  rw [Real.log_exp] at hLogLo
  unfold jwClip
  constructor <;> linarith

theorem jwClip_continuous {R:ℝ}(hR:1≤R)(m:ℕ)(y:Spatial 2):
    Continuous (jwClip R m y):=by
  unfold jwClip
  have hC:Continuous (fun x:Spatial 2=>min R (max (dist x y) (Real.exp (-(m:ℝ))))):=
    continuous_const.min ((continuous_id.dist continuous_const).max continuous_const)
  apply continuous_const.sub
  apply hC.log
  intro x
  apply ne_of_gt
  exact lt_min (by linarith) ((Real.exp_pos _).trans_le (le_max_right _ _))

def jwClipBCF {R:ℝ}(hR:1≤R)(m:ℕ)(y:Spatial 2):Spatial 2→ᵇℝ:=
  BoundedContinuousFunction.mkOfBound ⟨jwClip R m y,jwClip_continuous hR m y⟩
    (Real.log R+m) (by
      intro x z
      change dist (jwClip R m y x) (jwClip R m y z)≤Real.log R+m
      rw [Real.dist_eq,abs_le]
      have hx:=jwClip_bounds hR m y x
      have hz:=jwClip_bounds hR m y z
      exact ⟨by linarith [hx.1,hx.2,hz.1,hz.2],by linarith [hx.1,hx.2,hz.1,hz.2]⟩)

theorem jwClip_mono {R:ℝ}(hR:1≤R)(y:Spatial 2):
    Monotone (fun m:ℕ=>fun x=>jwClip R m y x):=by
  intro m n hmn x
  have hN:(m:ℝ)≤n:=by exact_mod_cast hmn
  have hExp:Real.exp (-(n:ℝ))≤Real.exp (-(m:ℝ)):=
    Real.exp_le_exp.mpr (by linarith)
  have hMin:=min_le_min_left R (max_le_max_left (dist x y) hExp)
  have hPos:0<min R (max (dist x y) (Real.exp (-(n:ℝ)))):=
    lt_min (by linarith) ((Real.exp_pos _).trans_le (le_max_right _ _))
  have hLog:=Real.log_le_log hPos hMin
  unfold jwClip
  linarith

theorem jwClip_le_log {R:ℝ}(hR:1≤R)(m:ℕ){y x:Spatial 2}
    (hne:x≠y)(hDist:dist x y≤R):
    jwClip R m y x≤Real.log R-Real.log (dist x y):=by
  have hL:dist x y≤min R (max (dist x y) (Real.exp (-(m:ℝ)))):=
    le_min hDist (le_max_left _ _)
  have hLog:=Real.log_le_log (dist_pos.mpr hne) hL
  unfold jwClip
  linarith

/-- The monotone cutoffs recover at least the actual nonnegative
log kernel everywhere, including points at which the energy would
be infinite because of an atom. -/
theorem jwLogKernel_le_iSup_clip {R:ℝ}(hR:1≤R)(y x:Spatial 2):
    jwLogKernel y x≤⨆m:ℕ,ENNReal.ofReal (jwClip R m y x):=by
  by_cases he:x=y
  · subst x
    rw [jwLogKernel_diag]
    apply top_le_iff.mpr
    by_contra H
    let C:ℝ:=(⨆m:ℕ,ENNReal.ofReal (jwClip R m y y)).toReal
    obtain ⟨n,hn⟩:=exists_nat_gt (C+1)
    have hle:=ENNReal.toReal_mono H
      (le_iSup (fun m:ℕ=>ENNReal.ofReal (jwClip R m y y)) n)
    rw [ENNReal.toReal_ofReal (jwClip_bounds hR n y y).1] at hle
    have hExp:Real.exp (-(n:ℝ))≤1:=by
      rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
    have hVal:jwClip R n y y=Real.log R+n:=by
      unfold jwClip
      rw [dist_self,max_eq_right (Real.exp_pos _).le,min_eq_right (hExp.trans hR),
        Real.log_exp]
      ring
    rw [hVal] at hle
    change Real.log R+(n:ℝ)≤C at hle
    linarith [Real.log_nonneg hR]
  · by_cases hdist:dist x y≤1
    · rw [jwLogKernel_diameter_one (fun h=>he h.symm) (by rwa [dist_comm])]
      rw [dist_comm y x]
      obtain ⟨m,hm⟩:=exists_nat_gt (-Real.log (dist x y))
      have heD:Real.exp (-(m:ℝ))≤dist x y:=by
        rw [←Real.exp_log (dist_pos.mpr he)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hVal:jwClip R m y x=Real.log R-Real.log (dist x y):=by
        unfold jwClip
        rw [max_eq_left heD,min_eq_right (hdist.trans hR)]
      apply le_trans _ (le_iSup _ m)
      rw [hVal]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_nonneg hR])
    · have hGt:1<dist y x:=by rw [dist_comm];exact lt_of_not_ge hdist
      have hz:jwLogKernel y x=0:=by
        unfold jwLogKernel
        rw [if_neg (fun h=>he h.symm),max_eq_left (neg_nonpos.mpr (Real.log_nonneg hGt.le)),
          ENNReal.ofReal_zero]
      rw [hz]
      exact bot_le

theorem jw_harmonic_log_comparison
    {D:Set (Spatial 2)}(hD:IsOpen D){L R:ℝ}
    (hL:0≤L)(hBound:D⊆closedBall (0:Spatial 2) L)(hR:1≤R)
    {y:Spatial 2}(hy:y∉D)(hDist:∀z∈D,dist z y≤R)
    (m:ℕ){x:Spatial 2}(hx:x∈D):
    ellipticRealExit D (jwClipBCF hR m y) x≤Real.log R-Real.log (dist x y):=by
  let g:ℂ→ℝ:=fun z=>Real.log R-Real.log ‖z-diskCoordinate y‖
  have hH:∀z∈diskCoordinate '' D,HarmonicAt g z:=by
    rintro z ⟨w,hw,rfl⟩
    have hne:w≠y:=fun h=>hy (h ▸ hw)
    have hne':diskCoordinate w-diskCoordinate y≠0:=
      sub_ne_zero.mpr (fun h=>hne (diskCoordinate.injective h))
    have han:AnalyticAt ℂ (fun z:ℂ=>z-diskCoordinate y) (diskCoordinate w):=
      analyticAt_id.sub analyticAt_const
    exact (harmonicAt_const _).sub (han.harmonicAt_log_norm hne')
  have he(z:Spatial 2):g (diskCoordinate z)=Real.log R-Real.log (dist z y):=by
    unfold g
    rw [←dist_eq_norm,diskCoordinate.dist_map]
  have hG:∀z∈D,0≤g (diskCoordinate z):=by
    intro z hz
    rw [he]
    exact sub_nonneg.mpr (Real.log_le_log (dist_pos.mpr
      (fun h=>hy (h ▸ hz))) (hDist z hz))
  have hF:∀z∈D,jwClipBCF hR m y z≤g (diskCoordinate z):=by
    intro z hz
    rw [he]
    exact jwClip_le_log hR m (fun h=>hy (h ▸ hz)) (hDist z hz)
  have H:=jw_harmonic_PWB_upper hD hL hBound g hH hG _ hF hx
  rwa [he] at H

/-- True finite-pole exit law has controlled normalized log potential
at any exterior point. Unlike a pointwise real log bound, this
retains the infinite diagonal and hence prohibits hidden atoms. -/
theorem jw_actual_exit_log_potential
    {D:Set (Spatial 2)}(hD:IsOpen D){L R:ℝ}
    (hL:0≤L)(hBound:D⊆closedBall (0:Spatial 2) L)(hR:1≤R)
    {y:Spatial 2}(hy:y∉D)(hDist:∀z∈D,dist z y≤R)
    {x:Spatial 2}(hx:x∈D):
    jwLogPotential (harmonicMeasure D x) y≤
      ENNReal.ofReal (Real.log R-Real.log (dist x y)):=by
  let μ:=harmonicMeasure D x
  have hMe(m:ℕ):Measurable (fun z=>ENNReal.ofReal (jwClip R m y z)):=
    ENNReal.measurable_ofReal.comp (jwClip_continuous hR m y).measurable
  have hMono:Monotone (fun m:ℕ=>fun z=>ENNReal.ofReal (jwClip R m y z)):=
    fun m n h z=>ENNReal.ofReal_le_ofReal (jwClip_mono hR y h z)
  unfold jwLogPotential
  calc
    _≤∫⁻z,⨆m:ℕ,ENNReal.ofReal (jwClip R m y z)∂μ:=
      lintegral_mono (jwLogKernel_le_iSup_clip hR y)
    _=⨆m:ℕ,∫⁻z,ENNReal.ofReal (jwClip R m y z)∂μ:=
      lintegral_iSup hMe hMono
    _≤_:=by
      apply iSup_le
      intro m
      have hi:Integrable (jwClipBCF hR m y) μ:=
        ellipticRealExit_integrable hD x (jwClipBCF hR m y).continuous.measurable
          (jwClipBCF hR m y).norm_coe_le_norm
      change (∫⁻ z,ENNReal.ofReal (jwClipBCF hR m y z)∂μ)≤_
      rw [←ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun z=>(jwClip_bounds hR m y z).1)]
      apply ENNReal.ofReal_le_ofReal
      exact jw_harmonic_log_comparison hD hL hBound hR hy hDist m hx

#print axioms jwClip_bounds
#print axioms jwLogKernel_le_iSup_clip
#print axioms jw_harmonic_log_comparison
#print axioms jw_actual_exit_log_potential
end Caloric.Actual
