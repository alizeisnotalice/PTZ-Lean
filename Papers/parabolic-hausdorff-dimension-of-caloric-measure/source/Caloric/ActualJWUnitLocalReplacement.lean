import Caloric.ActualJWMainLemmaReceiver
import Caloric.ActualJWLocalReturn
import Caloric.ActualJWLocalRatio
import Caloric.ActualPlanarPoissonMeasure
import Caloric.ActualPlanarAnnulusExit
/-! Exact actual unit-disk replacement local-to-global receiver.
The unobstructed disk Poisson bounds are already genuine Borel
measure comparisons; the actual killed-domain absorption estimates
supply only the explicit Robin bounds at |x|=1/2. The scalar gap
and nested subtraction then discharge all remaining *global*
replacement comparisons with fixed factor 1/16.
Source-only new receiver. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Metric MeasureTheory

theorem jw_poisson_symmetric_error {τ e:ℝ}
    (hτ:0≤τ)(hτ1:τ≤1/2)(he:4*τ≤e):
    1-e≤(1-τ)/(1+τ)∧(1+τ)/(1-τ)≤1+e:=by
  constructor
  · apply (le_div_iff₀ (by linarith:0<1+τ)).mpr
    have hh:=mul_le_mul_of_nonneg_right he (by linarith:0≤1+τ)
    nlinarith [sq_nonneg τ]
  · apply (div_le_iff₀ (by linarith:0<1-τ)).mpr
    have hh:=mul_le_mul_of_nonneg_right he (by linarith:0≤1-τ)
    nlinarith [mul_nonneg hτ (by linarith:0≤1/2-τ)]

theorem jw_actual_unit_disk_replacement_from_robin_bounds
    {K B G:Set (Spatial 2)}(hK:IsClosed K)(hB:IsClosed B)(hG:IsClosed G)
    {τ e γ₀ γ L ε c:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hKsmall:K⊆closedBall 0 τ)(hBsmall:B⊆closedBall 0 τ)
    (hGfar:G⊆(closedBall 0 1)ᶜ)
    (he:0≤e)(heτ:4*τ≤e)(heα:e≤Real.log 2/4)(he1:e≤1)
    (hγ₀:0<γ₀)(hγ:γ₀≤γ)(hL:0≤L)
    (hε:0<ε)(hε1:ε≤1)(hc:0≤c)(hcD:c≤L+γ₀)
    (heD:e≤(L+γ₀)/2)
    (hSmall:8*e*(L+γ₀+1)≤(Real.log 2/2)*ε*γ₀)
    (hKbounds:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (Real.log 2-e)/(L+γ+e)≤jwHitProb (jwInsideDomain K 1) K x∧
      jwHitProb (jwInsideDomain K 1) K x≤(Real.log 2+e)/(L+γ-e))
    (hBbounds:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (Real.log 2-e)/(L+(1+ε)*γ+c+e)≤jwHitProb (jwInsideDomain B 1) B x∧
      jwHitProb (jwInsideDomain B 1) B x≤(Real.log 2+e)/(L+(1+ε)*γ+c-e)):
    (∀y∈jwOutsideDomain G (1/2),
      (1/16:ℝ)*jwHitProb (jwGlobalDomain K G) K y≤jwHitProb (jwGlobalDomain B G) B y)∧
    (∀E:Set (Spatial 2),MeasurableSet E→E⊆G→∀y∈jwOutsideDomain G (1/2),
      jwHitProb (jwGlobalDomain K G) E y≤jwHitProb (jwGlobalDomain B G) E y):=by
  have hα:0<Real.log 2:=Real.log_pos (by norm_num)
  have hα1:Real.log 2≤1:=by
    have h:=Real.log_lt_sub_one_of_pos (by norm_num:0<(2:ℝ)) (by norm_num: (2:ℝ)≠1)
    linarith
  have hKinner:K⊆ball 0 (1/2):=
    hKsmall.trans (closedBall_subset_ball (by linarith))
  have hBinner:B⊆ball 0 (1/2):=
    hBsmall.trans (closedBall_subset_ball (by linarith))
  let η:ℝ:=(Real.log 2-e)/(L+γ+e)
  have hη:0<η:=div_pos (by linarith) (by linarith)
  have hη1:η≤1:=by
    obtain ⟨x,hx⟩: (sphere (0:Spatial 2) (1/2:ℝ)).Nonempty:=
      NormedSpace.sphere_nonempty.mpr (by norm_num)
    exact (hKbounds x hx).1.trans (jwHitProb_le_one (jwInsideDomain_open hK 1) _ _)
  have hRatio:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (1+e)*jwHitProb (jwInsideDomain B 1) B x≤
        (1-e)*jwHitProb (jwInsideDomain K 1) K x∧
      jwHitProb (jwInsideDomain K 1) K x/16≤jwHitProb (jwInsideDomain B 1) B x:=by
    intro x hx
    exact (jw_local_absorption_ratio hα hα1 he heα he1 hγ₀ hγ hL hε hε1 hc hcD heD
      hSmall (hKbounds x hx).1 (hKbounds x hx).2
      (hBbounds x hx).1 (hBbounds x hx).2).2
  have hP:=jw_poisson_symmetric_error hτ (by linarith) heτ
  have hReturn:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      (harmonicMeasure (jwInsideDomain K 1) x).restrict (sphere 0 1)≤
      (harmonicMeasure (jwInsideDomain B 1) x).restrict (sphere 0 1):=by
    intro x hx
    apply jw_actual_local_return_domination hK hB (by norm_num) hKinner hBinner
      (unitBallExit 2) (qlo:=1-e) (qhi:=1+e)
    · intro z hz E hE
      have hZ:‖z‖≤τ:=by simpa [mem_closedBall,dist_zero_right] using hKsmall hz
      exact (mul_le_mul_of_nonneg_right hP.1 ENNReal.toReal_nonneg).trans
        (actual_spatial_disk_Poisson_comparison hτ (by linarith) hZ hE).1
    · intro z hz E hE
      have hZ:‖z‖≤τ:=by simpa [mem_closedBall,dist_zero_right] using hBsmall hz
      exact (actual_spatial_disk_Poisson_comparison hτ (by linarith) hZ hE).2.trans
        (mul_le_mul_of_nonneg_right hP.2 ENNReal.toReal_nonneg)
    · exact hx
    · exact (hRatio x hx).1
  have hAbs:∀x∈sphere (0:Spatial 2) (1/2:ℝ),
      η≤jwHitProb (jwInsideDomain K 1) K x:=fun x hx=>(hKbounds x hx).1
  constructor
  · apply jw_actual_selected_mass_comparison hK hB hG (by norm_num) (by norm_num)
      hKinner hBinner hGfar (by norm_num) hη hη1 hReturn hAbs
    intro x hx
    have h:=(hRatio x hx).2
    linarith
  · intro E hE hEG
    exact jw_actual_unchanged_mass_comparison hK hB hG hE hEG
      (by norm_num) (by norm_num) hKinner hBinner hGfar hη hη1 hReturn hAbs

#print axioms jw_poisson_symmetric_error
#print axioms jw_actual_unit_disk_replacement_from_robin_bounds
end Caloric.Actual
