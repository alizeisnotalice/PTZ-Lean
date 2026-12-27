import Caloric.ActualSurvivorMixture
import Caloric.ActualSurvivalListBound

/-! Actual whole-past unit injection survivor density. We integrate
true killed transition densities and use Tonelli on the joint law.
The a.e. per-initial-state bound is never incorrectly strengthened
to a simultaneous pointwise assertion over uncountably many starts. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset Metric

def literalSurvivorMajorant (L:ℝ) (C:Set (Spatial 1)) (D:ℝ) (x y:Spatial 1) : ℝ≥0∞ :=
  if 0<D then if D≤1 then heatWeight (y-x) D else ENNReal.ofReal
    (2^30*L^2*(1+infDist y C)^(3/4:ℝ)*D^(-5/4:ℝ)*exp (-‖x-y‖^2/(16*D))) else 0

lemma literalSurvivorMajorant_measurable (L:ℝ) (C:Set (Spatial 1)):
    Measurable (fun z:ℝ×(Spatial 1×Spatial 1)=>literalSurvivorMajorant L C z.1 z.2.1 z.2.2) := by
  unfold literalSurvivorMajorant
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_snd.snd.sub measurable_snd.fst).prodMk measurable_fst))
  · exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma literal_survivor_majorant_actual {K N:ℕ}(hK:16≤K){a:ℝ≥0}(ha:1≤a)
    (u:ℕ→ℤ→ℝ)(hSep:∀k<N,∀i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(s:ℝ)(x:Spatial 1)(hx:x∈C)
    {D:ℝ≥0}(hD:0<D) :
    let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
    let hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
    ∀ᵐy∂volume,killedJointDensity .forward hΩ ((x,timeMake s),D) y≤
      literalSurvivorMajorant (√(a:ℝ)) C (D:ℝ) x y := by
  dsimp
  let Ω:=(compactAbsorbingTarget C (2*K) a u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) a u (some N)).isOpen_compl
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  by_cases h:(D:ℝ)≤1
  · unfold literalSurvivorMajorant
    simpa only [if_pos hD0,if_pos h] using actual_killed_free_density .forward hΩ s hD x
  · have h1:1≤D:=by exact_mod_cast le_of_not_ge h
    unfold literalSurvivorMajorant
    simpa only [if_pos hD0,if_neg h] using actual_list_survival_density hK ha u hSep hC hCn s x hx h1

lemma actual_heat_scalar_eq (x y:Spatial 1){D:ℝ}(hD:0<D):heatKernel (y-x) D=releaseGaussian D (x 0-y 0) := by
  unfold heatKernel releaseGaussian
  rw [if_pos hD,Nat.cast_one,show (-(1:ℝ)/2)= -(1/2) by ring,rpow_neg (by positivity),←sqrt_eq_rpow]
  have hN:‖y-x‖=|x 0-y 0|:=by rw [←dist_eq_norm,scalar_space_one_dist,abs_sub_comm]
  rw [hN,sq_abs]

/-- The exact true Gaussian mixture bounds for arbitrary probability
locations at fixed elapsed time and destination. -/
theorem actual_survivor_mixture_at_delay {k:ℕ}(hk:0<k){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    (hSep:2*ρ≤(1/2:ℝ)^18)(κ:(Fin k→ Bool)→ Measure (Spatial 1))[∀e,IsProbabilityMeasure (κ e)]
    (hSupp:∀e,∀ᵐx∂κ e,x∈actualSpatialGroup ρ e)
    (L:ℝ)(hL:1≤L)(y:Spatial 1){D:ℝ}(hD:0<D) :
    (∑e,∫⁻x,literalSurvivorMajorant L (actualRescaledCantor ρ k) D x y∂κ e)≤
      if D≤1 then ENNReal.ofReal (4*D^(-1/2:ℝ)) else ENNReal.ofReal
        (2^42*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ)*D^(-19/16:ℝ)) := by
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  let U:=actualSpatialGroup (k:=k) ρ
  have hU(e):IsCompact (U e):=actualSpatialGroup_compact hρ hρ1 e
  have hUn(e):(U e).Nonempty:=actualSpatialGroup_nonempty ρ e
  unfold literalSurvivorMajorant
  simp only [if_pos hD]
  by_cases hD1:D≤1
  · simp only [if_pos hD1]
    let F (x:Spatial 1):ℝ:=releaseGaussian D (x 0-y 0)
    have hF:Continuous F:=by unfold F releaseGaussian;fun_prop
    have hF0(x):0≤F x:=by unfold F releaseGaussian;positivity
    have hB(x:(Fin k→ Bool)→ Spatial 1)(hx:∀e,x e∈U e): (∑e,F (x e))≤4*D^(-1/2:ℝ) := by
      let t:ℝ≥0:=⟨D,hD.le⟩
      exact actual_cantor_gaussian_small hρ hρ3 hSep hk (fun e=>x e 0)
        (fun e=>(actualSpatialGroup_coordinate e).mp (hx e)) (y 0) hD hD1 (t:=t) le_rfl
    unfold heatWeight
    simp_rw [actual_heat_scalar_eq _ _ hD]
    exact actual_supported_probability_mixture_bound U hU hUn κ hSupp F hF hF0 _ hB
  · simp only [if_neg hD1]
    let A:ℝ:=2^30*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ)*D^(-5/4:ℝ)
    let F (x:Spatial 1):ℝ:=A*exp (-‖x-y‖^2/(16*D))
    have hδ:0≤ infDist y (actualRescaledCantor ρ k):=infDist_nonneg
    have hA:0≤A:=by unfold A;positivity
    have hF:Continuous F:=by unfold F;fun_prop
    have hF0(x):0≤F x:=by unfold F;positivity
    have hB(x:(Fin k→ Bool)→ Spatial 1)(hx:∀e,x e∈U e):
        (∑e,F (x e))≤2^42*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ)*D^(-19/16:ℝ) := by
      have h := actual_cantor_gaussian_large hρ hSmall hk (fun e=>x e 0)
        (fun e=>(actualSpatialGroup_coordinate e).mp (hx e)) (y 0) D (le_of_not_ge hD1)
      have h1 (e:Fin k→ Bool): exp (-‖x e-y‖^2/(16*D))≤exp (-|x e 0-y 0|^2/(256*D)) := by
        rw [←dist_eq_norm,scalar_space_one_dist]
        apply exp_le_exp.mpr
        have hd : |x e 0-y 0|^2/(256*D)≤|x e 0-y 0|^2/(16*D) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        simpa only [neg_div] using neg_le_neg hd
      unfold F
      rw [←mul_sum]
      calc
        _≤A*(∑e,exp (-|x e 0-y 0|^2/(256*D))) := mul_le_mul_of_nonneg_left (sum_le_sum (fun e _=>h1 e)) hA
        _≤A*(4096*D^(1/16:ℝ)) := mul_le_mul_of_nonneg_left h hA
        _=_ := by unfold A;rw [show 2^30*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ)*D^(-5/4:ℝ)*(4096*D^(1/16:ℝ))=
          (2^30*4096)*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ)*(D^(-5/4:ℝ)*D^(1/16:ℝ)) by ring,
          ←rpow_add hD];norm_num
    exact actual_supported_probability_mixture_bound U hU hUn κ hSupp F hF hF0 _ hB

end Caloric.Actual
