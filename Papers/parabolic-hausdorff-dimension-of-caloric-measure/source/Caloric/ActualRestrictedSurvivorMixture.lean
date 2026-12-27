import Caloric.ActualRestrictedGroupGeometry
import Caloric.ActualUnitSurvivor

/-! Literal Gaussian input estimate on the genuine selected carrier.
The proof does not approximate its killing or its contact times by
those of the larger Cantor set. Full-label completion is used only
for a pointwise nonnegative spatial sum estimate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset Metric

theorem actual_restricted_survivor_mixture_at_delay {k:ℕ}{ρ:ℝ}{E:Type*}[Fintype E]
    (G:ActualRestrictedGroups k ρ E)(hk:0<k)(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    (hSep:2*ρ≤(1/2:ℝ)^18)(κ:E→Measure (Spatial 1))[∀e,IsProbabilityMeasure (κ e)]
    (hSupp:∀e,∀ᵐx∂κ e,x∈G.group e)
    (L:ℝ)(hL:1≤L)(y:Spatial 1){D:ℝ}(hD:0<D):
    (∑e,∫⁻x,literalSurvivorMajorant L G.carrier D x y∂κ e)≤
      if D≤1 then ENNReal.ofReal (4*D^(-1/2:ℝ)) else ENNReal.ofReal
        (2^42*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*D^(-19/16:ℝ)) := by
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  let U:=G.group
  unfold literalSurvivorMajorant
  simp only [if_pos hD]
  by_cases hD1:D≤1
  · simp only [if_pos hD1]
    let F (x:Spatial 1):ℝ:=releaseGaussian D (x 0-y 0)
    have hF:Continuous F:=by unfold F releaseGaussian;fun_prop
    have hF0(x):0≤F x:=by unfold F releaseGaussian;positivity
    have hAll (x:(Fin k→Bool)→Spatial 1)(hx:∀e,x e∈actualSpatialGroup ρ e):
        (∑e,F (x e))≤4*D^(-1/2:ℝ):=by
      let t:ℝ≥0:=⟨D,hD.le⟩
      exact actual_cantor_gaussian_small hρ hρ3 hSep hk (fun e=>x e 0)
        (fun e=>(actualSpatialGroup_coordinate e).mp (hx e)) (y 0) hD hD1 (t:=t) le_rfl
    have hB(x:E→Spatial 1)(hx:∀e,x e∈U e):(∑e,F (x e))≤4*D^(-1/2:ℝ):=
      G.selected_sum_bound F hF0 hAll x hx
    unfold heatWeight
    simp_rw [actual_heat_scalar_eq _ _ hD]
    exact actual_supported_probability_mixture_bound U G.compact G.nonempty κ hSupp F hF hF0 _ hB
  · simp only [if_neg hD1]
    let A:ℝ:=2^30*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*D^(-5/4:ℝ)
    let F(x:Spatial 1):ℝ:=A*exp (-‖x-y‖^2/(16*D))
    have hδ:0≤ infDist y G.carrier:=infDist_nonneg
    have hA:0≤A:=by unfold A;positivity
    have hF:Continuous F:=by unfold F;fun_prop
    have hF0(x):0≤F x:=by unfold F;positivity
    have hAll(x:(Fin k→Bool)→Spatial 1)(hx:∀e,x e∈actualSpatialGroup ρ e):
        (∑e,F (x e))≤2^42*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*D^(-19/16:ℝ):=by
      have h:=actual_cantor_gaussian_large hρ hSmall hk (fun e=>x e 0)
        (fun e=>(actualSpatialGroup_coordinate e).mp (hx e)) (y 0) D (le_of_not_ge hD1)
      have he (e:Fin k→Bool):exp (-‖x e-y‖^2/(16*D))≤exp (-|x e 0-y 0|^2/(256*D)):=by
        rw [←dist_eq_norm,scalar_space_one_dist]
        apply exp_le_exp.mpr
        have hd : |x e 0-y 0|^2/(256*D)≤|x e 0-y 0|^2/(16*D):=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        simpa only [neg_div] using neg_le_neg hd
      unfold F
      rw [←mul_sum]
      calc
        _≤A*(∑e,exp (-|x e 0-y 0|^2/(256*D))) := mul_le_mul_of_nonneg_left (sum_le_sum (fun e _=>he e)) hA
        _≤A*(4096*D^(1/16:ℝ)):=mul_le_mul_of_nonneg_left h hA
        _=_:=by unfold A;rw [show 2^30*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*D^(-5/4:ℝ)*(4096*D^(1/16:ℝ))=
          (2^30*4096)*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*(D^(-5/4:ℝ)*D^(1/16:ℝ)) by ring,←rpow_add hD];norm_num
    have hB(x:E→Spatial 1)(hx:∀e,x e∈U e):
        (∑e,F (x e))≤2^42*L^2*(1+infDist y G.carrier)^(3/4:ℝ)*D^(-19/16:ℝ):=
      G.selected_sum_bound F hF0 hAll x hx
    exact actual_supported_probability_mixture_bound U G.compact G.nonempty κ hSupp F hF hF0 _ hB

end Caloric.Actual
