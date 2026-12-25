import R356.Constants
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
namespace R356
open Real Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

def gammaRatio (k:ℕ) (z:ℝ):ℝ:=Gamma (z+(k:ℝ)/2)/(Gamma z*z^((k:ℝ)/2))

lemma gamma_midpoint_sq {x y:ℝ} (hx:0<x) (hy:0<y):
    Gamma ((x+y)/2)^2≤Gamma x*Gamma y:=by
  have H:=Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hy
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*x+1/2*y=(x+y)/2 by ring,←sqrt_eq_rpow,←sqrt_eq_rpow] at H
  have h2:=pow_le_pow_left₀ (Gamma_pos_of_pos (by positivity)).le H 2
  rwa [mul_pow,sq_sqrt (Gamma_pos_of_pos hx).le,sq_sqrt (Gamma_pos_of_pos hy).le] at h2

lemma gammaRatio_one_bounds {z:ℝ} (hz:0<z):
    Real.sqrt (z/(z+1/2))≤gammaRatio 1 z ∧ gammaRatio 1 z≤1:=by
  have h0:=Gamma_pos_of_pos hz
  have h1:=Gamma_pos_of_pos (by positivity:z+1/2>0)
  have hA:=gamma_midpoint_sq hz (show 0<z+1 by linarith)
  rw [show (z+(z+1))/2=z+1/2 by ring,Gamma_add_one hz.ne'] at hA
  have hB:=gamma_midpoint_sq (show 0<z+1/2 by positivity) (show 0<z+1/2+1 by positivity)
  rw [show (z+1/2+(z+1/2+1))/2=z+1 by ring,Gamma_add_one hz.ne',Gamma_add_one (show z+1/2≠0 by positivity)] at hB
  have hS:=Real.sqrt_pos.mpr hz
  have hC:0<Gamma z*Real.sqrt z:=mul_pos h0 hS
  have hSq: (Gamma z*Real.sqrt z)^2=Gamma z^2*z:=by rw [mul_pow,Real.sq_sqrt hz.le]
  have hR:0≤gammaRatio 1 z:=by unfold gammaRatio;positivity
  have hRat:gammaRatio 1 z=Gamma (z+1/2)/(Gamma z*Real.sqrt z):=by
    unfold gammaRatio;norm_num [←Real.sqrt_eq_rpow]
  have hLow: z/(z+1/2)≤(gammaRatio 1 z)^2:=by
    rw [hRat,div_pow,hSq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hHigh:(gammaRatio 1 z)^2≤1:=by
    rw [hRat,div_pow,hSq,div_le_iff₀ (by positivity),one_mul]
    nlinarith
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mp
    rwa [sq_sqrt (by positivity)]
  · nlinarith

lemma gammaRatio_one_tendsto:Tendsto (gammaRatio 1) atTop (𝓝 1):=by
  have hSmall:Tendsto (fun z:ℝ=>(1/2:ℝ)/z) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (1/2:ℝ)
  have hL:Tendsto (fun z:ℝ=>Real.sqrt (z/(z+1/2))) atTop (𝓝 1):=by
    have h:=((tendsto_const_nhds : Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1)).div
      (hSmall.const_add 1) (by norm_num:1+0≠(0:ℝ)))
    have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simp only [add_zero,div_one,Real.sqrt_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    dsimp [Function.comp_def]
    congr 1
    field_simp [hz.ne',show z+1/2≠0 by positivity];ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    ((eventually_gt_atTop (0:ℝ)).mono (fun z hz=>(gammaRatio_one_bounds hz).1))
    ((eventually_gt_atTop (0:ℝ)).mono (fun z hz=>(gammaRatio_one_bounds hz).2))

lemma gammaRatio_succ_succ (k:ℕ) {z:ℝ} (hz:0<z):
    gammaRatio (k+2) z=gammaRatio k z*(1+(k:ℝ)/2/z):=by
  unfold gammaRatio
  have he:z+((k+2:ℕ):ℝ)/2=(z+(k:ℝ)/2)+1:=by push_cast;ring
  rw [he,Gamma_add_one (by positivity : z+(k:ℝ)/2≠0),
    show ((k+2:ℕ):ℝ)/2=(k:ℝ)/2+1 by push_cast;ring,
    Real.rpow_add hz,Real.rpow_one]
  field_simp [hz.ne',(Gamma_pos_of_pos hz).ne',(rpow_pos_of_pos hz _).ne']
  ring

theorem gammaRatio_tendsto (k:ℕ):Tendsto (gammaRatio k) atTop (𝓝 1):=by
  induction k using Nat.twoStepInduction with
  | zero=>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    simp [gammaRatio,(Gamma_pos_of_pos hz).ne']
  | one=>exact gammaRatio_one_tendsto
  | more k ih ih' =>
    have hSmall:Tendsto (fun z:ℝ=>(k:ℝ)/2/z) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ((k:ℝ)/2)
    have h:=ih.mul (hSmall.const_add 1)
    simp only [add_zero,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (gammaRatio_succ_succ k hz).symm

/-- Exact fixed-degree asymptotic in the manuscript, expressed as the ratio
of the two explicit positive formulas tending to one. -/
theorem weakLowerBound_asymptotic (k:ℕ) (hk:0<k):
    Tendsto (fun d:ℕ=>weakLowerBound d k/(2^(1-(k:ℝ)/2)*(d:ℝ)^((k:ℝ)/2-1)/Gamma ((k:ℝ)/2)))
      atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)/2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  apply ((gammaRatio_tendsto k).comp hD).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hkR:0<(k:ℝ)/2:=by positivity
  change gammaRatio k ((d:ℝ)/2)=_
  unfold gammaRatio weakLowerBound
  rw [Real.div_rpow hdR.le (by norm_num),Real.rpow_sub hdR,Real.rpow_one,Real.rpow_sub (by norm_num:0<(2:ℝ))]
  field_simp [hdR.ne',(Gamma_pos_of_pos hkR).ne',(Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)).ne',
    (rpow_pos_of_pos hdR _).ne',(rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _).ne']
  ring

#print axioms weakLowerBound_asymptotic
end
end R356
