import R407.ActualL2Intertwine
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}

/-- Strong L² convergence of uniformly bounded measurable multipliers
under genuine pointwise convergence. This is the analytic DCT needed
in the physical dilation proof of restriction. -/
theorem actual_boundedMul_strong_limit
    (b:ℕ→X→ℂ) (a:X→ℂ) (hb:∀n,Measurable (b n)) (ha:Measurable a)
    {C:ℝ} (hC0:0≤C) (hB:∀n x,‖b n x‖≤C) (hA:∀x,‖a x‖≤C)
    (hlim:∀ᵐ x∂μ,Tendsto (fun n=>b n x) atTop (𝓝 (a x))) (v:Lp ℂ 2 μ) :
    Tendsto (fun n=>boundedMulOp (b n) (hb n) (hB n) v) atTop
      (𝓝 (boundedMulOp a ha hA v)) := by
  let V:=fun n=>boundedMulOp (b n) (hb n) (hB n) v
  let W:=boundedMulOp a ha hA v
  let E:ℕ→X→ℝ≥0∞:=fun n x=>‖(V n-W) x‖ₑ^2
  let Ec:X→ℝ≥0∞:=fun x=>(ENNReal.ofReal (2*C))^2*‖v x‖ₑ^2
  have hEq(n:ℕ):E n=ᵐ[μ]fun x=>‖(b n x-a x)*v x‖ₑ^2 := by
    filter_upwards [boundedMulOp_ae (b n) (hb n) (hB n) v,boundedMulOp_ae a ha hA v,
      Lp.coeFn_sub (V n) W] with x h1 h2 h3
    change ‖(V n-W) x‖ₑ^2=_
    rw [h3]
    change ‖V n x-W x‖ₑ^2=_
    rw [h1,h2,sub_mul]
  have hDom(n:ℕ):E n≤ᵐ[μ]Ec := by
    filter_upwards [hEq n] with x hx
    rw [hx]
    have hn:‖b n x-a x‖≤2*C:=by linarith [norm_sub_le (b n x) (a x),hB n x,hA x]
    have he:‖b n x-a x‖ₑ≤ENNReal.ofReal (2*C):=by
      rw [←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hn
    rw [enorm_mul,mul_pow]
    unfold Ec
    gcongr
  have hLim:∀ᵐ x∂μ,Tendsto (fun n=>E n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hEq,hlim] with x hx ht
    simp_rw [hx]
    have h := (ht.sub (tendsto_const_nhds (x:=a x))).mul (tendsto_const_nhds (x:=v x))
    rw [sub_self,zero_mul] at h
    have h':Tendsto (fun n=>‖(b n x-a x)*v x‖ₑ) atTop (𝓝 0):=by
      simpa only [enorm_zero] using continuous_enorm.continuousAt.tendsto.comp h
    simpa only [Function.comp_def,zero_pow (by norm_num:2≠0)] using (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h'
  have hFin:(∫⁻x,Ec x∂μ)≠∞ := by
    unfold Ec
    rw [lintegral_const_mul _ ((Lp.stronglyMeasurable v).measurable.enorm.pow_const 2),←actualLp2_energy v]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hDCT:=tendsto_lintegral_of_dominated_convergence' Ec
    (fun n=>((Lp.stronglyMeasurable (V n-W)).measurable.enorm.pow_const 2).aemeasurable)
    hDom hFin hLim
  simp only [lintegral_zero] at hDCT
  have hsq:Tendsto (fun n=>ENNReal.ofReal (‖V n-W‖^2)) atTop (𝓝 0) :=
    hDCT.congr (fun n=>(actualLp2_energy (V n-W)).symm)
  have hr: Tendsto (fun n=>‖V n-W‖^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] using
      ((ENNReal.continuousAt_toReal (x:=0) (by simp)).tendsto.comp hsq)
  have hn:Tendsto (fun n=>‖V n-W‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hr
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Actual physical rescaling of the symbol, no continuity in the discrete
index needed. The rescaled physical multiplier tends strongly to the
constant-in-vector symbol at every Haar L² vector. -/
theorem actual_physical_symbol_dilation_limit
    (M:RealMat d×Γ→ℂ) (hM:Measurable M) (hMc:∀g,Continuous (fun x=>M (x,g)))
    {C:ℝ} (hC0:0≤C) (hC:∀p,‖M p‖≤C)
    (r:ℕ→ℝ) (hr:Tendsto r atTop (𝓝 0)) (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    Tendsto (fun n=>boundedMulOp (μ:=((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)))
      (fun p:RealMat d×Γ=>M (r n • p.1,p.2))
      (hM.comp (measurable_fst.const_smul (r n) |>.prodMk measurable_snd))
      (fun p=>hC _) f) atTop (𝓝 (productLabelMul (fun g=>M (0,g)) (fun g=>hC _) f)) := by
  apply actual_boundedMul_strong_limit
  · exact hC0
  · filter_upwards with p
    have hs:Tendsto (fun n=>r n • p.1) atTop (𝓝 0) := by
      simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x:=p.1))
    exact ((hMc p.2).tendsto 0).comp hs

end
end R407
