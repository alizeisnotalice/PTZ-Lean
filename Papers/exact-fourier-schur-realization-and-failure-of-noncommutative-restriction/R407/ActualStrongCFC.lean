import R407.ActualTracePowerCycle
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
namespace R407
open Filter Set MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus Polynomial
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {J:Type*}(l:Filter J)

lemma actual_strong_mul (A B:J→HOp H)(A0 B0:HOp H){C:ℝ}(hC:0≤C)
    (hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v)))
    (hb:∀v,Tendsto (fun j=>B j v) l (𝓝 (B0 v))) (v:H):
    Tendsto (fun j=>(A j*B j) v) l (𝓝 ((A0*B0) v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hA,Metric.tendsto_nhds.mp (ha (B0 v)) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (hb v) (ε/(2*(C+1))) (by positivity)] with j hc h1 h2
  rw [dist_eq_norm] at h1 h2 ⊢
  change ‖A j (B j v)-A0 (B0 v)‖<ε
  have he:A j (B j v)-A0 (B0 v)=A j (B j v-B0 v)+(A j (B0 v)-A0 (B0 v)):=by
    rw [map_sub];abel
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have h3:‖A j (B j v-B0 v)‖≤C*‖B j v-B0 v‖:=
    ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have h4:‖A j (B j v-B0 v)‖<ε/2:=by
    apply h3.trans_lt
    have hn:‖B j v-B0 v‖≥0:=norm_nonneg _
    have hd:= (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp h2
    nlinarith
  linarith

lemma actual_strong_pow (A:J→HOp H)(A0:HOp H){C:ℝ}(hC:0≤C)(hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (k:ℕ)(v:H):
    Tendsto (fun j=>(A j^k) v) l (𝓝 ((A0^k) v)) := by
  induction k generalizing v with
  | zero=>simp [tendsto_const_nhds]
  | succ k ih=>
    simp_rw [pow_succ']
    exact actual_strong_mul l A (fun j=>A j^k) A0 (A0^k) hC hA ha ih v

lemma actual_strong_polynomial (A:J→HOp H)(A0:HOp H){C:ℝ}(hC:0≤C)(hA:∀ᶠ j in l,‖A j‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (q:ℝ[X])(v:H):
    Tendsto (fun j=>(aeval (A j) q) v) l (𝓝 ((aeval A0 q) v)) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr=>
    simpa only [map_add,ContinuousLinearMap.add_apply] using hq.add hr
  | monomial n r=>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,ContinuousLinearMap.smul_apply]
    exact (actual_strong_pow l A A0 hC hA ha n v).const_smul r

lemma actual_cfc_poly_near (A:HOp H)(hA:IsSelfAdjoint A)(C:ℝ)(hC:‖A‖≤C)
    (f:ℝ→ℝ)(hf:Continuous f)(q:ℝ[X]) {η:ℝ}(hη:0≤η)
    (hq:∀x∈Icc (-C) C,|q.eval x-f x|<η):
    ‖aeval A q-cfc f A‖≤η := by
  by_cases hn:Nontrivial H
  · letI:=hn
    rw [←cfc_polynomial q A hA,←cfc_sub q.eval f A q.continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le hη
    intro x hx
    have hnorm:‖x‖≤C:=(spectrum.norm_le_norm_of_mem hx).trans hC
    change |x|≤C at hnorm
    have hmem:x∈Icc (-C) C:=abs_le.mp hnorm
    exact (hq x hmem).le
  · letI:Subsingleton H:=not_nontrivial_iff_subsingleton.mp hn
    have he:aeval A q=cfc f A:=ContinuousLinearMap.ext (fun x=>Subsingleton.elim _ _)
    rw [he,sub_self,norm_zero]
    exact hη

/-- Genuine strong bounded selfadjoint CFC continuity, proved from
Weierstrass approximations, not from a falsely assumed operator norm
limit or a postulated measurable field model. -/
theorem actual_strong_real_cfc (A:J→HOp H)(A0:HOp H)(C:ℝ)(hC:0≤C)
    (hA:∀ᶠ j in l,‖A j‖≤C)(hA0:‖A0‖≤C)
    (hself:∀j,IsSelfAdjoint (A j))(hself0:IsSelfAdjoint A0)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v))) (f:ℝ→ℝ)(hf:Continuous f)(v:H):
    Tendsto (fun j=>cfc f (A j) v) l (𝓝 (cfc f A0 v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η:=ε/(3*(‖v‖+1))
  have hη:0<η:=by unfold η;positivity
  obtain ⟨q,hq⟩:=exists_polynomial_near_of_continuousOn (-C) C f hf.continuousOn η hη
  have h0:=actual_cfc_poly_near A0 hself0 C hA0 f hf q hη.le hq
  have hpoly:=actual_strong_polynomial l A A0 hC hA ha q v
  filter_upwards [hA,Metric.tendsto_nhds.mp hpoly (ε/3) (by positivity)] with j hj hj'
  have h1:=actual_cfc_poly_near (A j) (hself j) C hj f hf q hη.le hq
  have hd (Z:HOp H)(h:‖aeval Z q-cfc f Z‖≤η):
      dist (cfc f Z v) ((aeval Z q) v)≤η*‖v‖:=by
    rw [dist_comm,dist_eq_norm,←ContinuousLinearMap.sub_apply]
    exact ((aeval Z q-cfc f Z).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have he1:=hd (A j) h1
  have he0:=hd A0 h0
  have hdη:η*‖v‖<ε/3:=by
    unfold η
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hh:=dist_triangle (cfc f (A j) v) ((aeval (A j) q) v) (cfc f A0 v)
  have hh2:=dist_triangle ((aeval (A j) q) v) ((aeval A0 q) v) (cfc f A0 v)
  rw [dist_comm ((aeval A0 q) v)] at hh2
  linarith

section Trace
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Lower semicontinuity of the actual trace for arbitrary strong
convergence. No domination or monotonicity assumption is needed. -/
theorem localizedTraceWeight_le_iSup_strong [l.NeBot]
    (Y:J→OrbitOp (Γ:=Γ) D)(B:OrbitOp (Γ:=Γ) D)
    (hStrong:∀v,Tendsto (fun j=>Y j v) l (𝓝 (B v))):
    localizedTraceWeight D hD B≤⨆j,localizedTraceWeight D hD (Y j) := by
  rw [localizedTraceWeight_eq]
  apply iSup_le
  intro S
  apply iSup_le
  intro F
  have hlim:Tendsto (fun j=>localTraceSum D hD (Y j) S F) l
      (𝓝 (localTraceSum D hD B S F)) := by
    unfold localTraceSum
    apply tendsto_finset_sum
    intro t ht
    let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
    exact (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_const.inner continuous_id))).continuousAt.tendsto.comp (hStrong v)
  apply le_of_tendsto' hlim
  intro i
  apply le_trans _ (le_iSup (fun i=>localizedTraceWeight D hD (Y i)) i)
  rw [localizedTraceWeight_eq]
  exact le_iSup_of_le S (le_iSup (localTraceSum D hD (Y i) S) F)
end Trace
end
end R407
