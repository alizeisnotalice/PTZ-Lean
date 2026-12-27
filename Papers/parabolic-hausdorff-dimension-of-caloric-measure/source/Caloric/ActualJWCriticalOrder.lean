import Caloric.ActualJWGreenOneForm
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Genuine isolated critical zero and normalized log derivative.
On a connected exterior of a compact probability carrier, the
actual Cauchy transform is not identically zero by its infinity
estimate. Therefore its interior zeros have finite positive analytic
order. Their exact coefficient is recovered from the analytic
factorization, without an assumed critical-count theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real

theorem jwCauchy_analyticOn_exterior (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K):AnalyticOnNhd ℂ (jwCauchy μ K) Kᶜ:=
  (jwCauchy_differentiableOn_exterior μ hK).analyticOnNhd hK.isClosed.isOpen_compl

theorem jwCauchy_exterior_nonzero (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){R:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R):
    ∃z∉K,jwCauchy μ K z≠0:=by
  let s:ℝ:=4*R+1
  let z:ℂ:=(s:ℂ)
  have hs:0<s:=by unfold s;positivity
  have hNorm:‖z‖=s:=by simp [z,Complex.norm_real,Real.norm_of_nonneg hs.le]
  have hz:z∉K:=by
    intro h
    have h':=hRad z h
    rw [hNorm] at h'
    unfold s at h'
    linarith
  have hErr:=jwCauchy_scaled_error μ hK hMass hR hRad
    (by rw [hNorm];exact hs) (by rw [hNorm];unfold s;linarith)
  refine ⟨z,hz,?_⟩
  intro h0
  rw [h0,mul_zero,zero_sub,norm_neg,norm_one,hNorm] at hErr
  have h':s≤2*R:=by
    simpa using (le_div_iff₀ hs).mp hErr
  unfold s at h'
  linarith

theorem jwCauchy_critical_finite_order (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)(hConn:IsPreconnected Kᶜ)
    {R:ℝ}(hR:0≤R)(hRad:∀a∈K,‖a‖≤R)
    {ξ:ℂ}(hξ:ξ∉K)(hZero:jwCauchy μ K ξ=0):
    ∃m:ℕ,0<m ∧ analyticOrderAt (jwCauchy μ K) ξ=m ∧
      ∃g:ℂ→ℂ,AnalyticAt ℂ g ξ ∧ g ξ≠0 ∧
        jwCauchy μ K =ᶠ[𝓝 ξ] (fun w=>(w-ξ)^m*g w):=by
  let C:=jwCauchy μ K
  have hAna:=jwCauchy_analyticOn_exterior μ hK
  have hTop:analyticOrderAt C ξ≠⊤:=by
    intro h
    have he:=analyticOrderAt_eq_top.mp h
    obtain ⟨z,hz,hNe⟩:=jwCauchy_exterior_nonzero μ hK hMass hR hRad
    exact hNe (hAna.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConn hξ he hz)
  let m:=analyticOrderNatAt C ξ
  have hmEq:analyticOrderAt C ξ=m:=(Nat.cast_analyticOrderNatAt hTop).symm
  have hm:0<m:=by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hmEq
    exact ((hAna ξ hξ).analyticOrderAt_eq_zero.mp hmEq) hZero
  obtain ⟨g,hg,hgNe,hEq⟩:=((hAna ξ hξ).analyticOrderAt_eq_natCast).mp hmEq
  exact ⟨m,hm,hmEq,g,hg,hgNe,hEq.mono (fun w hw=>by simpa [smul_eq_mul] using hw)⟩

/-- The actual normalized logarithmic derivative tends to the
integer order. The factorization is a classical analytic local law
provided by analyticOrderAt, not a prescribed winding value. -/
theorem jw_local_logderivative_order {C:ℂ→ℂ}{ξ:ℂ}{m:ℕ}
    (hm:0<m){g:ℂ→ℂ}(hg:AnalyticAt ℂ g ξ)(hgNe:g ξ≠0)
    (hf:C=ᶠ[𝓝 ξ] fun w=>(w-ξ)^m*g w):
    Tendsto (fun z=>(z-ξ)*deriv C z/C z) (𝓝[≠] ξ) (𝓝 (m:ℂ)):=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  subst m
  let F:=fun z:ℂ=>((k+1:ℕ):ℂ)+(z-ξ)*deriv g z/g z
  have hC:ContinuousAt F ξ:=by
    unfold F
    exact continuousAt_const.add
      (((continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt).div hg.continuousAt hgNe)
  have hF:Tendsto F (𝓝[≠] ξ) (𝓝 ((k+1:ℕ):ℂ)):=by
    simpa [F] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have hgn:∀ᶠz in 𝓝 ξ,g z≠0:=
    hg.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hgNe)
  have hAnalytic:∀ᶠz in 𝓝 ξ,AnalyticAt ℂ g z:=hg.eventually_analyticAt
  have hEq:∀ᶠ z in 𝓝[≠] ξ,(z-ξ)*deriv C z/C z=F z:=by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds,
      hf.deriv.filter_mono nhdsWithin_le_nhds,
      hgn.filter_mono nhdsWithin_le_nhds,hAnalytic.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] ξ,z∈({ξ}:Set ℂ)ᶜ)]
      with z hz hdz hn hzA hzξ
    have hne:z-ξ≠0:=sub_ne_zero.mpr hzξ
    have hDeriv:=(((hasDerivAt_id z).sub_const ξ).pow (k+1)).mul hzA.differentiableAt.hasDerivAt
    have hd:deriv (fun w:ℂ=>(w-ξ)^(k+1)*g w) z=
        (k+1:ℕ)*(z-ξ)^k*g z+(z-ξ)^(k+1)*deriv g z:=by
      have he: ((fun x:ℂ=>id x-ξ)^(k+1)*g)=(fun w:ℂ=>(w-ξ)^(k+1)*g w):=rfl
      have H:=hDeriv.deriv
      rw [he] at H
      simpa using H
    rw [hdz,hd,hz]
    unfold F
    rw [pow_succ]
    field_simp [hne,hn,pow_ne_zero k hne]
    <;> ring
  exact hF.congr' (hEq.mono fun z hz=>hz.symm)

/-- True actual Cauchy derivative version at an isolated exterior
critical point, with the exact finite order as coefficient. -/
theorem jwCauchy_local_logderivative_order (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){ξ:ℂ}(hξ:ξ∉K){m:ℕ}(hm:0<m)
    {g:ℂ→ℂ}(hg:AnalyticAt ℂ g ξ)(hgNe:g ξ≠0)
    (hf:jwCauchy μ K=ᶠ[𝓝 ξ] (fun w=>(w-ξ)^m*g w)):
    Tendsto (fun z=>(z-ξ)*jwCauchyDeriv μ K z/jwCauchy μ K z)
      (𝓝[≠] ξ) (𝓝 (m:ℂ)):=by
  have hEq:jwCauchyDeriv μ K=ᶠ[𝓝 ξ]deriv (jwCauchy μ K):=by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hξ] with z hz
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hz
    exact (jwCauchy_hasDerivAt μ hK hδ hSep).deriv.symm
  refine (jw_local_logderivative_order hm hg hgNe hf).congr' ?_
  filter_upwards [hEq.filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz]

end Caloric.Actual
