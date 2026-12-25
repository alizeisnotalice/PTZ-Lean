import R136.ShiftedWitness
import R136.BVAffine
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

lemma localL1_mono {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} {D E:Set (BVSpace d)}
    (hDE:D⊆E) (hu:IntegrableOn u E volume) (hus:∀ n,IntegrableOn (us n) E volume)
    (hT:Tendsto (fun n=>∫ x in E,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0) :=by
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  exact integral_mono_measure (Measure.restrict_mono hDE (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm

lemma ballAvg_tendsto_localL1 {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (z:BVSpace d) {s:ℝ} (hs:0<s) (hu:IntegrableOn u (ball z s) volume)
    (hus:∀ n,IntegrableOn (us n) (ball z s) volume)
    (hT:Tendsto (fun n=>∫ x in ball z s,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>ballAvg (us n) z s) atTop (𝓝 (ballAvg u z s)) :=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>(∫ x in ball z s,‖us n x-u x‖)/(volume (ball z s)).toReal)
  · intro n
    simpa only [Real.norm_eq_abs] using ballAvg_sub_abs_le (hus n) hu
  · simpa using hT.div_const (volume (ball z s)).toReal

/-- The nonconstant nature of the axial profile is forced by a strictly
positive amount of actual (normalized) variation in a smaller ball. -/
lemma genuine_profile_nonconstant {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R)
    (hu:IntegrableOn u (ball 0 R) volume) (hus:∀ n,IntegrableOn (us n) (ball 0 R) volume)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hc:0< c) (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (F:ℝ→ℝ) (hF:Monotone F) (hprofile:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):
    ∃ t b:ℝ,t∈Ioo (-r) r ∧ b∈Ioo (-r) r ∧ F t<F b:=by
  by_contra! H
  have hr:0< r:=hr₀.trans hsmall
  have heq(t:ℝ) (ht:t∈Ioo (-r) r):F t=F 0:=by
    have h0:0∈Ioo (-r) r:=⟨by linarith,hr⟩
    exact le_antisymm (H 0 t h0 ht) (H t 0 ht h0)
  have hconst:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F 0:=by
    filter_upwards [hprofile,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hxB
    exact hx.trans (heq _ (axialCoord_mem e he hxB))
  let φ:ContDiffBump (0:BVSpace d):=⟨r₀,(r₀+r)/2,hr₀,by linarith⟩
  have hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (φ:BVSpace d→ℝ):=φ.contDiff
  have hK:HasCompactSupport (φ:BVSpace d→ℝ):=φ.hasCompactSupport
  have hs:tsupport (φ:BVSpace d→ℝ)⊆ball (0:BVSpace d) r:=by
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [φ];linarith)
  have hpos:∀ x:BVSpace d,0 ≤ φ x:=φ.nonneg'
  have hge:∀ x∈ball (0:BVSpace d) r₀,1 ≤ φ x:=fun x hx=>le_of_eq (φ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm
  have H':c ≤  -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e):=
    axialDistribution_positive_test G husloc measurableSet_ball measurableSet_ball (ball_subset_ball (hsmall.trans hR).le)
      hu hus hT e he herr hmass φ hC hK (hs.trans (ball_subset_ball hR.le)) hpos hge
  have heqTest:(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(∫ x,F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e):=by
    rw [←test_action_indicator_same u _ _ hs,←test_action_indicator_same (fun _=>F 0) _ _ hs]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator u) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>u x*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator (fun _=>F 0)) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [hconst] with x hx
    simp [hx]
  rw [heqTest,integral_const_mul,integral_test_deriv_zero _ hC hK e,mul_zero,neg_zero] at H'
  exact hc.not_le H'

/-- The actual blow-up contradiction, including local L¹ convergence, axial
profile and the shifted-ball/truncation step. The normalized data are actual
functions and finite gradient measures. No contact/detachment proposition,
coarea formula, or abstract profile is assumed. -/
theorem actual_blowup_contradiction {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (huLoc:LocallyIntegrable u volume)
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀ α c:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R) (hα:0<α) (hc:0< c)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 R\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 R→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let B:=ball (0:BVSpace d) R
  have hu:IntegrableOn u B volume:=localIntegrable_ball huLoc 0 R
  have hus(n:ℕ):IntegrableOn (us n) B volume:=localIntegrable_ball (husloc n) 0 R
  have haxial:=axialDistribution_of_L1_polar_limit G husloc measurableSet_ball hu hus hT e he herr
  have hr:0< r:=hr₀.trans hsmall
  obtain ⟨F,hF,hLeft,hprofile⟩:=axialDistribution_left_profile huLoc hr hR e he haxial
  have hnc:=genuine_profile_nonconstant G husloc hr₀ hsmall hR hu hus hT e he herr hc hmass F hF hprofile
  obtain ⟨k,t,l,H⟩:=shifted_profile_witness F hF hLeft e he hα hr hnc
  dsimp only at H
  obtain ⟨ht,hl,hla,hQ,hD,hAdmiss,hNC⟩:=H
  let s:=dyadicRadius k
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let D:=ball y₀ (s*α/2)
  let Q:=ball z s
  have hs:0<s:=dyadicRadius_pos _
  have hρ:0<s*α/2:=by positivity
  have hDB:D⊆B:=hD.trans (ball_subset_ball hR.le)
  have hQB:Q⊆B:=hQ.trans (ball_subset_ball hR.le)
  have hQeq:∀ᵐ x ∂volume.restrict Q,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hQ (le_refl _)) hprofile
  have hDeq:∀ᵐ x ∂volume.restrict D,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hD (le_refl _)) hprofile
  have hAvgEq:ballAvg u z s=ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    unfold ballAvg
    rw [integral_congr_ae hQeq]
  have hla':l< ballAvg u z s:=by rw [hAvgEq];exact hla
  have HT:=ballAvg_tendsto_localL1 z hs (hu.mono_set hQB) (fun n=>(hus n).mono_set hQB) (localL1_mono hQB hu hus hT)
  have Hgt:∀ᶠ n:ℕ in atTop,l< ballAvg (us n) z s-err n k:= by
    have H:=HT.sub (hErr k)
    simp only [sub_zero] at H
    exact H.eventually (Ioi_mem_nhds hla')
  have HG:∀ᶠ n:ℕ in atTop,∀ y∈A n∩D,∃ a:ℝ,l ≤ a ∧ strongApproxValue (us n) y a:=by
    filter_upwards [Hgt] with n hn y hy
    have H:=hAdmiss y hy.2
    have H':=hfail n y hy.1 k z H.1 (H.2.trans (ball_subset_ball hR.le))
    exact ⟨L n y,by linarith,hgood n y hy.1⟩
  have HB:Tendsto (fun n=>(G n).mass (D\(A n∩D))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _=>zero_le _) _
    intro n
    apply measure_mono
    intro x hx
    exact ⟨hDB hx.1,fun h=>hx.2 ⟨h,hx.1⟩⟩
  obtain ⟨K,hK⟩:=truncation_under_local_L1_convergence y₀ hρ husloc G (hu.mono_set hDB)
    (fun n=>(hus n).mono_set hDB) (localL1_mono hDB hu hus hT)
    (fun n=>A n∩D) (fun n=>(hA n).inter measurableSet_ball) l HG HB
  apply hNC
  refine ⟨K,?_⟩
  filter_upwards [hK,hDeq] with x hx hx'
  simpa only [←hx'] using hx

end
end R136
