import R136.ActualBlowupContradiction
import R136.BVRescale
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

lemma datum_sub_const_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (m:ℝ):
    LocallyIntegrable (fun x=>u x-m) volume:=hu.sub (locallyIntegrable_const _)

def subtractConstantPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (m:ℝ):PolarGradient univ (fun x=>u x-m):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=G.polar
           polar_measurable:=G.polar_measurable
           polar_unit:=G.polar_unit
           ibp:=?_ }
  intro φ hφ hK hs v
  simp_rw [sub_mul]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v),
    integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero,sub_zero]
  exact G.ibp φ hφ hK hs v

lemma strongApproxValue_sub_const {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L) (m:ℝ):strongApproxValue (fun x=>u x-m) x (L-m):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  congr 2
  ring

lemma ballAvg_sub_const {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (z:BVSpace d) {s:ℝ} (hs:0< s) (m:ℝ):ballAvg (fun x=>u x-m) z s=ballAvg u z s-m:=by
  let μ:=volume.restrict (ball z s)
  have hI:Integrable u μ:=localIntegrable_ball hu z s
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=z) (r:=s))⟩
  have hV:0<(volume (ball z s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume z hs).ne' measure_ball_lt_top.ne
  unfold ballAvg
  rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]
  field_simp [hV.ne']
  rfl

lemma polar_fixed_direction_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e e':BVSpace d) (D:Set (BVSpace d)):
    (∫ x in D,‖G.polar x-e‖ ∂G.mass) ≤ (∫ x in D,‖G.polar x-e'‖ ∂G.mass)+‖e'-e‖*(G.mass D).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [←mul_comm ((G.mass D).toReal),←show (∫ _x in D,‖e'-e‖ ∂G.mass)=(G.mass D).toReal*‖e'-e‖ by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]]
  rw [←integral_add (polar_error_integrable G e' D) (integrable_const _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e' D).add (integrable_const _))
  apply Eventually.of_forall
  intro x
  exact norm_sub_le_norm_sub_add_norm_sub _ e' _

/-- A normalized bad sequence cannot exist, without assuming a compactness
or limiting-profile receiver. Only actual data on a fixed ball and genuine
small bad-set/polar errors enter. -/
theorem no_normalized_bad_sequence {d:ℕ} [Nonempty (Fin d)]
    (us:ℕ→BVSpace d→ℝ) (G:∀ n,PolarGradient univ (us n))
    (hu:∀ n,LocallyIntegrable (us n) volume) (es:ℕ→BVSpace d) (he:∀ n,‖es n‖=1)
    {α c:ℝ} (hα:0<α) (hc:0<c)
    (hmassUp:∀ n,(G n).mass (ball 0 1) ≤ 1)
    (hmassLow:∀ n,c ≤ ((G n).mass (ball 0 (1/2))).toReal)
    (herr:Tendsto (fun n=>∫ x in ball 0 1,‖(G n).polar x-es n‖ ∂(G n).mass) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 1\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 1→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let s:ℝ:=15/16
  let R:ℝ:=7/8
  let r:ℝ:=3/4
  let m:=fun n=>realBallMean (us n) 0 s
  let v:=fun n x=>us n x-m n
  let H:∀ n,PolarGradient univ (v n):=fun n=>subtractConstantPolar (hu n) (G n) (m n)
  have hv(n:ℕ):LocallyIntegrable (v n) volume:=datum_sub_const_locallyIntegrable (hu n) (m n)
  have hI(n:ℕ):IntegrableOn (v n) (ball 0 s) volume:=localIntegrable_ball (hv n) 0 s
  have hL1(n:ℕ):(∫ x in ball 0 s,‖v n x‖) ≤ (2:ℝ)^d*(2*s):=by
    have HH:=bv_poincare_ball (hu n) (G n) (0:BVSpace d) (by dsimp [s];norm_num:0< s) (by dsimp [s];norm_num:s< 1)
    have HE:ENNReal.ofReal (∫ x in ball 0 s,‖v n x‖)=(∫⁻ x in ball 0 s,ENNReal.ofReal |us n x-m n|):=by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hI n)]
      simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs,v]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity:0 ≤ (2:ℝ)^d*(2*s))).mp
    rw [HE]
    refine HH.trans ?_
    rw [ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ 2^d),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_left' (hmassUp n) _).trans_eq (mul_one _)
  obtain ⟨e,heS,ι,hι,heT⟩:=(isCompact_sphere (0:BVSpace d) 1).tendsto_subseq (fun n=>by simpa [mem_sphere,dist_zero_right] using he n)
  have he1:‖e‖=1:=by simpa [mem_sphere,dist_zero_right] using heS
  obtain ⟨u,j,hj,huI,huT⟩:=bv_local_compactness (v ∘ ι) (fun n=>hv _) (fun n=>H (ι n)) (0:BVSpace d)
    (r:=R) (s:=s) (R:=1) (M:=(2:ℝ)^d*(2*s)) (N:=1)
    (by dsimp [s,R];norm_num) (by dsimp [s];norm_num) (by positivity) (by norm_num)
    (fun n=>hL1 _) (fun n=>by simpa [H,subtractConstantPolar] using hmassUp (ι n))
  let ρ:=ι ∘ j
  have hρ:StrictMono ρ:=hι.comp hj
  let B:=ball (0:BVSpace d) R
  let w:=B.indicator u
  have hwI:Integrable w volume:=(integrable_indicator_iff measurableSet_ball).mpr huI
  have hwT:Tendsto (fun n=>∫ x in B,‖v (ρ n) x-w x‖) atTop (𝓝 0):=by
    have hEq(n:ℕ):(∫ x in B,‖v (ρ n) x-w x‖)=(∫ x in B,‖v (ι (j n)) x-u x‖):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx
      simp [w,B,hx,ρ]
    simp_rw [hEq]
    exact huT
  have herr':Tendsto (fun n=>∫ x in B,‖(H (ρ n)).polar x-e‖ ∂(H (ρ n)).mass) atTop (𝓝 0):=by
    have HB:B⊆ball (0:BVSpace d) 1:=ball_subset_ball (by dsimp [R];norm_num)
    have H0:Tendsto (fun n=>∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ (herr.comp hρ.tendsto_atTop)
      intro n
      exact integral_mono_measure (Measure.restrict_mono HB (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) (polar_error_integrable (G (ρ n)) (es (ρ n)) _)
    have He:Tendsto (fun n=>‖es (ρ n)-e‖) atTop (𝓝 0):=by
      have HT:=heT.comp hj.tendsto_atTop
      simpa [Function.comp_def,ρ,←dist_eq_norm] using HT.dist (tendsto_const_nhds (x:=e))
    have HU:Tendsto (fun n=>(∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass)+‖es (ρ n)-e‖) atTop (𝓝 0):=by
      simpa using H0.add He
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ HU
    intro n
    change (∫ x in B,‖(G (ρ n)).polar x-e‖ ∂(G (ρ n)).mass) ≤ _
    refine (polar_fixed_direction_error (G (ρ n)) e (es (ρ n)) B).trans ?_
    apply add_le_add_left
    have hm:((G (ρ n)).mass B).toReal ≤ 1:=by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono HB).trans (hmassUp (ρ n)))
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _) |>.trans_eq (mul_one _)
  have hbad':Tendsto (fun n=>(H (ρ n)).mass (B\A (ρ n))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbad.comp hρ.tendsto_atTop) (fun _=>zero_le _) _
    intro n
    change (G (ρ n)).mass (B\A (ρ n)) ≤ _
    exact measure_mono (Set.diff_subset_diff_left (ball_subset_ball (by dsimp [R];norm_num)))
  apply actual_blowup_contradiction (u:=w) (us:=v ∘ ρ) hwI.locallyIntegrable (fun n=>H (ρ n)) (fun n=>hv _)
    (R:=R) (r:=r) (r₀:=1/2) (α:=α) (c:=c) (by norm_num) (by dsimp [r];norm_num) (by dsimp [r,R];norm_num)
    hα hc hwT e he1 herr' (fun n=>hmassLow (ρ n)) (A ∘ ρ) (fun n=>hA _) (fun n x=>L (ρ n) x-m (ρ n))
    (fun n y hy=>strongApproxValue_sub_const (hgood (ρ n) y hy) (m (ρ n))) hbad' (fun n k=>err (ρ n) k)
    (fun k=>(hErr k).comp hρ.tendsto_atTop)
  intro n y hy k z hz hball
  change ballAvg (fun x=>us (ρ n) x-m (ρ n)) z (dyadicRadius k) ≤ _
  rw [ballAvg_sub_const (hu (ρ n)) z (dyadicRadius_pos k)]
  have H':=hfail (ρ n) y hy k z hz (hball.trans (ball_subset_ball (by dsimp [R];norm_num)))
  linarith

end
end R136
