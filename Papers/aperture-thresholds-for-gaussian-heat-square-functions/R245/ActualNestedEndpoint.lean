import R245.ActualNestedSign
import R245.ActualHeatScale
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma heatR_mono_bounded {d:ℕ} (t:ℝ) (ht:0≤t) {g h:HeatSpace d→ℝ}
    (hg:Measurable g) (hh:Measurable h) (M:ℝ) (hM:0≤M)
    (hgb:∀ y,|g y|≤M) (hhb:∀ y,|h y|≤M) (hle:∀ y,g y≤h y) (x:HeatSpace d):
    heatR t g x≤heatR t h x:=by
  by_cases h0:t=0
  · simpa [heatR,h0] using hle x
  have hp:=lt_of_le_of_ne ht (Ne.symm h0)
  unfold heatR
  rw [if_neg h0,if_neg h0]
  exact integral_mono (heatR_bounded_integrable t hp hg M hM hgb x)
    (heatR_bounded_integrable t hp hh M hM hhb x)
    (fun y=>mul_le_mul_of_nonneg_left (hle y) (heatKernel_nonneg _ _ _))

lemma heatR_constant {d:ℕ} (t:ℝ) (ht:0≤t) (a:ℝ) (x:HeatSpace d):
    heatR t (fun _=>a) x=a:=by
  by_cases h0:t=0
  · simp [heatR,h0]
  unfold heatR
  rw [if_neg h0,integral_mul_const,heatKernel_mass _ _ (lt_of_le_of_ne ht (Ne.symm h0)),one_mul]

lemma HeatSmoothFamily.evolve_continuousOn {d:ℕ} {T:ℝ} (H:HeatSmoothFamily d T)
    (c:ℝ) (hc:0<c)
    (hH:ContinuousOn (fun p:ℝ×HeatSpace d=>H.val p.1 p.2) (Icc 0 T×ˢ (univ:Set (HeatSpace d))))
    (M:ℝ) (hM:0≤M) (hHb:∀ s∈Icc 0 T,∀ x,|H.val s x|≤M):
    ContinuousOn (fun p:ℝ×HeatSpace d=>(H.evolve c hc).val p.1 p.2) (Icc 0 T×ˢ (univ:Set (HeatSpace d))) :=
  heatR_joint_continuousOn _ (fun s=>c*s) (continuous_const.mul continuous_id).continuousOn
    (fun s hs=>mul_nonneg hc.le hs.1) H.val H.valM hH M hM hHb

theorem nested_heat_endpoint {d:ℕ} {T p c ρ:ℝ}
    (hT:0<T) (hp:1<p) (hc:0<c) (hρ:0<ρ) (hcρ:c+ρ=1) (hρp:ρ≤p-1)
    (G:HeatSpace d→ℝ) (hG:Continuous G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M) (x:HeatSpace d):
    heatR (ρ*T) (fun y=>(heatR (c*T) (fun z=>(G z)^(1/p)) y)^2) x ≤
      (heatR T G x)^(2/p):=by
  let H:=heatRootFamily T p hp G hG.measurable ε M he hM hGb
  let V:=H.evolve c hc
  let W:=V.square
  let Φ:=W.evolve ρ hρ
  let S:=Icc (0:ℝ) T
  let D:=S×ˢ (univ:Set (HeatSpace d))
  let α:ℝ:=1/p
  let B:=M^α
  have hα:0<α:=by dsimp[α];positivity
  have hB:0≤B:=Real.rpow_nonneg hM _
  have hGb' (z:HeatSpace d):|G z|≤M:=by rw [abs_of_pos (he.trans_le (hGb z).1)];exact (hGb z).2
  have hHcont:ContinuousOn (fun q:ℝ×HeatSpace d=>H.val q.1 q.2) D:=by
    have hU:=heatR_joint_continuousOn S (fun s=>T-s) (continuous_const.sub continuous_id).continuousOn
      (fun s hs=>sub_nonneg.mpr hs.2) (fun _=>G) (fun _=>hG.measurable)
      (hG.comp continuous_snd).continuousOn M hM (fun _ _=>hGb')
    exact (Real.continuous_rpow_const hα.le).comp_continuousOn hU
  have hHb (s:ℝ) (hs:s∈S) (y:HeatSpace d):|H.val s y|≤B:=by
    change |(heatR (T-s) G y)^α|≤B
    have hu:=heatR_preserves_bounds (T-s) (sub_nonneg.mpr hs.2) hG.measurable he.le hM hGb y
    rw [abs_of_nonneg (Real.rpow_nonneg (he.le.trans hu.1) _)]
    exact Real.rpow_le_rpow (he.le.trans hu.1) hu.2 hα.le
  have hVcont:ContinuousOn (fun q:ℝ×HeatSpace d=>V.val q.1 q.2) D:=
    H.evolve_continuousOn c hc hHcont B hB hHb
  have hVb (s:ℝ) (hs:s∈S) (y:HeatSpace d):|V.val s y|≤B:=by
    change |heatR (c*s) (H.val s) y|≤B
    by_cases h0:s=0
    · simpa [h0,heatR] using hHb s hs y
    exact heatR_bounded _ (mul_pos hc (lt_of_le_of_ne hs.1 (Ne.symm h0))) (H.valM s) B hB (hHb s hs) y
  have hWcont:ContinuousOn (fun q:ℝ×HeatSpace d=>W.val q.1 q.2) D:=hVcont.pow 2
  have hWb (s:ℝ) (hs:s∈S) (y:HeatSpace d):|W.val s y|≤B^2:=by
    change |(V.val s y)^2|≤B^2
    rw [←sq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hVb s hs y) _
  have hΦcont:ContinuousOn (fun q:ℝ×HeatSpace d=>Φ.val q.1 q.2) D:=
    W.evolve_continuousOn ρ hρ hWcont (B^2) (sq_nonneg _) hWb
  have hcont:ContinuousOn (fun s=>Φ.val s x) S:=
    hΦcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs=>⟨hs,mem_univ _⟩)
  have hanti:AntitoneOn (fun s=>Φ.val s x) S:=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · rw [interior_Icc]
      exact fun s hs=>(Φ.dt_actual s hs x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(Φ.dt_actual s hs x).deriv]
      exact nested_heat_dt_nonpos hp hc hρ hcρ hρp G hG.measurable ε M he hM hGb s hs x
  have hm:=hanti (show 0∈S from ⟨le_rfl,hT.le⟩) (show T∈S from ⟨hT.le,le_rfl⟩) hT.le
  change heatR (ρ*T) (fun y=>(heatR (c*T) (fun z=>(heatR (T-T) G z)^α) y)^2) x≤
    heatR (ρ*0) (fun y=>(heatR (c*0) (fun z=>(heatR (T-0) G z)^α) y)^2) x at hm
  simp only [sub_self,sub_zero,mul_zero,show ∀ (g:HeatSpace d→ℝ) x,heatR 0 g x=g x from fun g x=>by simp [heatR]] at hm
  have hn:=heatR_nonneg T G (fun y=>he.le.trans (hGb y).1) x
  rw [←Real.rpow_natCast,←Real.rpow_mul hn,show α*(↑(2:ℕ):ℝ)=2/p by dsimp[α];push_cast;ring] at hm
  exact hm

/-- The sharp Gaussian comparison, with no lower bound on the continuous
nonnegative data. The positive regularization is removed only on the RHS. -/
theorem heatR_hypercontractive {d:ℕ} (p lam t:ℝ) (hp:1<p) (hla:0<lam) (ht:0<t)
    (hcrit:lam/(1+lam)≤p-1) {g:HeatSpace d→ℝ} (hg:Continuous g) (M:ℝ) (hM:0≤M)
    (hgb:∀ y,0≤g y∧g y≤M) (x:HeatSpace d):
    heatR (lam*t) (fun y=>(heatR t g y)^2) x≤(heatR ((1+lam)*t) (fun y=>(g y)^p) x)^(2/p):=by
  let T:ℝ:=(1+lam)*t
  let c:ℝ:=1/(1+lam)
  let ρ:ℝ:=lam/(1+lam)
  have hT:0<T:=by dsimp[T];positivity
  have hc:0<c:=by dsimp[c];positivity
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hcρ:c+ρ=1:=by dsimp[c,ρ];field_simp
  have hcT:c*T=t:=by dsimp[c,T];field_simp
  have hρT:ρ*T=lam*t:=by dsimp[ρ,T];field_simp <;> ring
  have hp':0<p:=by linarith
  let E:=heatR T (fun y=>(g y)^p) x
  have hE:0≤E:=heatR_nonneg _ _ (fun y=>Real.rpow_nonneg (hgb y).1 _) x
  have hgp:Continuous (fun y=>(g y)^p):=(Real.continuous_rpow_const hp'.le).comp hg
  have hgpB (y:HeatSpace d):|(g y)^p|≤M^p:=by
    rw [abs_of_nonneg (Real.rpow_nonneg (hgb y).1 _)]
    exact Real.rpow_le_rpow (hgb y).1 (hgb y).2 hp'.le
  have hgpN (y:HeatSpace d):0≤(g y)^p:=Real.rpow_nonneg (hgb y).1 _
  have hfg (y:HeatSpace d):0≤heatR t g y∧heatR t g y≤M:=
    heatR_preserves_bounds _ ht.le hg.measurable le_rfl hM (fun y=>hgb y) y
  have hreg (e:ℝ) (he:0<e):heatR (lam*t) (fun y=>(heatR t g y)^2) x≤(E+e)^(2/p):=by
    let G:=fun y=>(g y)^p+e
    let B:=M^p+e
    have hG:Continuous G:=hgp.add continuous_const
    have hB:0≤B:=by dsimp[B];positivity
    have hGb (y:HeatSpace d):e≤G y∧G y≤B:=by dsimp[G,B]; exact ⟨by linarith [hgpN y],by linarith [hgpB y,abs_of_nonneg (hgpN y)]⟩
    let H:=fun y=>(G y)^(1/p)
    have hH:Measurable H:=hG.measurable.pow_const _
    have hHn (y:HeatSpace d):0≤H y:=Real.rpow_nonneg (he.le.trans (hGb y).1) _
    have hHb (y:HeatSpace d):H y≤B^(1/p):=Real.rpow_le_rpow (he.le.trans (hGb y).1) (hGb y).2 (by positivity)
    have hle (y:HeatSpace d):g y≤H y:=by
      have h:=Real.rpow_le_rpow (hgpN y) (show (g y)^p≤G y by dsimp[G];linarith) (by positivity:0≤1/p)
      rw [←Real.rpow_mul (hgb y).1,show p*(1/p)=1 by field_simp,Real.rpow_one] at h
      exact h
    let C:=M+B^(1/p)
    have hC:0≤C:=by dsimp[C];positivity
    have hHC (y:HeatSpace d):|H y|≤C:=by rw [abs_of_nonneg (hHn y)];exact (hHb y).trans (by dsimp[C];linarith)
    have hgC (y:HeatSpace d):|g y|≤C:=by rw [abs_of_nonneg (hgb y).1];exact (hgb y).2.trans (by dsimp[C];linarith [Real.rpow_nonneg hB (1/p)])
    have hHf (y:HeatSpace d):0≤heatR t H y∧heatR t H y≤C:=heatR_preserves_bounds _ ht.le hH le_rfl hC
      (fun z=>⟨hHn z,(le_abs_self _).trans (hHC z)⟩) y
    have hmono (y:HeatSpace d):(heatR t g y)^2≤(heatR t H y)^2:=
      pow_le_pow_left₀ (hfg y).1 (heatR_mono_bounded t ht.le hg.measurable hH C hC hgC hHC hle y) _
    have hm:=heatR_mono_bounded (lam*t) (mul_nonneg hla.le ht.le)
      ((heatR_point_measurable t hg.measurable).pow_const 2) ((heatR_point_measurable t hH).pow_const 2)
      (C^2) (sq_nonneg _) (fun y=>by rw [abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (hfg y).1 ((hfg y).2.trans (by dsimp[C];linarith [Real.rpow_nonneg hB (1/p)])) _)
      (fun y=>by rw [abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (hHf y).1 (hHf y).2 _) hmono x
    have hnest:=nested_heat_endpoint hT hp hc hρ hcρ hcrit G hG e B he hB hGb x
    rw [hcT,hρT] at hnest
    have hglinear:heatR T G x=E+e:=by
      change heatR T (fun y=>(g y)^p+e) x=_
      rw [heatR_add_bounded T hT.le hgp.measurable (h:=fun _=>e) measurable_const B hB
        (fun y=>(hgpB y).trans (by dsimp[B];linarith))
        (fun _=>by rw [abs_of_pos he];dsimp[B];linarith [Real.rpow_nonneg hM p]) x,heatR_constant T hT.le]
    rw [hglinear] at hnest
    exact hm.trans hnest
  have hlim:Tendsto (fun n:ℕ=>(E+1/((n:ℝ)+1))^(2/p)) atTop (𝓝 (E^(2/p))):=by
    have hs:Tendsto (fun n:ℕ=>(E+1/((n:ℝ)+1))) atTop (𝓝 E):=by
      have h:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=by
        simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
      simpa using tendsto_const_nhds.add h
    exact (Real.continuous_rpow_const (by positivity:0≤2/p)).continuousAt.tendsto.comp hs
  exact ge_of_tendsto hlim (Eventually.of_forall fun n=>hreg (1/((n:ℝ)+1)) (by positivity))

#print axioms nested_heat_endpoint
#print axioms heatR_hypercontractive
end
end R245
