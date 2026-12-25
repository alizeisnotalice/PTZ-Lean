import R248.ActualCubeFreeze
import R248.ActualCubeLowerReceiver
import R248.ActualShellCount
import R248.ActualShellDerivativeBridge

/-! Complete physical cube lower receiver conditional only on the
actual angular response and derivative estimates from §5, which are
proved independently by the spherical branch. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem cubeShell_frozen_approx {n:ℕ} (hd:256≤n+1) (K:ℕ) {L:ℝ}
    (hL:0<L) (hLd:L≤Real.sqrt ((n+1:ℕ):ℝ))
    (hfreq:∀ k∈range K,shellFrequency .cube k≤L)
    (hsep:1+8/Real.sqrt ((n+1:ℕ):ℝ)<1+(1/1000:ℝ)/L^2)
    (a:ℕ→ℝ→ℝ) {c₀ C₀ C₁ E₀:ℝ} (hc₀:0<c₀) (hC₀:0<C₀) (hC₁:0≤C₁) (hE:0≤E₀)
    (hCoeff:∀ s:ℝ,|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→ ∀ k∈range K,c₀≤a k s ∧ a k s≤C₀)
    (hLip:∀ s t:ℝ,|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→|t-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→
      ∀ k∈range K,|a k s-a k t|≤C₁*(1+Real.sqrt ((n+1:ℕ):ℝ)*shellFrequency .cube k)*|s-t|)
    (hResponse:∀ (s:ℝ) (u:UnitSphere (n+1)),0≤s→|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→
      |Real.sqrt ((n+1:ℕ):ℝ)*u.1 0|≤4→
        ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube (Real.sqrt (((n+1:ℕ):ℝ)/3)) K)
              ((Real.sqrt (((n+1:ℕ):ℝ)/3)*s) • u.1)-
          ((1-(Real.sqrt ((n+1:ℕ):ℝ)*u.1 0)^2/((n+1:ℕ):ℝ))*
             ∑ k∈range K,a k s*Real.sin (shellFrequency .cube k*(Real.sqrt ((n+1:ℕ):ℝ)*u.1 0)):ℝ)‖≤E₀):
    let hr:0<Real.sqrt (((n+1:ℕ):ℝ)/3):=by positivity
    let f:=shellInput (n:=n) .cube K hr
    ∀ᵐ v∂cubeProb n,v∈transverseGood n→ ∀ᵐ t∂intervalProb,|t|≤transverseHalfWidth v→
      ‖riesz (0:Fin (n+1)) f (cubePoint n (t,v))-
          (frozenLacunary K (fun k=>a k (Real.sqrt (transverseSquare v))) (Real.pi/transverseHalfWidth v*t):ℂ)‖≤
      E₀+30*C₀+20*C₁:=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  let r₀:=Real.sqrt (d/3)
  have hr:0<r₀:=by positivity
  let f:=shellInput (n:=n) .cube K hr
  let g:=riesz (0:Fin (n+1)) f
  let ω:=shellFrequency .cube
  have hdR:256≤d:=by unfold d;exact_mod_cast hd
  have hd0:0<d:=by positivity
  have hsd:0<Real.sqrt d:=Real.sqrt_pos.2 hd0
  have hD2:Real.sqrt d≤d:=(Real.sqrt_le_iff.mpr ⟨hd0.le,by nlinarith⟩)
  have hSum:∑ k∈range K,ω k≤2*Real.sqrt d:=by
    have H:=shellFrequency_sum_bound .cube K hL.le hfreq
    change (∑ k∈range K,ω k)≤_ at H
    exact H.trans (by linarith [hLd])
  have hK:(K:ℝ)≤2*Real.sqrt d:=by
    have H:(K:ℝ)≤∑ k∈range K,ω k:=by
      calc
        _=∑ _k∈range K,(1:ℝ):=by simp
        _≤_:=Finset.sum_le_sum fun k _=>shellFrequency_ge_one .cube k
    exact H.trans hSum
  have hKdiv:(K:ℝ)/d≤2:=(div_le_iff₀ hd0).mpr (hK.trans (mul_le_mul_of_nonneg_left hD2 (by norm_num)))
  have hSumdiv:(∑ k∈range K,ω k)/d≤2:=(div_le_iff₀ hd0).mpr (hSum.trans (mul_le_mul_of_nonneg_left hD2 (by norm_num)))
  have hRootSum:Real.sqrt d*(∑ k∈range K,ω k)/d≤2:=by
    apply (div_le_iff₀ hd0).mpr
    have H:=mul_le_mul_of_nonneg_left hSum hsd.le
    rw [←mul_assoc,mul_comm (Real.sqrt d) (2:ℝ),mul_assoc,←pow_two,Real.sq_sqrt hd0.le] at H
    exact H
  have hAE:=shellInput_off_support (n:=n) .cube K hr hL hfreq hsep
  have hAEprob:=euclideanCubeProb_ae hAE
  have hP:∀ᵐ q∂(intervalProb.prod (cubeProb n)),‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→
    g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q):=
    (cubePoint_preserving n).quasiMeasurePreserving.tendsto_ae.eventually hAEprob
  have hMP:MeasurableSet {q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→
    g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=by
    have hA:MeasurableSet {q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d}:=
      measurableSet_le ((continuous_norm.measurable.comp (cubePoint n).measurable).div_const _) measurable_const
    have hC:MeasurableSet {q:ℝ×R245.HeatSpace n|g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=
      measurableSet_eq_fun ((Lp.stronglyMeasurable g).measurable.comp (cubePoint n).measurable)
        ((convolution_measurable_actual (classicalKernel_measurable _) (shellTest_measurable .cube r₀ K)).comp (cubePoint n).measurable)
    have hEq:{q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→ g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}=
      {q|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d}ᶜ∪{q|g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=by ext q;simp [imp_iff_not_or]
    rw [hEq]
    exact hA.compl.union hC
  have hSect:∀ᵐ v∂cubeProb n,∀ᵐ t∂intervalProb,‖cubePoint n (t,v)‖/r₀≤1+8/Real.sqrt d→
      g (cubePoint n (t,v))=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n (t,v)):=
    (Measure.ae_ae_comm hMP).mp ((Measure.ae_prod_iff_ae_ae hMP).mp hP)
  filter_upwards [hSect,cubeProb_ae_mem n] with v hvSect hvCube
  intro hvGood
  let s₀:=Real.sqrt (transverseSquare v)
  let α:=transverseHalfWidth v
  have hα:=transverseHalfWidth_bounds hd hvGood
  have h₀:|s₀-1|≤4/Real.sqrt d:=(transverseGood_sqrt_deviation hvGood).le
  filter_upwards [hvSect] with t htEq
  intro htα
  have ht:|t|≤1:=htα.trans hα.2
  let s:=Real.sqrt (s₀^2+(3/d)*t^2)
  let z:=Real.sqrt 3*t/s
  let z₀:=Real.sqrt 3*t/s₀
  have Hgeo:=cube_transverse_freeze_geometry hdR h₀ ht
  change 0<s₀ ∧ 0<s ∧ s₀≤s ∧ |s-s₀|≤3/d ∧ |z-z₀|≤12/d ∧ |s-1|≤8/Real.sqrt d ∧ |z|≤|z₀| ∧ 1≤Real.sqrt 3/s₀ at Hgeo
  obtain ⟨hs₀,hs,hs_ge,hDiff,hZDiff,hNear,hz0,_⟩:=Hgeo
  have hN:‖cubePoint n (t,v)‖/r₀=s:=by
    have H:=cubePoint_norm_transverse t v hvCube
    have hN2:(‖cubePoint n (t,v)‖/r₀)^2=s^2:=by
      rw [H]
      unfold s s₀
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (show 0≤transverseSquare v from mul_nonneg (by positivity) (cubeSquareSum_nonneg v))]
    exact (sq_eq_sq₀ (div_nonneg (norm_nonneg _) hr.le) hs.le).mp hN2
  have hNpos:0<‖cubePoint n (t,v)‖:=by
    have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [ (div_eq_iff hr.ne').mp hN]
    rw [H]
    positivity
  let u:UnitSphere (n+1):=⟨(‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hNpos),inv_mul_cancel₀ hNpos.ne']⟩
  have hY:(r₀*s) • u.1=cubePoint n (t,v):=by
    change (r₀*s) • ((‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v))=_
    rw [smul_smul,show r₀*s*(‖cubePoint n (t,v)‖)⁻¹=1 by
      have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [(div_eq_iff hr.ne').mp hN]
      rw [←H,mul_inv_cancel₀ hNpos.ne'],one_smul]
  have hzEq:Real.sqrt d*u.1 0=z:=by
    have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [(div_eq_iff hr.ne').mp hN]
    have HH:=cubePoint_scaled_coordinate t v hs H
    change Real.sqrt d*((‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v)) 0=_
    rw [PiLp.smul_apply,smul_eq_mul]
    unfold z
    rw [←HH]
    ring
  have hz₀:|z₀|≤1:=by
    unfold z₀
    rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hs₀]
    apply (div_le_iff₀ hs₀).mpr
    change |t|≤s₀/Real.sqrt 3 at htα
    have H:Real.sqrt 3*|t|≤s₀:=by
      have H:|t| *Real.sqrt 3≤s₀:=(le_div_iff₀ (by positivity : 0<Real.sqrt 3)).mp htα
      linarith
    linarith
  have hz:|z|≤1:=hz0.trans hz₀
  have hTrue:g (cubePoint n (t,v))=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) ((r₀*s) • u.1):=by
    rw [hY]
    exact htEq (by rw [hN];linarith [(abs_le.mp hNear).2])
  let P:=∑ k∈range K,a k s*Real.sin (ω k*z)
  let P₀:=∑ k∈range K,a k s₀*Real.sin (ω k*z₀)
  have hNear₀:|s₀-1|≤8/Real.sqrt d:=by
    refine h₀.trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) hsd.le
  have hAP:∀ k∈range K,|a k s|≤C₀:=fun k hk=>by
    have H:=hCoeff s hNear k hk
    rw [abs_of_nonneg (hc₀.le.trans H.1)]
    exact H.2
  have hP:|P|≤C₀*K:=by
    unfold P
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _k∈range K,C₀:=Finset.sum_le_sum fun k hk=>by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hAP k hk)
      _=_:=by simp [mul_comm]
  have hA₀:∀ k∈range K,|a k s₀|≤C₀:=fun k hk=>by
    have H:=hCoeff s₀ hNear₀ k hk
    rw [abs_of_nonneg (hc₀.le.trans H.1)]
    exact H.2
  let e:=fun k=>C₁*(1+Real.sqrt d*ω k)*(3/d)
  have he:∀ k∈range K,|a k s-a k s₀|≤e k:=by
    intro k hk
    apply le_trans (hLip s s₀ hNear hNear₀ k hk)
    exact mul_le_mul_of_nonneg_left hDiff (by have :=shellFrequency_pos .cube k;positivity)
  have hES:∑ k∈range K,e k≤12*C₁:=by
    unfold e
    simp_rw [show ∀ k:ℕ,C₁*(1+Real.sqrt d*ω k)*(3/d)=C₁*3*((1+Real.sqrt d*ω k)/d) from fun k=>by ring]
    rw [←Finset.mul_sum,←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_one,add_div]
    have H:=add_le_add hKdiv hRootSum
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤C₁*3)).trans_eq (by ring)
  have hPP:|P-P₀|≤12*C₁+24*C₀:=by
    have H:=freeze_sine_coefficients_weighted ω (fun k=>a k s) (fun k=>a k s₀) e hC₀.le hZDiff
        (fun k _=>(shellFrequency_pos .cube k).le) he hA₀
    change |P-P₀|≤(∑ k∈range K,e k)+C₀*(12/d)*∑ k∈range K,ω k at H
    exact H.trans (add_le_add hES (by
      rw [show C₀*(12/d)*(∑ k∈range K,ω k)=12*C₀*((∑ k∈range K,ω k)/d) by ring]
      exact (mul_le_mul_of_nonneg_left hSumdiv (by positivity :0≤12*C₀)).trans_eq (by ring)))
  have hRP:‖g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ)‖≤E₀:=by
    rw [hTrue]
    have H:=hResponse s u hs.le hNear (hzEq.symm ▸ (hz.trans (by norm_num : (1:ℝ)≤4)))
    change ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) ((r₀*s) • u.1)-
      ((1-(Real.sqrt d*u.1 0)^2/d)*∑ k∈range K,a k s*Real.sin (ω k*(Real.sqrt d*u.1 0)):ℝ)‖≤E₀ at H
    rw [hzEq] at H
    exact H
  have hFactor:|(1-z^2/d)*P-P|≤2*C₀:=by
    rw [show (1-z^2/d)*P-P= -(z^2/d)*P by ring,abs_mul,abs_neg,abs_of_nonneg (div_nonneg (sq_nonneg _) hd0.le)]
    have hz2:z^2≤1:=by rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq (by norm_num)
    have HH:z^2/d≤1/d:=div_le_div_of_nonneg_right hz2 hd0.le
    have H:=mul_le_mul HH hP (abs_nonneg _) (by positivity :0≤1/d)
    exact H.trans (by rw [show (1/d)*(C₀*(K:ℝ))=C₀*((K:ℝ)/d) by ring];exact (mul_le_mul_of_nonneg_left hKdiv hC₀.le).trans_eq (by ring))
  have hFinal:‖g (cubePoint n (t,v))-(P₀:ℂ)‖≤E₀+30*C₀+20*C₁:=by
    have H:=norm_sub_le (g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ)) ((P₀:ℂ)-((1-z^2/d)*P:ℝ))
    have hEq:(g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ))-((P₀:ℂ)-((1-z^2/d)*P:ℝ))=g (cubePoint n (t,v))-(P₀:ℂ):=by ring
    rw [hEq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at H
    have HT:=abs_sub_le ((1-z^2/d)*P) P P₀
    linarith [H,hRP,HT,hPP,hFactor]
  have hLac:P₀=frozenLacunary K (fun k=>a k s₀) (Real.pi/α*t):=by
    unfold P₀ frozenLacunary R248.Lacunary.lacunarySinSum
    apply Finset.sum_congr rfl
    intro k hk
    congr 2
    unfold ω shellFrequency z₀ α transverseHalfWidth
    push_cast
    field_simp [hs₀.ne',(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne']
    ring
  change ‖g (cubePoint n (t,v))-(frozenLacunary K (fun k=>a k s₀) (Real.pi/α*t):ℂ)‖≤_
  rw [←hLac]
  exact hFinal

end
end R248.Actual
