import R17.ActualSignedHalfBands
import R17.CubeCutoff
import R17.BVOpenLocality
import R136.BVLocalCutoffMass
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine local cutoff of a mean-subtracted signed BV function, with
support in the (5/2)-fold cube and mass measured in the triple cube. -/
theorem actual_mean_cube_cutoff_budget {g:X d→ℝ}(hg:LocallyIntegrable g volume)
    (G:PolarGradient univ g)(c:X d){r:ℝ}(hr:0<r):
    let m:=realCubeMean g c ((11/4)*r)
    let w:=fun x=>cubeCutoff c r x*(g x-m)
    Integrable w volume ∧
    ∃ W:PolarGradient univ w,
      W.mass univ≤ENNReal.ofReal (3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))*G.mass (openCube c (3*r)):=by
  let m:=realCubeMean g c ((11/4)*r)
  let v:=fun x=>g x-m
  let φ:=cubeCutoff c r
  let w:=fun x=>φ x*v x
  let B:=openCube c ((11/4)*r)
  let B':=openCube c (3*r)
  let K:=closedCube c ((5/2)*r)
  have hC:=annularCutoffC_pos
  have hv:LocallyIntegrable v volume:=datum_sub_const_locallyIntegrable hg m
  let V:=subtractConstantPolar hg G m
  have hφ:=cubeCutoff_smooth c r
  have hφK:=cubeCutoff_compact c hr
  have hS:tsupport φ⊆K:=by
    exact cubeCutoff_support c hr
  have hφb(x:X d):‖φ x‖≤1:=by
    rw [Real.norm_of_nonneg (cubeCutoff_range c r x).1]
    exact (cubeCutoff_range c r x).2
  have hw:Integrable w volume:=compact_cutoff_integrable hv hφ.continuous hφK
  obtain ⟨W,hW⟩:=actualBV_cutoff_mass_bound hv V hφ hφK (closedCube_isClosed c ((5/2)*r)).measurableSet hS 1 zero_le_one hφb
  have hKsub:K⊆B':=closedCube_subset_openCube c (by linarith)
  have hGi:G.mass B'≠⊤:=(measure_mono (subset_univ _)).trans_lt G.finite |>.ne
  have hGi':G.mass K≠⊤:=(measure_mono (subset_univ _)).trans_lt G.finite |>.ne
  have hGM:(V.mass K).toReal≤(G.mass B').toReal:=ENNReal.toReal_mono hGi (measure_mono hKsub)
  have hInt:Integrable (fun x=>|v x|) (volume.restrict B):=(localIntegrable_cube hv c ((11/4)*r)).abs
  have hp:=bv_poincare_cube hg G c (by positivity:0<(11/4)*r) (show (11/4)*r<3*r by linarith)
  change (∫⁻ x in B,ENNReal.ofReal |v x|)≤(2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*((11/4)*r)))*G.mass B' at hp
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>abs_nonneg _),
    ←show ENNReal.ofReal ((2:ℝ)^d)=(2:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat],←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_toReal hGi,←ENNReal.ofReal_mul (by positivity)] at hp
  have hp':(∫x in B,|v x|)≤(2:ℝ)^d*((11/2)*(d:ℝ)*r)*(G.mass B').toReal:=by
    have H:=(ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(2:ℝ)^d*((d:ℝ)*(2*((11/4)*r)))*(G.mass B').toReal)).mp hp
    simpa only [show (d:ℝ)*(2*((11/4)*r))=(11/2)*(d:ℝ)*r by ring] using H
  have hder(i:Fin d):(∫ x,|v x*fderiv ℝ φ x (EuclideanSpace.single i 1)|)≤
      annularCutoffC*11*(d:ℝ)^2*2^d*(G.mass B').toReal:=by
    let e:=EuclideanSpace.single i (1:ℝ)
    have he:‖e‖=1:=by simp [e]
    let E:=fun x=>|v x*fderiv ℝ φ x e|
    let T:=2*(d:ℝ)*annularCutoffC/r
    have hT:0≤T:=by positivity
    have hE:Integrable E volume:=(local_test_product_integrable hv φ (hφ.of_le (by norm_num)) hφK e).abs
    have hJ:Integrable (B.indicator (fun x=>T*|v x|)) volume:=(integrable_indicator_iff (openCube_measurable _ _)).mpr (hInt.const_mul T)
    have hP:∀x,E x≤B.indicator (fun x=>T*|v x|) x:=by
      intro x
      by_cases hx:x∈B
      · rw [indicator_of_mem hx]
        unfold E
        rw [abs_mul,mul_comm (|v x|)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have H:=cubeCutoff_deriv_bound c hr x e
        simpa only [he,mul_one,T,φ] using H
      · rw [indicator_of_notMem hx]
        have hnot:x∉closedCube c ((5/2)*r):=by
          intro hy
          apply hx
          exact closedCube_subset_openCube c (by linarith) hy
        unfold E φ
        rw [cubeCutoff_deriv_zero_outside c hr hnot,ContinuousLinearMap.zero_apply,mul_zero,abs_zero]
    calc
      _=∫x,E x:=rfl
      _≤∫x,B.indicator (fun x=>T*|v x|) x:=integral_mono hE hJ hP
      _=T*(∫x in B,|v x|):=by rw [integral_indicator (openCube_measurable _ _),integral_const_mul]
      _≤T*((2:ℝ)^d*((11/2)*(d:ℝ)*r)*(G.mass B').toReal):=mul_le_mul_of_nonneg_left hp' hT
      _=_:=by unfold T;field_simp;ring
  refine ⟨hw,W,hW.trans ?_⟩
  calc
    _≤∑ i:Fin d,ENNReal.ofReal (3*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal):=by
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      linarith [hGM,hder i]
    _=ENNReal.ofReal (3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))*G.mass B':=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
      rw [show (d:ℝ)*(3*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal)=
        3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal by ring,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hGi]

end
end R17
