import R324.ActualHeatJumpUnnormalizedLp
import R324.ActualFiniteWeightedSumJump
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]
def jumpSumC (p:ℝ):ℝ≥0∞:=(geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*4^p
lemma jumpSumC_finite {p:ℝ}(hp:1<p):jumpSumC p≠⊤:=by
  unfold jumpSumC
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (geometricJumpFactor_ne_top (by linarith) (heatJumpR_lt_two hp))) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
lemma normalized_jump_scale (p w u:ℝ)(hp:1<p)(hw:0<w)(hu:0<u):
    (ENNReal.ofReal (u^2))^(p/2)*(ENNReal.ofReal ((w/u)^(2*min 1 (p/2))))^(max 1 (p/2))=
      ENNReal.ofReal (w^p):=by
  have hs:0<p/2:=by linarith
  have hb:0 ≤ max 1 (p/2):=le_trans (by norm_num:0≤(1:ℝ)) (le_max_left _ _)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hs.le,←Real.rpow_natCast,←Real.rpow_mul hu.le,
    show (2:ℕ)*(p/2)=p by push_cast;ring,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hb,←Real.rpow_mul (by positivity),
    show 2*min 1 (p/2)*max 1 (p/2)=p by rw [mul_assoc,min_max_mul_self];ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),←Real.mul_rpow hu.le (by positivity)]
  congr 2
  field_simp
theorem actual_finite_weighted_sum_jump_Lp (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι]
    (a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {p lam:ℝ}(hp:1<p)(hlam:0<lam)
    (hJump:∀j u,0<u→(∫⁻x,(ENNReal.ofReal (u^2)*(finiteJumpCount (a j x) u:ℝ≥0∞))^(p/2) ∂μ)≤
      ENNReal.ofReal ((w j)^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞))^(p/2) ∂μ)≤
      jumpSumC p*ENNReal.ofReal (H^p):=by
  let s:=p/2
  have hs:0<s:=by unfold s;linarith
  letI:MeasurableSpace ι:=⊤
  letI:DiscreteMeasurableSpace ι:=⟨fun _=>trivial⟩
  let ν:Measure ι:=Measure.count
  have hM:∀i,Measurable (fun z:ι×X=>a z.1 z.2 i):=by
    intro i
    exact (measurable_from_prod_countable (f:=fun z:X×ι=>a z.2 z.1 i) (fun j=>ha j i)).comp measurable_swap
  have hI:∀x i,Integrable (fun j=>a j x i) ν:=fun _ _=>Integrable.of_finite
  have hInt:∫⁻j,ENNReal.ofReal (w j) ∂ν=ENNReal.ofReal H:=by
    rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum]
  have hJ:∀ᵐ j ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a j x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w j/u)^(2*min 1 s)):=by
    apply Eventually.of_forall
    intro j u hu
    apply (positiveMoment_le_iff μ hs _ _).2
    have h:=hJump j u hu
    have hm:=jumpCount_ennreal_measurable _ (ha j) u
    change (∫⁻x,(ENNReal.ofReal (u^2)*(finiteJumpCount (a j x) u:ℝ≥0∞))^s ∂μ)≤_ at h
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hm.pow_const s)] at h
    rw [←normalized_jump_scale p (w j) u hp (hw j) hu] at h
    exact (ENNReal.mul_le_mul_left
      (ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (show 0<u^2 by positivity)) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)).1 h
  have h:=actual_weighted_finite_jump_average μ ν (fun z=>a z.1 z.2) hM hI w (measurable_of_countable _) hw H hH hInt
    (r:=heatJumpR p) (s:=s) (lam:=lam/4) (heatJumpR_one_le _) (heatJumpR_lt_two hp) hs (heatJumpR_mul_half hp) (by positivity) hJ
  have he:∀x i,(∫j,a j x i ∂ν)=∑j,a j x i:=fun x i=>integral_count _
  simp_rw [he,show 4*(lam/4)=lam by ring] at h
  have hMo: (∫⁻x,(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞)^s ∂μ)≤
      (ENNReal.ofReal ((H/(lam/4))^(2*min 1 s))*geometricJumpFactor (heatJumpR p) s)^(max 1 s):=
      (positiveMoment_le_iff μ hs _ _).1 h
  have hm:=jumpCount_ennreal_measurable (fun x i=>∑j,a j x i) (fun i=>Finset.measurable_sum _ (fun j _=>ha j i)) lam
  change (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞))^s ∂μ)≤_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hm.pow_const s)]
  refine (mul_le_mul_left' hMo _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [show H/(lam/4)=4*H/lam by ring]
  rw [show (ENNReal.ofReal (lam^2))^s*(ENNReal.ofReal ((4*H/lam)^(2*min 1 s))^(max 1 s)*
      geometricJumpFactor (heatJumpR p) s^(max 1 s))=
      geometricJumpFactor (heatJumpR p) s^(max 1 s)*((ENNReal.ofReal (lam^2))^s*ENNReal.ofReal ((4*H/lam)^(2*min 1 s))^(max 1 s)) by ring]
  rw [normalized_jump_scale p (4*H) lam hp (by positivity) hlam,Real.mul_rpow (by norm_num) hH.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
  unfold jumpSumC
  ring
end
end R324
