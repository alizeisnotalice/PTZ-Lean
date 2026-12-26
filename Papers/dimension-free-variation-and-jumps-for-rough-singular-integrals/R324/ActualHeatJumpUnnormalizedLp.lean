import R324.ActualHeatSequenceJumpLp
import R324.ActualSublinearInterpolation
import R324.ActualShortOffsetAELimit
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
lemma boundedData_power_finite {f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖f x‖^p))≠⊤:=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  have hI:Integrable (fun x=>‖f x‖^p):=by
    apply (hi.norm.const_mul (M^(p-1))).mono' (hm.norm.pow_const p).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hExp:‖f x‖^(p-1)≤M^(p-1):=Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith)
    calc
      _=‖f x‖^(p-1+1):=by congr 1;ring
      _=‖f x‖^(p-1)*‖f x‖:=by rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith:0≤p-1) (by norm_num:0≤(1:ℝ)),Real.rpow_one]
      _≤_:=mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)).symm ▸ ENNReal.ofReal_ne_top

lemma min_max_mul_self (s:ℝ):min 1 s*max 1 s=s:=by
  rcases le_total 1 s with h|h
  · rw [min_eq_left h,max_eq_right h,one_mul]
  · rw [min_eq_right h,max_eq_left h,mul_one]
def heatJumpUnnormalizedC (p:ℝ):ℝ≥0∞:=
  (2*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*16^p*heatAdaptiveLpC p
lemma heatJumpUnnormalizedC_finite {p:ℝ}(hp:1<p):heatJumpUnnormalizedC p≠⊤:=by
  have hR:=heatJumpR_lt_two hp
  unfold heatJumpUnnormalizedC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (by norm_num) (geometricJumpFactor_ne_top (by linarith) hR)))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) (heatAdaptiveLpC_ne_top p)

lemma heatJump_normalization (p lam J:ℝ)(hp:1<p)(hlam:0<lam)(hJ:0<J):
    (ENNReal.ofReal (lam^2))^(p/2)*
      (2*ENNReal.ofReal ((J/(lam/8))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))=
      (2*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*ENNReal.ofReal ((8*J)^p):=by
  let s:=p/2
  let a:=min 1 s
  let b:=max 1 s
  let c:=geometricJumpFactor (heatJumpR p) s
  have hs:0<s:=by unfold s;linarith
  have ha:0≤a:=le_min (by norm_num) hs.le
  have hb:0≤b:=le_trans (by norm_num:0≤(1:ℝ)) (le_max_left _ _)
  change (ENNReal.ofReal (lam^2))^s*(2*ENNReal.ofReal ((J/(lam/8))^(2*a))*c)^b=
    (2*c)^b*ENNReal.ofReal ((8*J)^p)
  rw [show (2:ℝ≥0∞)*ENNReal.ofReal ((J/(lam/8))^(2*a))*c=
     (2*c)*ENNReal.ofReal ((J/(lam/8))^(2*a)) by ring,
    ENNReal.mul_rpow_of_nonneg _ _ hb,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hb,
    ←Real.rpow_mul (by positivity),show (2*a)*b=p by unfold a b s;rw [mul_assoc,min_max_mul_self];ring,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hs.le,
    ←Real.rpow_natCast,←Real.rpow_mul hlam.le,show (2:ℕ)*s=p by unfold s;push_cast;ring]
  rw [show ENNReal.ofReal (lam^p)*((2*c)^b*ENNReal.ofReal ((J/(lam/8))^p))=
    (2*c)^b*(ENNReal.ofReal (lam^p)*ENNReal.ofReal ((J/(lam/8))^p)) by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),←Real.mul_rpow hlam.le (by positivity)]
  congr 3
  field_simp [hlam.ne'] <;> ring

theorem actual_complex_heat_jump_unnormalized_Lp {N:ℕ}(t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hf:BoundedData volume f){p lam:ℝ}(hp:1<p)(hlam:0<lam):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>heatConvolution (t i) f x) lam:ℝ≥0∞))^(p/2))≤
       heatJumpUnnormalizedC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let s:=p/2
  have hs:0<s:=by unfold s;linarith
  let E:=heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))
  have hEt:E≠⊤:=ENNReal.mul_ne_top (heatAdaptiveLpC_ne_top p) (boundedData_power_finite hf hp)
  let e:=fun n:ℕ=>E+ENNReal.ofReal (1/((n:ℝ)+1))
  let J:=fun n:ℕ=>2*(e n).toReal^(1/p)
  have hEpos:∀n,0<e n:=fun n=>(ENNReal.ofReal_pos.mpr (by positivity)).trans_le le_add_self
  have hEt':∀n,e n≠⊤:=fun n=>ENNReal.add_ne_top.mpr ⟨hEt,ENNReal.ofReal_ne_top⟩
  have hJ:∀n,0<J n:=fun n=>mul_pos (by norm_num) (Real.rpow_pos_of_pos (ENNReal.toReal_pos (ne_of_gt (hEpos n)) (hEt' n)) _)
  have heJ:∀n,ENNReal.ofReal ((J n/2)^p)=e n:=by
    intro n
    unfold J
    rw [mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num: (2:ℝ)≠0),←Real.rpow_mul ENNReal.toReal_nonneg,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],Real.rpow_one,ENNReal.ofReal_toReal (hEt' n)]
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let F:=fun x=>(finiteJumpCount (fun i=>heatConvolution (t i) f x) lam:ℝ≥0∞)
  have hmF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>heatConvolution_measurable_actual (t i) hmf) _
  have hBd:∀n,(∫⁻x,(ENNReal.ofReal (lam^2)*F x)^s)≤
      (2*geometricJumpFactor (heatJumpR p) s)^(max 1 s)*16^p*e n:=by
    intro n
    have hHeat:=actual_complex_heat_sequence_jump_Lp t ht hmf hif hB hlam (hJ n) hp
      (show E≤ENNReal.ofReal ((J n/2)^p) by rw [heJ];exact le_self_add)
    have hMoment: (∫⁻x,(F x)^s)≤(2*ENNReal.ofReal ((J n/(lam/8))^(2*min 1 s))*geometricJumpFactor (heatJumpR p) s)^(max 1 s):=
      (positiveMoment_le_iff volume hs F _).1 hHeat
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hmF.pow_const s)]
    refine (mul_le_mul_left' hMoment _).trans_eq ?_
    rw [heatJump_normalization p lam (J n) hp hlam (hJ n)]
    have hN:ENNReal.ofReal ((8*J n)^p)=16^p*e n:=by
      rw [show (8*J n)=16*(J n/2) by ring,Real.mul_rpow (by norm_num) (by positivity),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),heJ,
        ←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
    rw [hN]
    ring
  have heLim:Tendsto e atTop (𝓝 E):=by
    have ht:Tendsto (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [e] using tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  unfold heatJumpUnnormalizedC
  change (∫⁻x,(ENNReal.ofReal (lam^2)*F x)^s)≤_
  have hC:((2*geometricJumpFactor (heatJumpR p) s)^(max 1 s)*16^p:ℝ≥0∞)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by norm_num)
      (geometricJumpFactor_ne_top hs (heatJumpR_lt_two hp)))) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
  refine (ge_of_tendsto (ENNReal.Tendsto.const_mul heLim (Or.inr hC)) (Eventually.of_forall hBd)).trans_eq ?_
  unfold E
  ring
end
end R324
