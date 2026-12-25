import R248.ActualGaussianTail
import R248.ActualCubeMiddle
import R248.ActualRealHeatSemigroup

/-! True short-time exterior integral. At most two coordinate widths are
enlarged; the polynomial in d from the union and coordinate sum is
absorbed by a cubic elementary Gaussian tail bound at t≤d^-3. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def cubeExterior (d:ℕ):Set (R245.HeatSpace d):={x|∃ i:Fin d,1+1/(d:ℝ)< |x i|}

theorem cubeExterior_measurable (d:ℕ):MeasurableSet (cubeExterior d):=by
  have he:cubeExterior d=⋃ i:Fin d,{x:R245.HeatSpace d|1+1/(d:ℝ)< |x i|}:=by ext x;simp [cubeExterior]
  rw [he];exact MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))

theorem cubeExterior_displacement {d:ℕ} {x y:R245.HeatSpace d} (hx:x∈cubeExterior d) (hy:y∈unitCube d):
    ∃ i:Fin d,1/(d:ℝ)≤ |x i-y i|:=by
  obtain ⟨i,hi⟩:=hx
  refine ⟨i,?_⟩
  have hY:|y i|≤1:=abs_le.mpr (hy i)
  have H:=abs_add_le (x i-y i) (y i)
  rw [sub_add_cancel] at H
  linarith

theorem heatDK_on_cube_ext {n:ℕ} {t:ℝ} (ht:0<t) (j:Fin (n+1))
    {x y:R245.HeatSpace (n+1)} (hx:x∈cubeExterior (n+1)) (hy:y∈unitCube (n+1)):
    |R245.heatDK t j x y|≤(4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t))*
      ∑ i:Fin (n+1),heatTwoWidened t i j x y:=by
  obtain ⟨i,hi⟩:=cubeExterior_displacement hx hy
  have h:=heatDK_tail_bound ht (by positivity : (0:ℝ)≤1/((n+1:ℕ):ℝ)) i j x y hi
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun k:Fin (n+1)=>heatTwoWidened t k j x y) (fun k _=>heatTwoWidened_nonneg _ _ _ _ _) (Finset.mem_univ i)) (by positivity))

theorem cubeInput_outside_zero {d:ℕ} {q:R245.HeatSpace d→ℝ} {y:R245.HeatSpace d} (hy:y∉unitCube d):cubeInput q y=0:=by
  unfold cubeInput
  rw [cubeUniform_indicator,indicator_of_notMem hy,zero_mul]

theorem real_heat_DK_abs_lintegral {d:ℕ} {t:ℝ} (ht:0<t) (j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M) (x:R245.HeatSpace d):
    ENNReal.ofReal |R245.heatR_DK t (cubeInput q) j x|≤
      ∫⁻ y,ENNReal.ofReal |R245.heatDK t j x y| *ENNReal.ofReal |cubeInput q y|:=by
  have hI:Integrable (fun y=>R245.heatDK t j x y*cubeInput q y):=by
    have hm:Measurable (R245.heatDK t j x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht j x).norm.const_mul M).mono' (hm.mul (cubeInput_measurable hq)).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      rw [norm_mul,Real.norm_eq_abs (cubeInput q y)]
      exact (mul_le_mul_of_nonneg_left (cubeInput_abs_le hM hb y) (norm_nonneg _)).trans_eq (by ring)
  unfold R245.heatR_DK
  rw [←Real.norm_eq_abs]
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply le_of_eq
  apply lintegral_congr
  intro y
  rw [Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

theorem heatTwoWidened_lintegral_mass {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d) (y:R245.HeatSpace d):
    ∫⁻ x,ENNReal.ofReal (heatTwoWidened t i j x y)=1:=by
  rw [←ofReal_integral_eq_lintegral_ofReal (heatTwoWidened_integrable ht i j y)
    (Eventually.of_forall fun x=>heatTwoWidened_nonneg _ _ _ _ _),heatTwoWidened_mass ht,ENNReal.ofReal_one]

theorem heatDK_exterior_lintegral_bound {n:ℕ} {t:ℝ} (ht:0<t) (j:Fin (n+1))
    (y:R245.HeatSpace (n+1)) (hy:y∈unitCube (n+1)):
    ∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |R245.heatDK t j x y|≤
      ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞):=by
  let C:ℝ:=(4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t))
  let μ:Measure (R245.HeatSpace (n+1)):=volume.restrict (cubeExterior (n+1))
  let F:Fin (n+1)→R245.HeatSpace (n+1)→ℝ≥0∞:=fun i x=>ENNReal.ofReal (heatTwoWidened t i j x y)
  have hC:0≤C:=by unfold C;positivity
  have hF (i:Fin (n+1)):Measurable (F i):=by
    unfold F
    apply Measurable.ennreal_ofReal
    unfold heatTwoWidened
    apply Finset.measurable_prod
    intro k _
    unfold R245.heat1;fun_prop
  calc
    _≤∫⁻ x,ENNReal.ofReal C*∑ i,F i x ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (cubeExterior_measurable (n+1))] with x hx
      have H:=ENNReal.ofReal_le_ofReal (heatDK_on_cube_ext ht j hx hy)
      change ENNReal.ofReal |R245.heatDK t j x y|≤ENNReal.ofReal (C*∑ i:Fin (n+1),heatTwoWidened t i j x y) at H
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg (fun i _=>heatTwoWidened_nonneg t i j x y)] at H
      exact H
    _=ENNReal.ofReal C*(∑ i,∫⁻ x,F i x ∂μ):=by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _=>hF i)),lintegral_finset_sum _ (fun i _=>hF i)]
    _≤ENNReal.ofReal C*(∑ _i:Fin (n+1),(1:ℝ≥0∞)):=by
      apply mul_le_mul_left'
      apply Finset.sum_le_sum
      intro i _
      exact (lintegral_mono' (Measure.restrict_le_self (s:=cubeExterior (n+1))) (le_refl (F i))).trans_eq
        (heatTwoWidened_lintegral_mass ht i j y)
    _=_:=by simp [C]

theorem cube_heat_small_exterior_slice {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ j,Measurable (q j))
    {M:ℝ} (hM:0≤M) (hb:∀ j y,|q j y|≤M):
    ∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|≤
      ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞)*
        ∑ j:Fin (n+1),∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|:=by
  let μ:Measure (R245.HeatSpace (n+1)):=volume.restrict (cubeExterior (n+1))
  let C:ℝ≥0∞:=ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞)
  let G:Fin (n+1)→R245.HeatSpace (n+1)→R245.HeatSpace (n+1)→ℝ≥0∞:=fun j x y=>
    ENNReal.ofReal |R245.heatDK t j x y| * ENNReal.ofReal |cubeInput (q j) y|
  have hG (j:Fin (n+1)):Measurable (Function.uncurry (G j)):=by
    have hK:Measurable (fun p:R245.HeatSpace (n+1)×R245.HeatSpace (n+1)=>R245.heatDK t j p.1 p.2):=by
      unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    exact ((continuous_abs.measurable.comp hK).ennreal_ofReal).mul
      ((continuous_abs.measurable.comp ((cubeInput_measurable (hq j)).comp measurable_snd)).ennreal_ofReal)
  have hGM (j:Fin (n+1)):Measurable (fun x=>∫⁻ y,G j x y):=
    (hG j).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  have h1:∀ x:R245.HeatSpace (n+1),ENNReal.ofReal |cubeDivergence t q x|≤∑ j,∫⁻ y,G j x y:=by
    intro x
    unfold cubeDivergence
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>abs_nonneg _)]
    exact Finset.sum_le_sum fun j _=>real_heat_DK_abs_lintegral ht j (hq j) hM (hb j) x
  have h2 (j:Fin (n+1)):(∫⁻ x,(∫⁻ y,G j x y) ∂μ)≤C*(∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|):=by
    have hQ:Measurable (fun y:R245.HeatSpace (n+1)=>ENNReal.ofReal |cubeInput (q j) y|):=
      (continuous_abs.measurable.comp (cubeInput_measurable (hq j))).ennreal_ofReal
    rw [lintegral_lintegral_swap (hG j).aemeasurable,←lintegral_const_mul _ hQ]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy:y∈unitCube (n+1)
    · unfold G
      have hm:Measurable (fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal |R245.heatDK t j x y|):=by
        apply Measurable.ennreal_ofReal
        apply continuous_abs.measurable.comp
        unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_right' (heatDK_exterior_lintegral_bound ht j y hy) _
    · have H:cubeInput (q j) y=0:=cubeInput_outside_zero hy
      unfold G
      simp [H]
  calc
    _≤∫⁻ x,(∑ j,∫⁻ y,G j x y) ∂μ:=lintegral_mono h1
    _=∑ j,∫⁻ x,(∫⁻ y,G j x y) ∂μ:=lintegral_finset_sum _ (fun j _=>hGM j)
    _≤∑ j,C*(∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|):=Finset.sum_le_sum fun j _=>h2 j
    _=_:=by rw [←Finset.mul_sum]

theorem exp_neg_le_cubic {u:ℝ} (hu:0<u):Real.exp (-u)≤(3/u)^3:=by
  let v:=u/3
  have hv:0<v:=by dsimp [v];positivity
  have H:v≤Real.exp v:=(le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have H':Real.exp (-v)≤v⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ hv).mpr
    have h:=mul_le_mul_of_nonneg_right H (Real.exp_pos (-v)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    rwa [mul_comm] at h
  have hp:=pow_le_pow_left₀ (Real.exp_pos (-v)).le H' 3
  have he:Real.exp (-u)=(Real.exp (-v))^3:=by
    rw [←Real.exp_nat_mul]
    congr 1
    dsimp [v];ring
  rw [he]
  exact hp.trans_eq (by unfold v;field_simp [hu.ne'] <;> ring)

theorem cube_small_time_point_bound {d:ℕ} (hd:0<d) {t:ℝ} (ht:0<t):
    (Real.sqrt t)⁻¹*((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ)^2≤
      (4*48^3:ℝ)*(d:ℝ)^8*t^2:=by
  have hD:0<(d:ℝ):=Nat.cast_pos.mpr hd
  have hu:0<(1/(d:ℝ))^2/(16*t):=by positivity
  have H:=exp_neg_le_cubic hu
  rw [←neg_div] at H
  have hV:(3/((1/(d:ℝ))^2/(16*t)))^3=(48*(d:ℝ)^2*t)^3:=by field_simp [hD.ne',ht.ne'];ring
  rw [hV] at H
  calc
    _≤(Real.sqrt t)⁻¹*((4/Real.sqrt t)*(48*(d:ℝ)^2*t)^3)*(d:ℝ)^2:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity)) (sq_nonneg _)
    _=_:=by
      field_simp [(Real.sqrt_pos.2 ht).ne']
      ring

theorem cube_small_exterior_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ j,Measurable (q j))
    {M:ℝ} (hM:0≤M) (hb:∀ j y,|q j y|≤M)
    (hsource:∑ j:Fin (n+1),∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|≤((n+1:ℕ):ℝ≥0∞)):
    ∫⁻ t in Ioc (0:ℝ) ((((n+1:ℕ):ℝ)^3)⁻¹),ENNReal.ofReal ((Real.sqrt t)⁻¹)*
      (∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|)≤ENNReal.ofReal (4*48^3:ℝ):=by
  let d:=n+1
  let a:ℝ:=((d:ℝ)^3)⁻¹
  have hd:0<d:=by unfold d;omega
  have hd':0<(d:ℝ):=Nat.cast_pos.mpr hd
  have ha:0<a:=by dsimp [a];positivity
  let K:ℝ:=(4*48^3:ℝ)*(d:ℝ)^8
  have hK:0≤K:=by unfold K;positivity
  have hI:IntervalIntegrable (fun t:ℝ=>K*t^2) volume 0 a:=by
    exact (continuous_const.mul (continuous_id.pow (2:ℕ))).intervalIntegrable _ _
  calc
    _≤∫⁻ t in Ioc (0:ℝ) a,ENNReal.ofReal (K*t^2):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hS:=cube_heat_small_exterior_slice ht.1 q hq hM hb
      have H:=mul_le_mul_left' (hS.trans (mul_le_mul_left' hsource _)) (ENNReal.ofReal ((Real.sqrt t)⁻¹))
      have he:ENNReal.ofReal ((Real.sqrt t)⁻¹)*
        (ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ≥0∞)*(d:ℝ≥0∞))=
        ENNReal.ofReal ((Real.sqrt t)⁻¹*((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ)^2):=by
        rw [←ENNReal.ofReal_natCast d,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1;ring
      exact H.trans (he.trans_le (ENNReal.ofReal_le_ofReal (cube_small_time_point_bound hd ht.1)))
    _=ENNReal.ofReal (K*(a^3/3)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hI)
        (Eventually.of_forall fun t=>mul_nonneg hK (sq_nonneg _)),←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,integral_pow]
      norm_num
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      have hd1:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
      have H:K*(a^3/3)=(4*48^3:ℝ)/(3*d):=by
        dsimp [K,a]
        field_simp [hd'.ne'];ring
      rw [H]
      exact div_le_self (by norm_num) (by linarith)

end
end R248.Actual
