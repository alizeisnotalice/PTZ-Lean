import R248.ActualCubePoincare

/-! The true transverse law of the cube. Use a bounded observable globally
which equals the coordinate square on the actual uniform cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeProb_eq_restrict (d:ℕ):
    cubeProb d=ENNReal.ofReal ((1/2:ℝ)^d) • volume.restrict (unitCube d):=by
  unfold cubeProb
  have he:(fun x:R245.HeatSpace d=>ENNReal.ofReal (cubeUniform x))=
      (unitCube d).indicator (fun _=>ENNReal.ofReal ((1/2:ℝ)^d)):=funext fun x=>by
    rw [cubeUniform_indicator]
    by_cases hx:x∈unitCube d <;> simp [hx]
  rw [he,withDensity_indicator (unitCube_measurable d),withDensity_const]

theorem cubeProb_ae_mem (d:ℕ):∀ᵐ x ∂cubeProb d,x∈unitCube d:=by
  rw [cubeProb_eq_restrict]
  exact Measure.ae_smul_measure (ae_restrict_mem (unitCube_measurable d)) _

def unitSquare (x:ℝ):ℝ:=min (x^2) 1

theorem unitSquare_measurable:Measurable unitSquare:=by unfold unitSquare;exact ((continuous_id.pow 2).min continuous_const).measurable

theorem unitSquare_nonneg (x:ℝ):0≤unitSquare x:=le_min (sq_nonneg _) zero_le_one
theorem unitSquare_le_one (x:ℝ):unitSquare x≤1:=min_le_right _ _
theorem unitSquare_eq {x:ℝ} (hx:x∈intervalI):unitSquare x=x^2:=by
  unfold unitSquare
  apply min_eq_left
  change -1≤x ∧ x≤1 at hx
  nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]

theorem interval_square_mean:∫ x,unitSquare x ∂intervalProb=1/3:=by
  have H:∀ᵐ x ∂intervalProb,unitSquare x=x^2:=intervalProb_ae_mem.mono (fun x hx=>unitSquare_eq hx)
  rw [integral_congr_ae H,intervalProb_integral_eq]
  rw [show intervalI=Icc (-1:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_pow]
  norm_num

theorem interval_square_second:∫ x,(unitSquare x)^2 ∂intervalProb=1/5:=by
  have H:∀ᵐ x ∂intervalProb,(unitSquare x)^2=x^4:=intervalProb_ae_mem.mono (fun x hx=>by rw [unitSquare_eq hx];ring)
  rw [integral_congr_ae H,intervalProb_integral_eq]
  rw [show intervalI=Icc (-1:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_pow]
  norm_num

def cubeSquareSum {n:ℕ} (v:R245.HeatSpace n):ℝ:=∑ j:Fin n,unitSquare (v j)

theorem cubeSquareSum_measurable (n:ℕ):Measurable (cubeSquareSum (n:=n)):=
  Finset.measurable_sum _ (fun j _=>unitSquare_measurable.comp (measurable_pi_apply j))

theorem cubeSquareSum_nonneg {n:ℕ} (v:R245.HeatSpace n):0≤cubeSquareSum v:=Finset.sum_nonneg fun j _=>unitSquare_nonneg _
theorem cubeSquareSum_le {n:ℕ} (v:R245.HeatSpace n):cubeSquareSum v≤n:=by
  unfold cubeSquareSum
  exact (Finset.sum_le_sum (fun _ _=>unitSquare_le_one _)).trans_eq (by simp)

theorem cubeSquareSum_split {n:ℕ} (s:ℝ) (v:R245.HeatSpace n):
    cubeSquareSum ((splitCoord (0:Fin (n+1))).symm (s,v))=unitSquare s+cubeSquareSum v:=by
  unfold cubeSquareSum
  rw [Fin.sum_univ_succ]
  rw [splitCoord_symm_same]
  rfl

theorem cubeSquareSum_mean (n:ℕ):∫ v,cubeSquareSum v ∂cubeProb n=(n:ℝ)/3:=by
  induction n with
  | zero=>simp [cubeSquareSum]
  | succ n ih=>
    rw [cubeProb_section_integral (0:Fin (n+1)) (cubeSquareSum_measurable (n+1)) (Nat.cast_nonneg _) (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)]
    have hSec:∀ v:R245.HeatSpace n,cubeSectionMean (0:Fin (n+1)) cubeSquareSum v=1/3+cubeSquareSum v:=by
      intro v
      unfold cubeSectionMean
      simp_rw [cubeSquareSum_split]
      rw [integral_add (bounded_prob_integrable unitSquare_measurable zero_le_one (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)) (integrable_const _),interval_square_mean,integral_const]
      simp
    simp_rw [hSec]
    rw [integral_add (integrable_const _) (bounded_prob_integrable (cubeSquareSum_measurable n) (Nat.cast_nonneg _) (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)),integral_const,ih]
    simp only [measureReal_univ_eq_one,one_smul,Nat.cast_succ]
    ring

theorem cubeSquareSum_centered_second (n:ℕ):
    ∫ v,(cubeSquareSum v-(n:ℝ)/3)^2 ∂cubeProb n=(n:ℝ)*(4/45):=by
  induction n with
  | zero=>simp [cubeSquareSum]
  | succ n ih=>
    let F:=fun v:R245.HeatSpace n=>cubeSquareSum v-(n:ℝ)/3
    have hF (v:R245.HeatSpace n):|F v| ≤ 2*(n:ℝ):=by
      unfold F
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤(n:ℝ)/3)]
      linarith [cubeSquareSum_le v]
    have hM:Measurable (fun v:R245.HeatSpace (n+1)=>(cubeSquareSum v-((n+1:ℕ):ℝ)/3)^2):=
      ((cubeSquareSum_measurable _).sub_const _).pow_const _
    have hb:∀ v:R245.HeatSpace (n+1),|(cubeSquareSum v-((n+1:ℕ):ℝ)/3)^2| ≤ (2*((n+1:ℕ):ℝ))^2:=by
      intro v
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤((n+1:ℕ):ℝ)/3)]
      linarith [cubeSquareSum_le v]
    rw [cubeProb_section_integral (0:Fin (n+1)) hM (sq_nonneg _) hb]
    let g:=fun x:ℝ=>unitSquare x-1/3
    have hg:Integrable g intervalProb:=(bounded_prob_integrable unitSquare_measurable zero_le_one
      (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)).sub (integrable_const _)
    have hg2:Integrable (fun x=>g x^2) intervalProb:=bounded_prob_integrable (unitSquare_measurable.sub_const _ |>.pow_const (2:ℕ)) (by norm_num:0≤(4:ℝ))
      (fun x=>by rw [abs_of_nonneg (sq_nonneg _)];unfold g;nlinarith [unitSquare_nonneg x,unitSquare_le_one x,mul_nonneg (unitSquare_nonneg x) (sub_nonneg.mpr (unitSquare_le_one x))])
    have hg0:∫ x,g x ∂intervalProb=0:=by
      unfold g
      rw [integral_sub (bounded_prob_integrable unitSquare_measurable zero_le_one
        (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)) (integrable_const _),interval_square_mean,integral_const]
      simp
    have hgV:∫ x,g x^2 ∂intervalProb=4/45:=by
      have H:=realVariance_centered (μ:=intervalProb) unitSquare_measurable zero_le_one
          (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)
      unfold realVariance at H
      rw [interval_square_mean,interval_square_second] at H
      unfold g
      linarith
    have hSec:∀ v:R245.HeatSpace n,cubeSectionMean (0:Fin (n+1)) (fun x=>(cubeSquareSum x-((n+1:ℕ):ℝ)/3)^2) v=4/45+F v^2:=by
      intro v
      unfold cubeSectionMean
      simp_rw [cubeSquareSum_split,Nat.cast_succ,show ∀ s:ℝ,(unitSquare s+cubeSquareSum v-((n:ℝ)+1)/3)^2=
        g s^2+2*F v*g s+F v^2 from fun s=>by unfold g F;ring]
      let U:ℝ→ℝ:=fun x=>g x^2
      let V:ℝ→ℝ:=fun x=>2*F v*g x
      let W:ℝ→ℝ:=fun _=>F v^2
      change (∫ s,(U+V) s+W s ∂intervalProb)=_
      rw [integral_add (show Integrable (U+V) intervalProb from hg2.add (hg.const_mul _)) (show Integrable W intervalProb from integrable_const _)]
      change (∫ s,U s+V s ∂intervalProb)+(∫ s,W s ∂intervalProb)=_
      rw [integral_add (show Integrable U intervalProb from hg2) (show Integrable V intervalProb from hg.const_mul _)]
      unfold U V W
      rw [integral_const_mul,integral_const,hg0,hgV]
      simp
    simp_rw [hSec]
    rw [integral_add (integrable_const _) (bounded_prob_integrable (((cubeSquareSum_measurable n).sub_const _).pow_const (2:ℕ)) (sq_nonneg _)
      (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hF v) 2)),integral_const]
    change _+(∫ v,(cubeSquareSum v-(n:ℝ)/3)^2 ∂cubeProb n)=_
    rw [ih,Nat.cast_succ]
    simp <;> ring


def transverseSquare {n:ℕ} (v:R245.HeatSpace n):ℝ:=3/((n+1:ℕ):ℝ)*cubeSquareSum v

def transverseGood (n:ℕ):Set (R245.HeatSpace n):=
  {v|(transverseSquare v-1)^2<16/((n+1:ℕ):ℝ)}

theorem transverseGood_measurable (n:ℕ):MeasurableSet (transverseGood n):=
  measurableSet_lt (((measurable_const.mul (cubeSquareSum_measurable n)).sub_const _).pow_const (2:ℕ)) measurable_const

theorem transverseSquare_mean_error (n:ℕ):
    ∫ v,(transverseSquare v-1)^2 ∂cubeProb n≤1/((n+1:ℕ):ℝ):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0<d:=by positivity
  let F:=fun v:R245.HeatSpace n=>cubeSquareSum v-(n:ℝ)/3
  have hF:Measurable F:=(cubeSquareSum_measurable n).sub_const _
  have hB:∀ v,|F v| ≤ 2*(n:ℝ):=by
    intro v
    unfold F
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤(n:ℝ)/3)]
    linarith [cubeSquareSum_le v]
  have hI:=bounded_prob_integrable (μ:=cubeProb n) hF (by positivity : 0≤2*(n:ℝ)) hB
  have hI2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg _)
    (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hB v) 2)
  have hMean:∫ v,F v ∂cubeProb n=0:=by
    unfold F
    rw [integral_sub (bounded_prob_integrable (cubeSquareSum_measurable n) (Nat.cast_nonneg _)
      (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)) (integrable_const _),cubeSquareSum_mean,integral_const]
    simp
  have he:∀ v:R245.HeatSpace n,(transverseSquare v-1)^2=(3/d)^2*F v^2-(6/d^2)*F v+1/d^2:=by
    intro v
    unfold transverseSquare F
    change (3/d*cubeSquareSum v-1)^2=_
    have dn:d=(n:ℝ)+1:=by unfold d;push_cast;rfl
    field_simp [hd.ne']
    rw [dn]
    ring
  simp_rw [he]
  let U:R245.HeatSpace n→ℝ:=fun x=>(3/d)^2*F x^2
  let V:R245.HeatSpace n→ℝ:=fun x=>(6/d^2)*F x
  let W:R245.HeatSpace n→ℝ:=fun _=>1/d^2
  change (∫ v,(U-V) v+W v ∂cubeProb n)≤_
  rw [integral_add (show Integrable (U-V) (cubeProb n) from (hI2.const_mul _).sub (hI.const_mul _)) (show Integrable W (cubeProb n) from integrable_const _)]
  change (∫ v,U v-V v ∂cubeProb n)+(∫ v,W v ∂cubeProb n)≤_
  rw [integral_sub (show Integrable U (cubeProb n) from hI2.const_mul _) (show Integrable V (cubeProb n) from hI.const_mul _)]
  unfold U V W
  rw [integral_const_mul,integral_const_mul,hMean,integral_const]
  have hV:∫ v,F v^2 ∂cubeProb n=(n:ℝ)*(4/45):=cubeSquareSum_centered_second n
  rw [hV]
  simp only [measureReal_univ_eq_one,one_smul,mul_zero,sub_zero]
  change (3/d)^2*((n:ℝ)*(4/45))+1/d^2≤1/d
  have dn:d=(n:ℝ)+1:=by unfold d;push_cast;rfl
  calc
    _=((4/5:ℝ)*(n:ℝ)+1)/d^2:=by ring
    _≤d/d^2:=div_le_div_of_nonneg_right (by rw [dn];nlinarith [Nat.cast_nonneg (α:=ℝ) n]) (sq_nonneg _)
    _=1/d:=by field_simp [hd.ne'];ring

theorem transverseGood_probability (n:ℕ):
    15/16≤(cubeProb n).real (transverseGood n):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0<d:=by positivity
  let F:=fun v:R245.HeatSpace n=>(transverseSquare v-1)^2
  have hF:Measurable F:=((measurable_const.mul (cubeSquareSum_measurable n)).sub_const _).pow_const _
  have hB:∀ v,|F v| ≤ 16:=by
    intro v
    have h0:0≤transverseSquare v:=mul_nonneg (by positivity) (cubeSquareSum_nonneg v)
    have h1:transverseSquare v≤3:=by
      unfold transverseSquare
      have H:3/d*cubeSquareSum v≤3/d*(n:ℝ):=mul_le_mul_of_nonneg_left (cubeSquareSum_le v) (by positivity)
      refine H.trans ?_
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      unfold d
      push_cast
      linarith
    unfold F
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hI:=bounded_prob_integrable (μ:=cubeProb n) hF (by norm_num) hB
  have H:=mul_meas_ge_le_integral_of_nonneg (μ:=cubeProb n)
      (Eventually.of_forall fun v=>show 0≤F v from sq_nonneg _) hI (16/d)
  have hE:=transverseSquare_mean_error n
  have hEq:{v:R245.HeatSpace n|16/d≤F v}=(transverseGood n)ᶜ:=by ext v;simp [transverseGood,F,d,not_lt]
  rw [hEq] at H
  have hP:=H.trans hE
  change 16/d*(cubeProb n).real (transverseGood n)ᶜ≤1/d at hP
  have hQ: (cubeProb n).real (transverseGood n)ᶜ≤1/16:=by
    have HH:=mul_le_mul_of_nonneg_right hP hd.le
    field_simp [hd.ne'] at HH
    linarith
  have hs:=measureReal_add_measureReal_compl (μ:=cubeProb n) (transverseGood_measurable n)
  rw [measureReal_univ_eq_one] at hs
  linarith

theorem transverseGood_sqrt_deviation {n:ℕ} {v:R245.HeatSpace n} (h:v∈transverseGood n):
    |Real.sqrt (transverseSquare v)-1| < 4/Real.sqrt ((n+1:ℕ):ℝ):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0<d:=by positivity
  have hs:0≤transverseSquare v:=mul_nonneg (by positivity) (cubeSquareSum_nonneg v)
  have H:|transverseSquare v-1| < 4/Real.sqrt d:=by
    change (transverseSquare v-1)^2<16/d at h
    have hR:0<4/Real.sqrt d:=by positivity
    have he:(4/Real.sqrt d)^2=16/d:=by rw [div_pow,Real.sq_sqrt hd.le];norm_num
    exact abs_lt_of_sq_lt_sq (by rw [he];exact h) hR.le
  have hD:|Real.sqrt (transverseSquare v)-1| ≤ |transverseSquare v-1|:=by
    have he:|transverseSquare v-1|=|Real.sqrt (transverseSquare v)-1| * (Real.sqrt (transverseSquare v)+1):=by
      rw [←abs_of_nonneg (show 0≤Real.sqrt (transverseSquare v)+1 by positivity),←abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt hs]
    rw [he]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg (transverseSquare v)])
  exact hD.trans_lt H

end
end R248.Actual
